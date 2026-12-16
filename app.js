(function(){
"use strict";
var $=function(id){return document.getElementById(id)};
var LS={
  get:function(k){try{return localStorage.getItem(k)}catch(e){return null}},
  set:function(k,v){try{localStorage.setItem(k,v);return true}catch(e){return false}},
  del:function(k){try{localStorage.removeItem(k)}catch(e){}}
};
var TILE_CACHE="tcc-tiles-v1";
var DEF_TILE="https://tile.openstreetmap.org/{z}/{x}/{y}.png";
var DEF_ATTR="© OpenStreetMap contributors";

/* ================= state ================= */
var route=null;
var APP_VER="v37";
var cps=[
  {name:"CP1",km:21,time:"08:30"},
  {name:"CP2",km:33.2,time:"12:00"},
  {name:"CP3",km:45.7,time:"15:30"},
  {name:"เส้นชัย",km:54,time:"17:30"}
];
var planStart="03:30",startTs=null,simKm=0,shiftH=0,gpsKm=null,gpsWatch=null;
var S={alertOn:true,vib:true,snd:true,lead:300,minGain:30,steep:12,offOn:true,offDist:50,tileUrl:"",tileAttr:"",base:"road",satUrl:"",satAttr:"",demUrl:"",ex:3,gName:"",gRoom:"",gOn:false,gShare:true,fbUrl:"",gView:false,gAv:0,gCu:"",exv:0};
var ownPlan=null,gpsFix=null,trail=[],offRoute=false,offFixes=0,reloc=null,lastOffAlert=0,trailSaved=0;
var events=[],climbs=[],lastKm=null,selSeg=null,scrubKm=null,hillFilter="up",follow=false;

function load(){
  var s=LS.get("tcc.state");
  if(s){try{var o=JSON.parse(s);
    if(o.cps&&o.cps.length)cps=o.cps; if(o.planStart)planStart=o.planStart;
    if(o.startTs)startTs=o.startTs; if(typeof o.simKm==="number")simKm=o.simKm; if(typeof o.shiftH==="number")shiftH=o.shiftH;
    if(o.S){for(var k in o.S){if(o.S.hasOwnProperty(k))S[k]=o.S[k]}}
  }catch(e){}}
  var r=LS.get("tcc.route");
  if(r){try{route=build(JSON.parse(r))}catch(e){route=null}}
}
try{document.getElementById("appVer").textContent=APP_VER}catch(e){}
function save(){LS.set("tcc.state",JSON.stringify({cps:(ownPlan?ownPlan.cps:cps),planStart:(ownPlan?ownPlan.ps:planStart),startTs:startTs,simKm:simKm,shiftH:shiftH,S:S}))}

/* ================= helpers ================= */
function pad(n){return n<10?"0"+n:""+n}
function hms(ms){var neg=ms<0;ms=Math.abs(ms);var s=Math.floor(ms/1000),h=Math.floor(s/3600),m=Math.floor(s%3600/60);return (neg?"-":"")+h+":"+pad(m)+":"+pad(s%60)}
function hhmm(ts){var d=new Date(ts);return pad(d.getHours())+":"+pad(d.getMinutes())}
function toMin(t){var a=(t||"0:0").split(":");return (+a[0])*60+(+a[1]||0)}
function resolveCps(){ // คำนวณนาทีนับจากปล่อยตัว (รองรับเกิน 24 ชม./หลายวัน) เรียงตามกม. ถ้าเวลาย้อนลงถือว่าข้ามวัน
  var o=cps.slice().sort(function(a,b){return a.km-b.km}),prev=-1,ps=toMin(planStart);
  o.forEach(function(cp){var base=toMin(cp.time)-ps,el;
    if(cp.d!=null&&cp.d!==""&&isFinite(+cp.d))el=base+1440*(+cp.d|0);
    else{el=((base%1440)+1440)%1440;while(el<prev)el+=1440}
    if(el>prev)prev=el;
    Object.defineProperty(cp,"_el",{value:el,writable:true,configurable:true,enumerable:false})})}
function offsetMs(cp){if(cp._el==null)resolveCps();return (cp._el!=null?cp._el:0)*60000}
function cpDay(cp){if(cp._el==null)resolveCps();return Math.floor((toMin(planStart)+(cp._el||0))/1440)}
function dateAdd(ds,n){var m=/^(\d{4})-(\d{2})-(\d{2})$/.exec(ds||"");if(!m)return "";var d=new Date(Date.UTC(+m[1],+m[2]-1,+m[3]+n));return d.toISOString().slice(0,10)}
function dayTxt(n){var ds=dateAdd(raceDate(),n);return ds?ds.slice(8,10)+"/"+ds.slice(5,7):""}
function gpxStartTh(t0){if(!t0||!isFinite(t0))return null;var d=new Date(t0+7*3600000);return pad(d.getUTCHours())+":"+pad(d.getUTCMinutes())}
function nowMs(){return Date.now()+shiftH*3600000}
function css(n){return getComputedStyle(document.documentElement).getPropertyValue(n).trim()}
function clamp(v,a,b){return v<a?a:(v>b?b:v)}
function pace(msPerKm){if(!isFinite(msPerKm)||msPerKm<=0)return "-";var s=Math.round(msPerKm/1000),m=Math.floor(s/60);return m+":"+pad(s%60)+"/กม."}
function sgn(n,d){var v=n.toFixed(d||0);return (n>0?"+":"")+v}
function runnerKm(){return gpsKm!=null?gpsKm:simKm}
function merc2lat(v){var n=Math.PI*(1-2*v);return Math.atan(Math.sinh(n))*180/Math.PI}
function idxAt(km){if(!route)return 0;return clamp(Math.round(km*1000/route.step),0,route.n)}

/* ================= grade colours ================= */
var STOPS=[[-18,[37,99,235]],[-8,[8,145,178]],[-2,[52,190,140]],[2,[190,205,150]],[6,[245,200,60]],[10,[245,140,40]],[15,[225,60,45]],[22,[170,20,50]]];
function gcRGB(g){
  if(g<=STOPS[0][0])return STOPS[0][1];
  for(var i=1;i<STOPS.length;i++){if(g<=STOPS[i][0]){var a=STOPS[i-1],b=STOPS[i],t=(g-a[0])/(b[0]-a[0]);
    return [Math.round(a[1][0]+(b[1][0]-a[1][0])*t),Math.round(a[1][1]+(b[1][1]-a[1][1])*t),Math.round(a[1][2]+(b[1][2]-a[1][2])*t)]}}
  return STOPS[STOPS.length-1][1];
}
function gc(g){var c=gcRGB(g);return "rgb("+c[0]+","+c[1]+","+c[2]+")"}

/* ================= route analysis ================= */
function hav(a,b,c,d){var R=6371000,t=Math.PI/180,dl=(c-a)*t,dn=(d-b)*t;
  var x=Math.sin(dl/2)*Math.sin(dl/2)+Math.cos(a*t)*Math.cos(c*t)*Math.sin(dn/2)*Math.sin(dn/2);
  return 2*R*Math.asin(Math.sqrt(x))}
function movavg(a,w){var n=a.length,o=new Array(n),i,s=0,lo=0,hi=-1;
  for(i=0;i<n;i++){var L=Math.max(0,i-w),H=Math.min(n-1,i+w);
    while(hi<H){hi++;s+=a[hi]}while(lo<L){s-=a[lo];lo++}o[i]=s/(H-L+1)}return o}
function build(o){
  var p=o.pts,n0=p.length,cum=[0],i;
  for(i=1;i<n0;i++)cum.push(cum[i-1]+hav(p[i-1][0],p[i-1][1],p[i][0],p[i][1]));
  var total=cum[n0-1];
  // ระยะขึ้นสะสมจากจุดดิบ
  var gain=0,ref=p[0][2],mx=-1e9;
  for(i=0;i<n0;i++){var e=p[i][2];if(e>mx)mx=e;if(e-ref>=3){gain+=e-ref;ref=e}else if(ref-e>=3){ref=e}}
  // สุ่มใหม่ทุก ~10 ม.
  var N=Math.max(2,Math.round(total/10)),step=total/N,lat=[],lon=[],ele=[],mu=[],mv=[],j=0;
  for(i=0;i<=N;i++){var d=i*step;while(j<n0-2&&cum[j+1]<d)j++;
    var seg=cum[j+1]-cum[j],t=seg>0?clamp((d-cum[j])/seg,0,1):0;
    var la=p[j][0]+(p[j+1][0]-p[j][0])*t,lo=p[j][1]+(p[j+1][1]-p[j][1])*t,el=p[j][2]+(p[j+1][2]-p[j][2])*t;
    lat.push(la);lon.push(lo);ele.push(el);
    mu.push((lo+180)/360);var r=la*Math.PI/180;mv.push((1-Math.log(Math.tan(r)+1/Math.cos(r))/Math.PI)/2)}
  var se=movavg(movavg(ele,3),3),grade=[],k=5;
  for(i=0;i<=N;i++){var a=Math.max(0,i-k),b=Math.min(N,i+k);grade.push(clamp((se[b]-se[a])/((b-a)*step)*100,-45,45))}
  var R={name:o.name||"",sample:!!o.sample,pts:p,n:N,step:step,total:total,gain:gain,max:mx,
    lat:lat,lon:lon,ele:ele,mu:mu,mv:mv,se:se,grade:grade};
  R.segs=segments(R);R.wpts=(o.wpts||[]).slice(0,80);R.t0=o.t0||null;
  return R;
}
function segments(R){
  var e=movavg(R.se,5),M=R.n,P=15,tp=[0],dir=0,ext=0,hi=0,lo=0,i;
  function push(x){if(x>tp[tp.length-1])tp.push(x)}
  for(i=1;i<=M;i++){
    if(dir===0){
      if(e[i]>e[hi])hi=i;if(e[i]<e[lo])lo=i;
      if(e[i]-e[lo]>=P){push(lo);dir=1;ext=i}else if(e[hi]-e[i]>=P){push(hi);dir=-1;ext=i}
    }else if(dir===1){
      if(e[i]>e[ext])ext=i;else if(e[ext]-e[i]>=P){push(ext);dir=-1;ext=i}
    }else{
      if(e[i]<e[ext])ext=i;else if(e[i]-e[ext]>=P){push(ext);dir=1;ext=i}
    }
  }
  if(dir!==0)push(ext);push(M);
  var out=[];
  for(i=0;i<tp.length-1;i++){
    var a=tp[i],b=tp[i+1],g=0,l=0,mg=0,x;
    for(x=a+1;x<=b;x++){var d=R.se[x]-R.se[x-1];if(d>0)g+=d;else l-=d}
    var up=R.se[b]>=R.se[a];
    for(x=a;x<=b;x++){var gg=R.grade[x];if(up?gg>mg:gg<mg)mg=gg}
    out.push({a:a,b:b,up:up,gain:g,loss:l,len:(b-a)*R.step,avg:(R.se[b]-R.se[a])/((b-a)*R.step)*100,maxG:mg});
  }
  return out;
}
function buildEvents(){
  events=[];climbs=[];
  if(!route)return;
  var st=route.step,ups=route.segs.filter(function(s){return s.up&&s.gain>=S.minGain});
  route.segs.forEach(function(s){s.cn=0});
  ups.forEach(function(s,i){s.cn=i+1;s.ct=ups.length;climbs.push(s);
    events.push({kind:"climb",s:s,start:s.a*st/1000,end:s.b*st/1000})});
  // ช่วงชัน: ความชันเกินค่าที่ตั้ง ต่อเนื่องอย่างน้อย 100 ม.
  var g=route.grade,i=0,M=route.n,runs=[];
  while(i<=M){
    if(g[i]>=S.steep){var a=i,b=i,gap=0,j=i;
      while(j<=M&&(g[j]>=S.steep||gap<3)){if(g[j]>=S.steep){b=j;gap=0}else gap++;j++}
      if((b-a)*st>=100)runs.push([a,b]);i=Math.max(j,b+1)}
    else i++;
  }
  runs.forEach(function(r){var len=(r[1]-r[0])*st,avg=(route.se[r[1]]-route.se[r[0]])/len*100;
    events.push({kind:"pitch",a:r[0],b:r[1],avg:avg,len:len,start:r[0]*st/1000,end:r[1]*st/1000})});
  events.sort(function(x,y){return x.start-y.start});
}

/* ================= sample + GPX ================= */
function sampleRoute(){
  var N=1300,m=[],i,th;
  for(i=0;i<=N;i++){th=2*Math.PI*i/N;m.push([Math.cos(th)+0.35*Math.cos(3*th),0.7*Math.sin(th)+0.25*Math.sin(2*th)])}
  var cum=[0];for(i=1;i<=N;i++)cum.push(cum[i-1]+Math.hypot(m[i][0]-m[i-1][0],m[i][1]-m[i-1][1]));
  var L=cum[N],k=52700/L,lat0=14.0,lon0=100.0,pts=[];
  for(i=0;i<=N;i++){var f=cum[i]/L,e=420+170*Math.sin(2*Math.PI*3*f)+45*Math.sin(2*Math.PI*9*f)+40*Math.sin(2*Math.PI*6*f);
    pts.push([lat0+m[i][1]*k/111320,lon0+m[i][0]*k/(111320*Math.cos(lat0*Math.PI/180)),e])}
  return build({name:"เส้นทางตัวอย่าง (ไม่ใช่เส้นทางจริง)",sample:true,pts:pts});
}
function parseGpx(text,name){
  var doc=new DOMParser().parseFromString(text,"application/xml");
  if(doc.getElementsByTagName("parsererror").length)throw new Error("อ่านไฟล์ไม่ได้ ตรวจสอบว่าเป็นไฟล์ GPX");
  var nodes=doc.getElementsByTagName("trkpt");
  if(!nodes.length)nodes=doc.getElementsByTagName("rtept");
  if(nodes.length<2)throw new Error("ไม่พบจุดเส้นทางในไฟล์ (trkpt หรือ rtept)");
  var pts=[],lastEle=0;
  for(var i=0;i<nodes.length;i++){
    var la=parseFloat(nodes[i].getAttribute("lat")),lo=parseFloat(nodes[i].getAttribute("lon"));
    if(isNaN(la)||isNaN(lo))continue;
    var el=nodes[i].getElementsByTagName("ele")[0],ev=el?parseFloat(el.textContent):NaN;
    if(isNaN(ev))ev=lastEle;lastEle=ev;pts.push([la,lo,ev]);
  }
  if(pts.length<2)throw new Error("จุดเส้นทางไม่พอ");
  if(pts.length>25000){var out=[],st=(pts.length-1)/24999;for(var q=0;q<25000;q++)out.push(pts[Math.round(q*st)]);pts=out}
  pts=pts.map(function(q){return [Math.round(q[0]*1e6)/1e6,Math.round(q[1]*1e6)/1e6,Math.round(q[2]*10)/10]});
  var wp=[],wn=doc.getElementsByTagName("wpt"),wi;
  var tx=function(n,t){var e=n.getElementsByTagName(t)[0];return e?e.textContent.trim():""};
  for(wi=0;wi<wn.length&&wp.length<80;wi++){var wla=parseFloat(wn[wi].getAttribute("lat")),wlo=parseFloat(wn[wi].getAttribute("lon"));if(isNaN(wla)||isNaN(wlo))continue;
    wp.push({name:tx(wn[wi],"name"),lat:Math.round(wla*1e6)/1e6,lon:Math.round(wlo*1e6)/1e6,desc:tx(wn[wi],"desc")||tx(wn[wi],"cmt")})}
  var t0=null,tn=nodes[0]&&nodes[0].getElementsByTagName("time")[0];if(tn){var tv=Date.parse(tn.textContent.trim());if(!isNaN(tv))t0=tv}
  if(t0==null){var mt=doc.getElementsByTagName("time")[0];if(mt){var tv2=Date.parse(mt.textContent.trim());if(!isNaN(tv2))t0=tv2}}
  return {name:name,pts:pts,wpts:wp,t0:t0};
}

/* ===== อ่าน GPX ไฟล์ใหญ่แบบสตรีม (ไม่ใช้ DOM จึงรับไฟล์หลายสิบ MB ได้) ===== */
function gpxStream(file,onProg){
  return new Promise(function(resolve,reject){
    var dec=new TextDecoder("utf-8"),off=0,CH=4*1048576,buf="",
        S2={trk:{pts:[],d:0,a:0,last:null,base:null,n:0},rte:{pts:[],d:0,a:0,last:null,base:null,n:0}},W2=[],
        reNm=/<(?:\w+:)?name>\s*(?:<!\[CDATA\[)?([\s\S]*?)(?:\]\]>)?\s*<\/(?:\w+:)?name>/,reDs=/<(?:\w+:)?(?:desc|cmt)>\s*(?:<!\[CDATA\[)?([\s\S]*?)(?:\]\]>)?\s*<\/(?:\w+:)?(?:desc|cmt)>/,
        unesc=function(t){return String(t||"").replace(/&lt;/g,"<").replace(/&gt;/g,">").replace(/&quot;/g,'"').replace(/&apos;/g,"'").replace(/&amp;/g,"&").trim()},
        re=/<(?:\w+:)?(trkpt|rtept|wpt)\b([^>]*?)(?:\/>|>([\s\S]*?)<\/(?:\w+:)?\1>)/g,
        reLat=/\blat\s*=\s*["']([^"']+)["']/,reLon=/\blon\s*=\s*["']([^"']+)["']/,reEle=/<(?:\w+:)?ele>\s*([^<\s]+)/,reTime=/<(?:\w+:)?time>\s*([^<\s]+)/;
    function add(kind,attrs,inner){
      var ml=reLat.exec(attrs),mo=reLon.exec(attrs);if(!ml||!mo)return;var la=parseFloat(ml[1]),lo=parseFloat(mo[1]);if(isNaN(la)||isNaN(lo))return;
      var e=null,t=null;if(inner){var me=reEle.exec(inner);if(me){var ev=parseFloat(me[1]);if(!isNaN(ev))e=ev}var mt=reTime.exec(inner);if(mt){var tv=Date.parse(mt[1]);if(!isNaN(tv))t=tv}}
      var s=S2[kind];s.n++;
      if(s.last){s.d+=hav(s.last.la,s.last.lo,la,lo)}
      if(e!=null){if(s.base==null)s.base=e;if(e-s.base>=3){s.a+=e-s.base;s.base=e}else if(e<s.base)s.base=e}
      var L=s.pts[s.pts.length-1];
      if(!L||hav(L.la,L.lo,la,lo)>=10||(t!=null&&L.t!=null&&t-L.t>=60000)){s.pts.push({la:la,lo:lo,e:e,t:t,d:s.d,a:s.a,tm:t!=null})}
      s.last={la:la,lo:lo}}
    function addW(attrs,inner){var ml=reLat.exec(attrs),mo=reLon.exec(attrs);if(!ml||!mo||W2.length>=80)return;var la=parseFloat(ml[1]),lo=parseFloat(mo[1]);if(isNaN(la)||isNaN(lo))return;
      var mn=inner?reNm.exec(inner):null,md=inner?reDs.exec(inner):null;W2.push({name:unesc(mn&&mn[1]),lat:Math.round(la*1e6)/1e6,lon:Math.round(lo*1e6)/1e6,desc:unesc(md&&md[1])})}
    function eat(final){
      re.lastIndex=0;var m,end=0;
      while((m=re.exec(buf))!==null){if(m[1]==="wpt")addW(m[2]||"",m[3]);else add(m[1]==="trkpt"?"trk":"rte",m[2]||"",m[3]);end=re.lastIndex}
      buf=buf.slice(end);if(buf.length>400000)buf=buf.slice(-4000)}
    function next(){
      if(off>=file.size){try{buf+=dec.decode();eat(true)}catch(e){}
        var s=S2.trk.n>=2?S2.trk:S2.rte;if(s.n<2){reject(new Error("ไม่พบจุดเส้นทางในไฟล์ (trkpt/rtept)"));return}
        resolve({pts:s.pts,total:s.d,count:s.n,wpts:W2});return}
      var blob=file.slice(off,off+CH);off+=CH;
      var fr=new FileReader();fr.onload=function(){try{buf+=dec.decode(new Uint8Array(fr.result),{stream:true});eat(false)}catch(e){reject(e);return}
        if(onProg)onProg(Math.min(1,off/file.size));setTimeout(next,0)};
      fr.onerror=function(){reject(new Error("อ่านไฟล์ไม่สำเร็จ"))};fr.readAsArrayBuffer(blob)}
    next()})}
function gpxStreamRoute(res,name){ // -> {name,pts:[[lat,lon,ele]]} เหมือน parseGpx
  var p=res.pts,last=0,pts=p.map(function(q){if(q.e!=null)last=q.e;return [q.la,q.lo,q.e!=null?q.e:last]});
  if(pts.length>25000){var out=[],st=(pts.length-1)/24999;for(var q=0;q<25000;q++)out.push(pts[Math.round(q*st)]);pts=out}
  pts=pts.map(function(q){return [Math.round(q[0]*1e6)/1e6,Math.round(q[1]*1e6)/1e6,Math.round(q[2]*10)/10]});
  var t0=null;for(var qi=0;qi<p.length&&qi<50;qi++){if(p[qi].tm&&isFinite(p[qi].t)){t0=p[qi].t;break}}
  return {name:name,pts:pts,wpts:res.wpts||[],t0:t0}}
function gpxStreamTimed(res,synth){ // -> [[t,lat,lon,null]]
  var p=res.pts,timed=p.filter(function(q){return q.tm}),pts;
  if(timed.length>=2&&timed.length>=p.length*.5){pts=timed.map(function(q){return [q.t,Math.round(q.la*1e5)/1e5,Math.round(q.lo*1e5)/1e5,null]});pts.sort(function(a,b){return a[0]-b[0]})}
  else{if(!synth){var er=new Error("NOTIME");er.notime=true;throw er}
    pts=p.map(function(q){return [synth.start+(q.d/1000*synth.pace*60+q.a*6)*1000,Math.round(q.la*1e5)/1e5,Math.round(q.lo*1e5)/1e5,null]})}
  var out=[];pts.forEach(function(q){var l=out[out.length-1];if(!l||q[0]-l[0]>=5000)out.push(q)});
  if(out.length<2)throw new Error("จุดเวลาไม่พอ");
  if(out.length>4000){var o2=[],st=(out.length-1)/3999;for(var k=0;k<4000;k++)o2.push(out[Math.round(k*st)]);out=o2}
  return out}

/* ===== เลือกช่วงบนกราฟ ===== */
function rangeStats(ka,kb){
  var a=Math.min(ka,kb),b=Math.max(ka,kb),st=route.step,se=route.se,i0=clamp(Math.round(a*1000/st),0,route.n),i1=clamp(Math.round(b*1000/st),0,route.n),i;
  if(i1-i0<2)return null;
  var gain=0,loss=0,ref=se[i0];
  for(i=i0+1;i<=i1;i++){var e=se[i];if(e-ref>=3){gain+=e-ref;ref=e}else if(ref-e>=3){loss+=ref-e;ref=e}}
  var upL=0,upH=0,dnL=0,dnH=0,mu=0,md=0,t=0,pace=dPace(),fat=dFat();
  route.segs.forEach(function(s){var x0=Math.max(s.a,i0),x1=Math.min(s.b,i1);if(x1-x0<1)return;var dh=se[x1]-se[x0];
    if(s.up){upL+=(x1-x0)*st;upH+=Math.max(0,dh)}else{dnL+=(x1-x0)*st;dnH+=Math.max(0,-dh)}});
  for(i=i0+1;i<=i1;i++){var g=route.grade[i];if(g>mu)mu=g;if(g<md)md=g;t+=(st/1000)*pace*60000*dFac(g)*(1+fat/100*(i*st/1000)/10)}
  var dist=(i1-i0)*st;
  return {a:i0*st/1000,b:i1*st/1000,dist:dist,gain:gain,loss:loss,net:se[i1]-se[i0],netG:(se[i1]-se[i0])/dist*100,upL:upL,upG:upL?upH/upL*100:0,dnL:dnL,dnG:dnL?dnH/dnL*100:0,mu:mu,md:md,t:t,e0:se[i0],e1:se[i1]}}
function rgClear(){rg.a=rg.b=null;rg.pend=false;if(window.tccRgUi)window.tccRgUi()}
function rgText(){
  if(!route||rg.a==null||rg.b==null)return "";var r=rangeStats(rg.a,rg.b);
  if(!r)return Math.abs(rg.b-rg.a)>0?"ช่วงสั้นเกินไป":"แตะอีกจุดบนกราฟเพื่อเลือกปลายช่วง";
  return "กม. "+r.a.toFixed(1)+"–"+r.b.toFixed(1)+" · "+(r.dist/1000).toFixed(1)+" กม. · ไต่ +"+Math.round(r.gain)+" ม. · ลง −"+Math.round(r.loss)+" ม. · ชันสุทธิ "+sgn(r.netG,1)+"%"}
function renderRange(){
  var box=$("rgOut");if(!box)return;box.textContent="";
  var el=function(t,c,x){var e=document.createElement(t);if(c)e.className=c;if(x!=null)e.textContent=x;return e};
  if(!route||rg.a==null||rg.b==null){box.appendChild(el("p","note",route?"กด “เลือกช่วง” แล้วลากหรือแตะสองจุดบนกราฟ หรือกรอกกม.เริ่ม–จบ":""));return}
  var r=rangeStats(rg.a,rg.b);
  if(!r){box.appendChild(el("p","note",rgText()));return}
  var grid=el("div","dgrid");
  [["ช่วง","กม. "+r.a.toFixed(1)+" → "+r.b.toFixed(1)],["ระยะ",(r.dist/1000).toFixed(2)+" กม."],
   ["ไต่สะสม","+"+Math.round(r.gain)+" ม."],["ลงสะสม","−"+Math.round(r.loss)+" ม."],
   ["ชันสุทธิ",sgn(r.netG,1)+"% ("+(r.net>=0?"+":"−")+Math.abs(Math.round(r.net))+" ม.)"],["ความสูง",Math.round(r.e0)+" → "+Math.round(r.e1)+" ม."],
   ["ทางขึ้น",(r.upL/1000).toFixed(2)+" กม. · เฉลี่ย "+r.upG.toFixed(1)+"%"],["ทางลง",(r.dnL/1000).toFixed(2)+" กม. · เฉลี่ย −"+r.dnG.toFixed(1)+"%"],
   ["ชันสุดขึ้น",(r.mu<0.5?"0":sgn(r.mu,0))+"%"],["ชันสุดลง",(r.md>-0.5?"0":sgn(r.md,0))+"%"],["เวลาประมาณ",fmtDur(r.t)+" ชม. (เพซ "+dPace()+")"]
  ].forEach(function(x){var c=el("div","dcell");c.appendChild(el("div","dl",x[0]));c.appendChild(el("div","dv mono",x[1]));grid.appendChild(c)});
  box.appendChild(grid)}

/* ===== ความยากของเส้นทาง ===== */
var DLEV=[["ง่าย","#3aa655",12],["ปานกลาง","#9ab31f",25],["ยาก","#e6a100",45],["ยากมาก","#e8590c",75],["โหด","#c92a2a",1e9]];
function dPace(){var v=parseFloat(S.dpace);return isFinite(v)&&v>=2&&v<=30?v:7}
function dFat(){var v=parseFloat(S.dfat);return isFinite(v)&&v>=0&&v<=3?v:0.5}
function dFac(g){return g>=0?1+0.09*g:(g>=-15?1+0.02*g:0.7+0.02*(-15-g))}
function diffCalc(R,pace,fat){
  var N=R.n,st=R.step,g=R.grade,km=R.total/1000,sh={up10:0,up15:0,up25:0,dn15:0,dn25:0},i;
  for(i=0;i<=N;i++){var x=g[i];if(x>=10)sh.up10++;if(x>=15)sh.up15++;if(x>=25)sh.up25++;if(x<=-15)sh.dn15++;if(x<=-25)sh.dn25++}
  Object.keys(sh).forEach(function(k){sh[k]=sh[k]/(N+1)});
  var w=Math.max(2,Math.round(1000/st)),best=-1e9,bi=0;
  if(N>w){for(i=0;i+w<=N;i+=2){var gg=(R.se[i+w]-R.se[i])/(w*st)*100;if(gg>best){best=gg;bi=i}}}else{best=(R.se[N]-R.se[0])/(N*st)*100}
  var keff=km+R.gain/100,idx=keff*(1+sh.up15*1.2+sh.dn15*0.5),lv=DLEV[DLEV.length-1];
  for(i=0;i<DLEV.length;i++){if(idx<DLEV[i][2]){lv=DLEV[i];break}}
  var tc=[0],t=0;
  for(i=1;i<=N;i++){var kmi=(i*st)/1000;t+=(st/1000)*pace*60000*dFac(g[i])*(1+fat/100*kmi/10);tc.push(t)}
  var ub=[{n:"<10%",d:0,h:0,t:0},{n:"10–15%",d:0,h:0,t:0},{n:"15–25%",d:0,h:0,t:0},{n:">25%",d:0,h:0,t:0}],db={d15:0,d20:0,l15:0,l20:0},ts=0;
  for(i=1;i<=N;i++){var gi=g[i],dh=R.se[i]-R.se[i-1],dt=tc[i]-tc[i-1];
    if(dh>0){var q=gi>=25?3:gi>=15?2:gi>=10?1:0;ub[q].d+=st;ub[q].h+=dh;ub[q].t+=dt}
    if(gi<=-15){db.d15+=st;if(dh<0)db.l15-=dh}if(gi<=-20){db.d20+=st;if(dh<0)db.l20-=dh}}
  var cl=R.segs.filter(function(s){return s.up}).sort(function(x,y){return y.gain-x.gain}).slice(0,5).sort(function(x,y){return x.a-y.a}),ps=toMin(planStart)*60000,late=0,night=0,tg=0;
  cl=cl.map(function(s){var eta=ps+tc[Math.min(N,s.a)],ck=((eta%86400000)+86400000)%86400000,hr=ck/3600000,nt=hr<6||hr>=18,pos=s.a/N,third=pos<1/3?"ต้น":pos<2/3?"กลาง":"ท้าย";
    tg+=s.gain;if(pos>=2/3)late+=s.gain;if(nt)night+=s.gain;
    return {k0:s.a*st/1000,k1:s.b*st/1000,gain:s.gain,len:s.len,avg:s.avg,clock:ck,nt:nt,third:third}});
  return {ub:ub,db:db,cl:cl,lateShare:tg?late/tg:0,nightShare:tg?night/tg:0,mpk:km?R.gain/km:0,hi15:ub[2].h+ub[3].h,ti15:ub[2].t+ub[3].t,gapPace:km?t/60000/km:0,km:km,gain:R.gain,keff:keff,index:idx,level:lv[0],color:lv[1],share:sh,steep:{avg:best,at:bi*st/1000},tc:tc,time:t}}
function fmtDur(ms){var m=Math.round(ms/60000),h=Math.floor(Math.abs(m)/60);return (m<0?"-":"")+h+":"+pad(Math.abs(m)%60)}
function renderDiff(){
  resolveCps();
  var box=$("diffBody");if(!box)return;box.textContent="";
  if(!route||route.ghost){var p=document.createElement("p");p.className="note";p.textContent="โหลด GPX เพื่อดูความยากของเส้นทาง";box.appendChild(p);return}
  var D=diffCalc(route,dPace(),dFat()),el=function(t,c,x){var e=document.createElement(t);if(c)e.className=c;if(x!=null)e.textContent=x;return e};
  var top=el("div","dtop"),bd=el("span","dbadge",D.level);bd.style.background=D.color;top.appendChild(bd);
  top.appendChild(el("span","dnum mono","Km-effort "+D.keff.toFixed(0)));top.appendChild(el("span","dnum mono","คะแนนความยาก "+D.index.toFixed(0)));box.appendChild(top);
  box.appendChild(el("p","note","Km-effort = ระยะทาง (กม.) + ไต่สะสม (ม.) ÷ 100 · คะแนนความยากเพิ่มน้ำหนักถ้ามีทางชันเกิน 15% มาก · ระดับ: ง่าย &lt;12, ปานกลาง &lt;25, ยาก &lt;45, ยากมาก &lt;75, โหด ≥75".replace(/&lt;/g,"<")));
  var info=el("div","dgrid");
  [["ระยะทาง",D.km.toFixed(1)+" กม."],["ไต่สะสม",Math.round(D.gain).toLocaleString("en-US")+" ม."],["จุดสูงสุด",Math.round(route.max).toLocaleString("en-US")+" ม."],["กม.ที่ชันที่สุด","เฉลี่ย "+D.steep.avg.toFixed(1)+"% ที่กม. "+D.steep.at.toFixed(1)]].forEach(function(r){var c=el("div","dcell");c.appendChild(el("div","dl",r[0]));c.appendChild(el("div","dv mono",r[1]));info.appendChild(c)});box.appendChild(info);
  var bars=el("div","dbars");
  [["ขึ้น ≥10%",D.share.up10,"#e6a100"],["ขึ้น ≥15%",D.share.up15,"#e8590c"],["ขึ้น ≥25%",D.share.up25,"#c92a2a"],["ลง ≥15%",D.share.dn15,"#4c6ef5"],["ลง ≥25%",D.share.dn25,"#364fc7"]].forEach(function(r){
    var row=el("div","dbar"),l=el("span","dl",r[0]),tr=el("span","dtr"),f=el("i");f.style.width=Math.max(1,Math.round(r[1]*100))+"%";f.style.background=r[2];tr.appendChild(f);row.appendChild(l);row.appendChild(tr);row.appendChild(el("span","dv mono",(r[1]*100).toFixed(1)+"%"));bars.appendChild(row)});
  box.appendChild(el("div","dsec","สัดส่วนความชัน (% ของระยะทาง)"));box.appendChild(bars);
  box.appendChild(el("div","dsec","ไต่ตามช่วงความชัน (ขาขึ้น)"));
  var t1=el("table","dtb"),h1=el("tr");["ช่วงชัน","ระยะ กม.","ไต่ ม.","% ไต่","เวลา"].forEach(function(h){h1.appendChild(el("th",null,h))});t1.appendChild(h1);
  D.ub.forEach(function(u){var r=el("tr");[u.n,(u.d/1000).toFixed(1),Math.round(u.h),(D.gain?u.h/D.gain*100:0).toFixed(0)+"%",fmtDur(u.t)].forEach(function(x,j){r.appendChild(el("td",j?"mono":null,x))});t1.appendChild(r)});box.appendChild(t1);
  box.appendChild(el("p","note","ไต่ในช่วงชัน >15%: "+Math.round(D.hi15)+" ม. ("+(D.gain?D.hi15/D.gain*100:0).toFixed(0)+"% ของไต่ทั้งหมด) ≈ "+fmtDur(D.ti15)+" ชม. ที่ต้องเดิน/ใช้โพล · ไต่ต่อกิโลเมตร "+D.mpk.toFixed(0)+" ม./กม."));
  box.appendChild(el("div","dsec","ขาลงชัน"));
  box.appendChild(el("p","note","ลงชันเกิน 15%: "+(D.db.d15/1000).toFixed(1)+" กม. (ลง "+Math.round(D.db.l15)+" ม.) · เกิน 20%: "+(D.db.d20/1000).toFixed(1)+" กม. (ลง "+Math.round(D.db.l20)+" ม.) ทำให้ต้นขาล้าและกระทบเวลา"));
  box.appendChild(el("div","dsec","ลูกไต่ใหญ่ 5 ลูก (ตามลำดับเส้นทาง)"));
  var t2=el("table","dtb"),h2=el("tr");["กม.","+ม.","ยาว กม.","ชัน","ถึงราว","ช่วง"].forEach(function(h){h2.appendChild(el("th",null,h))});t2.appendChild(h2);
  D.cl.forEach(function(c){var r=el("tr");[c.k0.toFixed(1)+"–"+c.k1.toFixed(1),Math.round(c.gain),(c.len/1000).toFixed(1),c.avg.toFixed(0)+"%",pad(Math.floor(c.clock/3600000))+":"+pad(Math.floor(c.clock/60000)%60)+(c.nt?" 🌙":""),c.third].forEach(function(x,j){r.appendChild(el("td",j?"mono":"mono",x))});t2.appendChild(r)});box.appendChild(t2);
  box.appendChild(el("p","note","ลูกใหญ่อยู่ช่วงท้าย (1/3 หลัง) "+(D.lateShare*100).toFixed(0)+"% ของไต่ · ตอนกลางคืน (18:00–06:00 ตามเวลาออกตัว "+planStart+") "+(D.nightShare*100).toFixed(0)+"% — ยิ่งสูงยิ่งหนักกว่าลูกเดียวกันช่วงต้น/กลางวัน"));
  box.appendChild(el("div","dsec","เวลาที่คาดว่าใช้ (ปรับตามความชัน GAP)"));
  var tm=el("div","dtime");tm.appendChild(el("b","mono",fmtDur(D.time)+" ชม."));tm.appendChild(el("span","note"," เพซทางราบ "+dPace()+" นาที/กม. ≈ เพซเฉลี่ย "+D.gapPace.toFixed(1)+" นาที/กม. รวมความชัน + ความล้า "+dFat()+"% ต่อ 10 กม. ค่าประมาณจากสูตรทั่วไป ไม่ใช่เวลาจริง"));box.appendChild(tm);
  var sorted=cps.slice().sort(function(a,b){return a.km-b.km}).filter(function(c){return c.km>0&&c.km<=route.total/1000+0.5});
  if(sorted.length){
    var tb=el("table","dtb"),hd=el("tr");["จุด","กม.","ถึงเมื่อ","cutoff","เหลือ"].forEach(function(h){hd.appendChild(el("th",null,h))});tb.appendChild(hd);
    sorted.forEach(function(cp){var ix=clamp(idxAt(Math.min(cp.km,route.total/1000)),0,route.n),eta=D.tc[ix],cut=offsetMs(cp),buf=cut-eta,tr=el("tr");
      var clock=((toMin(planStart)*60000+eta)%86400000),day=Math.floor((toMin(planStart)*60000+eta)/86400000);
      tr.appendChild(el("td",null,cp.name||"CP"));tr.appendChild(el("td","mono",String(cp.km)));
      tr.appendChild(el("td","mono",pad(Math.floor(clock/3600000))+":"+pad(Math.floor(clock/60000)%60)+(day>0?" +"+day:"")));
      tr.appendChild(el("td","mono",cp.time+(cpDay(cp)>0?" +"+cpDay(cp):"")));var bc=el("td","mono",fmtDur(buf));bc.style.color=buf<0?"#c92a2a":(buf<30*60000?"#e6a100":"#3aa655");bc.style.fontWeight="700";tr.appendChild(bc);tb.appendChild(tr)});
    box.appendChild(el("div","dsec","เทียบ cutoff (ออกตัว "+planStart+" น.)"));box.appendChild(tb)}
}

/* ================= canvas helpers ================= */
function setup(cv){var r=cv.getBoundingClientRect(),d=window.devicePixelRatio||1;
  cv.width=Math.max(1,Math.round(r.width*d));cv.height=Math.max(1,Math.round(r.height*d));
  var c=cv.getContext("2d");c.setTransform(d,0,0,d,0,0);return {c:c,w:r.width,h:r.height}}
var raf=0,RPON=false,RPREC=null;
function swapOwn(f){var sv=[gpsFix,trail,grp.friends];gpsFix=null;trail=[];grp.friends=[];try{f()}finally{gpsFix=sv[0];trail=sv[1];grp.friends=sv[2]}}
function drawMap(){if(RPON)swapOwn(drawMap0);else drawMap0()}
function draw3d(){var gh=false;if(!route){route=getGhost();gh=true}
  try{if(RPON)swapOwn(draw3d0);else draw3d0()}finally{if(gh)route=null}}
function reqDraw(){if(raf)return;raf=requestAnimationFrame(function(){raf=0;if(mode3d)draw3d();else drawMap();if(RPREC)rpRecFrame()})}

/* ================= elevation profile ================= */
var pv={a:0,b:1},rg={on:false,a:null,b:null};
function drawProfile(cv,tall){
  var s=setup(cv),c=s.c,W=s.w,H=s.h;c.clearRect(0,0,W,H);
  if(!route){c.fillStyle=css("--muted");c.font="14px "+css("--font");c.textAlign="center";c.fillText("ยังไม่มีเส้นทาง",W/2,H/2);return}
  var fz=cv.id==="prof3"||cv.id==="prof2",L=tall?42:34,R=10,T=tall?22:16,B=22,pw=W-L-R,tot=route.total,mn=1e9,mx=-1e9,i,va=0,vb=tot;
  if(fz){va=pv.a*tot;vb=pv.b*tot}
  var i0=Math.max(0,Math.floor(va/route.step)),i1=Math.min(route.n,Math.ceil(vb/route.step));
  for(i=i0;i<=i1;i++){var e=route.se[i];if(e<mn)mn=e;if(e>mx)mx=e}
  mn=Math.floor(mn/50)*50;mx=Math.ceil(mx/50)*50;if(mx<=mn)mx=mn+50;
  var Y=function(e){return T+(1-(e-mn)/(mx-mn))*(H-T-B)},X=function(m){return L+(m-va)/(vb-va)*pw};
  c.fillStyle="rgba(110,180,220,.10)";c.fillRect(L,T,pw,H-T-B);
  c.font="11px "+css("--mono");c.fillStyle=css("--muted");c.textBaseline="alphabetic";c.textAlign="right";c.strokeStyle=css("--line");c.lineWidth=1;
  for(var gk=0;gk<=4;gk++){var gev=mn+(mx-mn)*gk/4,gy=Y(gev);c.beginPath();c.moveTo(L,gy+.5);c.lineTo(W-R,gy+.5);c.stroke();c.fillText(Math.round(gev),L-5,gy+4)}
  c.strokeRect(L+.5,T+.5,pw-1,H-T-B-1);
  var spanKm=(vb-va)/1000,stepKm=[.1,.2,.5,1,2,5,10,20].filter(function(q){return spanKm/q<=(fz?12:8)})[0]||20;if(!fz)stepKm=tot/1000>40?10:(tot/1000>15?5:2);c.textAlign="center";
  for(var k=Math.ceil(va/1000/stepKm);k*stepKm*1000<=vb;k++){c.fillText(+(k*stepKm).toFixed(2),X(k*stepKm*1000),H-6)}
  c.save();c.beginPath();c.rect(L,0,pw+R,H-B+8);c.clip();
  // แท่งสีตามความชัน
  var sel=selSeg,cols=Math.floor(pw),bw=pw/cols,riB=idxAt(runnerKm());
  for(var x=0;x<cols;x++){
    var m0=va+x/cols*(vb-va),idx=clamp(Math.round(m0/route.step),0,route.n),top=Y(route.se[idx]);
    var inSel=!sel||(idx>=sel.a&&idx<=sel.b);
    c.globalAlpha=inSel?(idx<riB?.35:1):.28;c.fillStyle=gc(route.grade[idx]);
    c.fillRect(L+x*bw,top,bw+.6,H-B-top);
  }
  c.globalAlpha=1;
  c.beginPath();var first=true,stp=Math.max(1,Math.round((i1-i0)/Math.max(200,pw)));for(i=i0;i<=i1;i+=stp){var ox=X(i*route.step),oy=Y(route.se[i]);if(first){c.moveTo(ox,oy);first=false}else c.lineTo(ox,oy)}
  c.strokeStyle=css("--ink");c.lineWidth=tall?1.8:1.4;c.lineJoin="round";c.stroke();
  if(rg.a!=null&&rg.b!=null&&Math.abs(rg.b-rg.a)>0){var xa=X(Math.min(rg.a,rg.b)*1000),xb=X(Math.max(rg.a,rg.b)*1000);
    c.fillStyle=css("--accent");c.globalAlpha=.18;c.fillRect(xa,T,xb-xa,H-B-T);c.globalAlpha=1;c.strokeStyle=css("--accent");c.lineWidth=2;
    c.beginPath();c.moveTo(xa,T);c.lineTo(xa,H-B);c.moveTo(xb,T);c.lineTo(xb,H-B);c.stroke()}
  if(tall){ // เลขทางขึ้น
    c.font="600 10px "+css("--mono");c.textAlign="center";var lastX=-99;
    climbs.forEach(function(s){var pk=s.b,x=X(pk*route.step);if(x-lastX<16)return;lastX=x;
      c.fillStyle=css("--ink");c.fillText(s.cn,x,Math.max(T-6,Y(route.se[pk])-4))});
  }
  // จุดบริการ/Cutoff (สไตล์เดียวกับกราฟแผน)
  var stn=[];cps.forEach(function(cp){stn.push({name:cp.name,km:cp.km,cut:cp.time+(cpDay(cp)>0?" +"+cpDay(cp):"")})});(S.xst||[]).forEach(function(x){stn.push({name:x.name,km:x.km})});
  stn.sort(function(a,b){return a.km-b.km});
  var acc=css("--accent"),lastLx=-99;
  stn.forEach(function(p){var x=X(Math.min(p.km*1000,tot));c.setLineDash([4,4]);c.strokeStyle=acc;c.lineWidth=1.3;c.beginPath();c.moveTo(x,T);c.lineTo(x,H-B);c.stroke();c.setLineDash([]);
    if(!tall){if(x-lastLx>26){c.font="600 10px "+css("--font");c.fillStyle=css("--ink");c.textAlign="center";c.fillText(shortName(p.name),clamp(x,22,W-22),T-4);lastLx=x}}
    else{c.save();c.translate(x-4,H-B-6);c.rotate(-Math.PI/2);c.textAlign="left";c.fillStyle=css("--ink");c.font="600 10px "+css("--mono");var t1=shortName(p.name)+" "+(+p.km.toFixed(1))+"km";c.fillText(t1,0,0);
      if(p.cut){var w1=c.measureText(t1+" ").width;c.fillStyle=css("--bad");c.fillText("CUT "+p.cut,w1,0)}c.restore()}});
  c.setLineDash([]);
  // ตำแหน่งเรา
  var rk=clamp(runnerKm()*1000,0,tot),rx=X(rk),ri=idxAt(runnerKm());
  c.strokeStyle=css("--ink");c.lineWidth=2;c.beginPath();c.moveTo(rx,T);c.lineTo(rx,H-B);c.stroke();
  c.beginPath();c.arc(rx,Y(route.se[ri]),5,0,6.283);c.fillStyle=css("--surface");c.fill();c.lineWidth=2.5;c.stroke();
  spriteAt(c,myAv(),rx,Y(route.se[ri])-4,tall?28:20);
  grp.friends.forEach(function(f){
    if(f.km==null)return;var fx=X(clamp(f.km*1000,0,tot)),fi=idxAt(f.km);
    c.globalAlpha=f.stale?.45:1;c.strokeStyle=f.color;c.lineWidth=1.5;c.beginPath();c.moveTo(fx,T);c.lineTo(fx,H-B);c.stroke();
    c.beginPath();c.arc(fx,Y(route.se[fi]),3.5,0,6.283);c.fillStyle=f.color;c.fill();
    spriteAt(c,f.av,fx,Y(route.se[fi])-4,tall?28:20);
    if(tall){c.font="600 10px "+css("--font");c.textAlign="center";c.lineWidth=3;c.strokeStyle=css("--surface");c.strokeText(f.name,fx,Math.max(Y(route.se[fi])-4,32)+11);c.fillStyle=css("--ink");c.fillText(f.name,fx,Math.max(Y(route.se[fi])-4,32)+11)}
    c.globalAlpha=1});
  if(tall&&scrubKm!=null){var sx=X(clamp(scrubKm*1000,0,tot));c.strokeStyle=css("--accent");c.lineWidth=1.5;c.beginPath();c.moveTo(sx,T);c.lineTo(sx,H-B);c.stroke()}
  c.restore();
}

/* ================= tile map ================= */
function drawLive2d(c,W,H,ws){
  c.lineJoin="round";c.lineCap="round";
  if(trail.length>1){var tcol=(grp.on&&!S.gView&&grp.myColor)?grp.myColor:css("--gps");
    c.beginPath();trail.forEach(function(q,k){var x=W/2+(q[2]-MV.u)*ws,y=H/2+(q[3]-MV.v)*ws;k?c.lineTo(x,y):c.moveTo(x,y)});
    c.strokeStyle=css("--surface");c.globalAlpha=.9;c.lineWidth=8.5;c.stroke();c.strokeStyle=tcol;c.globalAlpha=1;c.lineWidth=5;c.stroke()}
  grp.friends.forEach(function(f){var tr=grp.trails[f.id];if(!tr||tr.length<2)return;
    c.beginPath();tr.forEach(function(q,k){var x=W/2+(q[0]-MV.u)*ws,y=H/2+(q[1]-MV.v)*ws;k?c.lineTo(x,y):c.moveTo(x,y)});
    c.strokeStyle=css("--surface");c.globalAlpha=.85;c.lineWidth=7.5;c.stroke();c.strokeStyle=f.color;c.globalAlpha=f.stale?.5:1;c.lineWidth=4.5;c.stroke();c.globalAlpha=1});
  if(RPON)rpOver2d(c,W,H,ws);
  grp.friends.forEach(function(f){var fx=W/2+(f.u-MV.u)*ws,fy=H/2+(f.v-MV.v)*ws;if(fx<-30||fx>W+30||fy<-30||fy>H+30)return;friendMarker(c,fx,fy,f)});
  if(gpsFix){var gx=W/2+(gpsFix.u-MV.u)*ws,gy=H/2+(gpsFix.v-MV.v)*ws,mg=40075016.686*Math.cos(gpsFix.lat*Math.PI/180)/ws;
    c.beginPath();c.arc(gx,gy,Math.max(9,gpsFix.acc/mg),0,6.283);c.fillStyle=css("--gps");c.globalAlpha=.16;c.fill();c.globalAlpha=1;ownMarker(c,gx,gy)}
  c.font="10px "+css("--font");c.textAlign="right";c.textBaseline="alphabetic";
  var attr=attrText();if(attr){var tw=c.measureText(attr).width;c.fillStyle=css("--surface");c.globalAlpha=.8;c.fillRect(W-tw-12,H-17,tw+10,15);c.globalAlpha=1;c.fillStyle=css("--muted");c.fillText(attr,W-7,H-6)}
}
var DEMC=new Map(),GH=null;
function demElev(lat,lon){var z=12,n=Math.pow(2,z),u=(lon+180)/360,v=merc(lat),x=Math.floor(u*n),y=Math.floor(v*n),url=demUrl(z,x,y),e=DEMC.get(url);
  if(e===undefined){var im=getImg(url);if(!(im.complete&&im.naturalWidth))return null;
    try{var cv=document.createElement("canvas");cv.width=cv.height=256;var g=cv.getContext("2d");g.drawImage(im,0,0,256,256);e=g.getImageData(0,0,256,256).data}catch(er){e=null}
    DEMC.set(url,e);if(DEMC.size>12)DEMC.delete(DEMC.keys().next().value)}
  if(!e)return 0;var px=Math.min(255,Math.floor((u*n-x)*256)),py=Math.min(255,Math.floor((v*n-y)*256)),k=(py*256+px)*4;
  return e[k]*256+e[k+1]+e[k+2]/256-32768}
function getGhost(){ // เส้นทางเปล่า (ไม่แสดงผล) ไว้ให้ 3D ทำงานเมื่อยังไม่มี GPX
  var lat=merc2lat(MV.v),lon=MV.u*360-180,key=Math.round(MV.u*1024)+","+Math.round(MV.v*1024),e=demElev(lat,lon);
  if(GH&&GH.key===key&&(GH.eset||e==null))return GH;
  GH=build({name:"",pts:[[lat,lon,e||0],[lat+0.0002,lon+0.0002,e||0]]});GH.ghost=true;GH.key=key;GH.eset=e!=null;return GH}
var MV={u:.5,v:.5,z:12,w:300,h:300};
var tileCache=new Map();
function tileUrl(z,x,y){return (S.tileUrl||DEF_TILE).replace("{z}",z).replace("{x}",x).replace("{y}",y)}
function getImg(u){
  var im=tileCache.get(u);if(im)return im;
  im=new Image();im.crossOrigin="anonymous";im.onload=reqDraw;
  im.onerror=function(){
    if(!im._noCors){ // บางแหล่งไม่ส่ง CORS: ลองโหลดแบบธรรมดา ใช้ได้เฉพาะแผนที่ 2D (3D ต้องใช้ CORS)
      var i2=new Image();i2._noCors=true;i2.onload=reqDraw;
      i2.onerror=function(){i2._dead=true;setTimeout(function(){tileCache.delete(u)},8000)};
      i2.src=u;tileCache.set(u,i2);
    }
  };
  im.src=u;tileCache.set(u,im);
  if(tileCache.size>900)tileCache.delete(tileCache.keys().next().value);
  return im;
}
function getTile(z,x,y){return getImg(baseUrl(z,x,y))}
function fitRoute(){
  if(!route){if(gpsFix){MV.u=gpsFix.u;MV.v=gpsFix.v;MV.z=Math.max(MV.z,15)}return}
  var u0=1,u1=0,v0=1,v1=0,i,cv=$("map");
  if(cv.clientWidth>0){MV.w=cv.clientWidth;MV.h=cv.clientHeight}
  for(i=0;i<=route.n;i+=3){var u=route.mu[i],v=route.mv[i];if(u<u0)u0=u;if(u>u1)u1=u;if(v<v0)v0=v;if(v>v1)v1=v}
  var du=Math.max(u1-u0,1e-6),dv=Math.max(v1-v0,1e-6);
  MV.u=(u0+u1)/2;MV.v=(v0+v1)/2;
  MV.z=clamp(Math.log(Math.min(MV.w/(du*256),MV.h/(dv*256))*.86)/Math.LN2,3,17);
}
function zoomAt(px,py,dz){
  var ws=256*Math.pow(2,MV.z),wu=MV.u+(px-MV.w/2)/ws,wv=MV.v+(py-MV.h/2)/ws;
  MV.z=clamp(MV.z+dz,3,18);var nws=256*Math.pow(2,MV.z);
  MV.u=wu-(px-MV.w/2)/nws;MV.v=clamp(wv-(py-MV.h/2)/nws,0,1);
}
function setFollow(on){follow=on;$("zFollow").setAttribute("aria-pressed",on?"true":"false");if(on)centerRunner()}
function centerRunner(){if(!route){if(gpsFix){MV.u=gpsFix.u;MV.v=gpsFix.v;if(MV.z<14)MV.z=15}reqDraw();return}var i=idxAt(runnerKm());if(gpsFix){MV.u=gpsFix.u;MV.v=gpsFix.v}else{MV.u=route.mu[i];MV.v=route.mv[i]}if(MV.z<14)MV.z=14.5;reqDraw()}

function drawMap0(){
  var cv=$("map");if(cv.offsetParent===null)return;
  var s=setup(cv),c=s.c,W=s.w,H=s.h;MV.w=W;MV.h=H;
  c.fillStyle=css("--bg");c.fillRect(0,0,W,H);
  var z=MV.z,z0=Math.min(Math.floor(z),17),sc=Math.pow(2,z-z0),n=Math.pow(2,z0),ws=256*Math.pow(2,z);
  // ไทล์
  var cx=MV.u*n*256,cy=MV.v*n*256,T=256*sc,
    x0=Math.floor((cx-W/(2*sc))/256),x1=Math.floor((cx+W/(2*sc))/256),
    y0=Math.max(0,Math.floor((cy-H/(2*sc))/256)),y1=Math.min(n-1,Math.floor((cy+H/(2*sc))/256));
  if((x1-x0+1)*(y1-y0+1)<=60){
    for(var ty=y0;ty<=y1;ty++)for(var tx=x0;tx<=x1;tx++){
      var im=getTile(z0,((tx%n)+n)%n,ty);
      if(im.complete&&im.naturalWidth)c.drawImage(im,W/2+(tx*256-cx)*sc,H/2+(ty*256-cy)*sc,T+.5,T+.5);
    }
  }
  if(!route){drawLive2d(c,W,H,ws);return}
  var X=function(i){return W/2+(route.mu[i]-MV.u)*ws},Y=function(i){return H/2+(route.mv[i]-MV.v)*ws},i;
  c.lineJoin="round";c.lineCap="round";
  // เส้นขอบ
  c.beginPath();for(i=0;i<=route.n;i+=2){i?c.lineTo(X(i),Y(i)):c.moveTo(X(i),Y(i))}
  c.strokeStyle=css("--surface");c.globalAlpha=.92;c.lineWidth=12;c.stroke();c.globalAlpha=1;
  // สีตามความชัน ทุก 80 ม. ช่วงที่ผ่านแล้วเป็นสีเทาจาง วาดก่อน เพื่อให้ช่วงที่ยังไม่ผ่านอยู่ด้านบนเสมอ
  var chunk=Math.max(2,Math.round(80/route.step)),riP=idxAt(runnerKm());
  for(var pass=0;pass<2;pass++){
    for(i=0;i<route.n;i+=chunk){
      var e=Math.min(route.n,i+chunk),done=e<=riP;
      if((pass===0)!==done)continue;
      var g=(route.se[e]-route.se[i])/((e-i)*route.step)*100;
      c.beginPath();c.moveTo(X(i),Y(i));
      var q=i+Math.max(1,Math.floor(chunk/2));if(q<e)c.lineTo(X(q),Y(q));c.lineTo(X(e),Y(e));
      if(done){c.strokeStyle=css("--muted");c.globalAlpha=.55;c.lineWidth=6}else{c.strokeStyle=gc(g);c.globalAlpha=1;c.lineWidth=8}
      c.stroke();
    }
  }
  c.globalAlpha=1;
  // ลูกศรบอกทิศทางวิ่ง เฉพาะช่วงที่ยังไม่ผ่าน
  var mpp=40075016.686*Math.cos(route.lat[Math.min(riP,route.n)]*Math.PI/180)/ws,ad=Math.max(5,Math.round(70*mpp/route.step));
  for(i=Math.max(ad,Math.ceil((riP+1)/ad)*ad);i<route.n-2;i+=ad){
    var ax=X(i),ay=Y(i);if(ax<-10||ax>W+10||ay<-10||ay>H+10)continue;
    var ang=Math.atan2(Y(i+2)-ay,X(i+2)-ax);
    c.save();c.translate(ax,ay);c.rotate(ang);c.beginPath();c.moveTo(6,0);c.lineTo(-4,-4.5);c.lineTo(-4,4.5);c.closePath();
    c.fillStyle=css("--surface");c.fill();c.lineWidth=1.5;c.strokeStyle=css("--ink");c.stroke();c.restore();
  }
  // ช่วงที่เลือก
  if(selSeg){c.beginPath();for(i=selSeg.a;i<=selSeg.b;i++){i>selSeg.a?c.lineTo(X(i),Y(i)):c.moveTo(X(i),Y(i))}
    c.strokeStyle=css("--ink");c.lineWidth=2;c.stroke()}
  // CP
  c.font="600 12px "+css("--mono");c.textBaseline="middle";
  cps.forEach(function(cp){var j=idxAt(Math.min(cp.km,route.total/1000)),x=X(j),y=Y(j);
    c.beginPath();c.arc(x,y,6,0,6.283);c.fillStyle=css("--surface");c.fill();c.lineWidth=2.5;c.strokeStyle=css("--ink");c.stroke();
    var right=x>W-80;c.textAlign=right?"right":"left";
    c.lineWidth=3;c.strokeStyle=css("--surface");c.strokeText(cp.name,x+(right?-11:11),y-11);
    c.fillStyle=css("--ink");c.fillText(cp.name,x+(right?-11:11),y-11)});
  c.beginPath();c.arc(X(0),Y(0),5,0,6.283);c.fillStyle=css("--ok");c.fill();c.lineWidth=2;c.strokeStyle=css("--surface");c.stroke();
  // ตำแหน่งเรา
  var ri=idxAt(runnerKm());
  c.beginPath();c.arc(X(ri),Y(ri),(RPON?.01:13),0,6.283);c.fillStyle=css("--accent");c.globalAlpha=.25;c.fill();c.globalAlpha=1;
  if(gpsFix){c.beginPath();c.arc(X(ri),Y(ri),7,0,6.283);c.fillStyle=css("--accent");c.fill();c.lineWidth=2.5;c.strokeStyle=css("--surface");c.stroke()}else ownMarker(c,X(ri),Y(ri));
  // รอยทางที่เดินจริง
  if(trail.length>1){
    var tcol=(grp.on&&!S.gView&&grp.myColor)?grp.myColor:css("--gps");
    c.beginPath();trail.forEach(function(q,k){var x=W/2+(q[2]-MV.u)*ws,y=H/2+(q[3]-MV.v)*ws;k?c.lineTo(x,y):c.moveTo(x,y)});
    c.strokeStyle=css("--surface");c.globalAlpha=.9;c.lineWidth=8.5;c.stroke();
    c.strokeStyle=tcol;c.globalAlpha=1;c.lineWidth=5;c.stroke();c.globalAlpha=1;
  }
  // ตำแหน่ง GPS จริง
  if(gpsFix){
    var gx=W/2+(gpsFix.u-MV.u)*ws,gy=H/2+(gpsFix.v-MV.v)*ws,mg=40075016.686*Math.cos(gpsFix.lat*Math.PI/180)/ws,ar=Math.max(9,gpsFix.acc/mg);
    if(offRoute&&gpsFix.ni!=null){
      var nx=X(gpsFix.ni),ny=Y(gpsFix.ni);
      c.beginPath();c.moveTo(gx,gy);c.lineTo(nx,ny);c.setLineDash([6,5]);c.lineWidth=2.5;c.strokeStyle=css("--bad");c.stroke();c.setLineDash([]);
      c.beginPath();c.arc(nx,ny,5,0,6.283);c.fillStyle=css("--bad");c.fill();
      c.font="600 12px "+css("--mono");c.textAlign="center";c.textBaseline="alphabetic";
      var lt=Math.round(gpsFix.off)+" ม.",lx=(gx+nx)/2,ly=(gy+ny)/2-6;
      c.lineWidth=3;c.strokeStyle=css("--surface");c.strokeText(lt,lx,ly);c.fillStyle=css("--bad");c.fillText(lt,lx,ly);
    }
    c.beginPath();c.arc(gx,gy,ar,0,6.283);c.fillStyle=css("--gps");c.globalAlpha=.16;c.fill();c.globalAlpha=1;
    ownMarker(c,gx,gy);
  }
  if(RPON)rpOver2d(c,W,H,ws);
  // รอยทางของเพื่อน
  grp.friends.forEach(function(f){var tr=grp.trails[f.id];if(!tr||tr.length<2)return;
    c.beginPath();tr.forEach(function(q,k){var x=W/2+(q[0]-MV.u)*ws,y=H/2+(q[1]-MV.v)*ws;k?c.lineTo(x,y):c.moveTo(x,y)});
    c.strokeStyle=css("--surface");c.globalAlpha=.85;c.lineWidth=7.5;c.stroke();c.strokeStyle=f.color;c.globalAlpha=f.stale?.5:1;c.lineWidth=4.5;c.stroke();c.globalAlpha=1});
  // เพื่อนในกลุ่ม
  grp.friends.forEach(function(f){var fx=W/2+(f.u-MV.u)*ws,fy=H/2+(f.v-MV.v)*ws;if(fx<-30||fx>W+30||fy<-30||fy>H+30)return;friendMarker(c,fx,fy,f)});
  // เครดิต
  c.font="10px "+css("--font");c.textAlign="right";c.textBaseline="alphabetic";
  var attr=attrText();
  if(attr){var tw=c.measureText(attr).width;c.fillStyle=css("--surface");c.globalAlpha=.8;c.fillRect(W-tw-12,H-17,tw+10,15);c.globalAlpha=1;c.fillStyle=css("--muted");c.fillText(attr,W-7,H-6)}
}
(function mapInput(){
  var cv=$("map"),ptrs=new Map(),prevD=0;
  function pos(e){var r=cv.getBoundingClientRect();return {x:e.clientX-r.left,y:e.clientY-r.top}}
  cv.addEventListener("pointerdown",function(e){try{cv.setPointerCapture(e.pointerId)}catch(x){}ptrs.set(e.pointerId,pos(e));prevD=0;cv.style.cursor="grabbing"});
  cv.addEventListener("pointermove",function(e){
    if(!ptrs.has(e.pointerId))return;var p=pos(e),o=ptrs.get(e.pointerId),ws=256*Math.pow(2,MV.z);
    if(ptrs.size===1){MV.u-=(p.x-o.x)/ws;MV.v=clamp(MV.v-(p.y-o.y)/ws,0,1);if(follow&&(Math.abs(p.x-o.x)+Math.abs(p.y-o.y)>2))setFollow(false)}
    ptrs.set(e.pointerId,p);
    if(ptrs.size===2){var a=Array.from(ptrs.values()),d=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);
      if(prevD>0&&d>0)zoomAt((a[0].x+a[1].x)/2,(a[0].y+a[1].y)/2,Math.log(d/prevD)/Math.LN2);prevD=d}
    reqDraw();
  });
  function up(e){ptrs.delete(e.pointerId);prevD=0;cv.style.cursor="grab"}
  cv.addEventListener("pointerup",up);cv.addEventListener("pointercancel",up);
  cv.addEventListener("wheel",function(e){e.preventDefault();var p=pos(e);zoomAt(p.x,p.y,-e.deltaY*0.0018);reqDraw()},{passive:false});
  $("zIn").onclick=function(){zoomAt(MV.w/2,MV.h/2,1);reqDraw()};
  $("zOut").onclick=function(){zoomAt(MV.w/2,MV.h/2,-1);reqDraw()};
  $("zFit").onclick=function(){setFollow(false);fitRoute();reqDraw()};
  $("zFollow").onclick=function(){setFollow(!follow);reqDraw()};
})();

/* ================= satellite + 3D ================= */
var DEF_SAT="https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}";
var DEF_SAT_ATTR="Imagery © Esri, Maxar, Earthstar Geographics";
var DEF_DEM="https://s3.amazonaws.com/elevation-tiles-prod/terrarium/{z}/{x}/{y}.png";
var DEM_ATTR="ความสูง: Mapzen / AWS Terrain Tiles";
var mode3d=false,orbit=false,cam={b:0,p:55},EXS=[1,1.5,2,3,5];
var G={ok:null,gl:null,tex:new Map(),routeFor:null,lastRi:-2,lastSel:null,lastMuted:"",demOn:0,VP:null,u0:0,v0:0,mpu:1,base:0,eleMean:0,exI:0};

function baseUrl(z,x,y){
  var t=S.base==="sat"?(S.satUrl||DEF_SAT):(S.tileUrl||DEF_TILE);
  return t.replace("{z}",z).replace("{x}",x).replace("{y}",y);
}
function demUrl(z,x,y){return (S.demUrl||DEF_DEM).replace("{z}",z).replace("{x}",x).replace("{y}",y)}
function attrText(){
  if(S.base==="sat")return S.satUrl?(S.satAttr||""):DEF_SAT_ATTR;
  return S.tileUrl?(S.tileAttr||""):DEF_ATTR;
}
function setBase(b){
  S.base=b;save();$("mRoad").setAttribute("aria-pressed",b==="road");$("mSat").setAttribute("aria-pressed",b==="sat");reqDraw();
}
$("mRoad").onclick=function(){setBase("road")};
$("mSat").onclick=function(){setBase("sat")};

/* ---- matrices (column-major) ---- */
function m4persp(f,a,n,fr){var t=1/Math.tan(f/2),o=new Float32Array(16);o[0]=t/a;o[5]=t;o[10]=(fr+n)/(n-fr);o[11]=-1;o[14]=2*fr*n/(n-fr);return o}
function m4look(e,c,u){
  var f=[c[0]-e[0],c[1]-e[1],c[2]-e[2]],l=Math.hypot(f[0],f[1],f[2]);f=[f[0]/l,f[1]/l,f[2]/l];
  var s=[f[1]*u[2]-f[2]*u[1],f[2]*u[0]-f[0]*u[2],f[0]*u[1]-f[1]*u[0]];l=Math.hypot(s[0],s[1],s[2]);s=[s[0]/l,s[1]/l,s[2]/l];
  var v=[s[1]*f[2]-s[2]*f[1],s[2]*f[0]-s[0]*f[2],s[0]*f[1]-s[1]*f[0]],m=new Float32Array(16);
  m[0]=s[0];m[4]=s[1];m[8]=s[2];m[12]=-(s[0]*e[0]+s[1]*e[1]+s[2]*e[2]);
  m[1]=v[0];m[5]=v[1];m[9]=v[2];m[13]=-(v[0]*e[0]+v[1]*e[1]+v[2]*e[2]);
  m[2]=-f[0];m[6]=-f[1];m[10]=-f[2];m[14]=f[0]*e[0]+f[1]*e[1]+f[2]*e[2];m[15]=1;return m;
}
function m4mul(a,b){var o=new Float32Array(16);for(var i=0;i<4;i++)for(var j=0;j<4;j++){var s=0;for(var k=0;k<4;k++)s+=a[k*4+i]*b[j*4+k];o[j*4+i]=s}return o}
function hexRGB(h){h=(h||"").trim();if(h[0]!=="#")return [.5,.5,.5];if(h.length===4)h="#"+h[1]+h[1]+h[2]+h[2]+h[3]+h[3];
  return [parseInt(h.substr(1,2),16)/255,parseInt(h.substr(3,2),16)/255,parseInt(h.substr(5,2),16)/255]}

/* ---- shaders ---- */
var VS_T=[
"precision highp float;",
"attribute vec2 aG;",
"uniform mat4 uVP;uniform vec3 uTile;uniform vec4 uDemT;uniform float uGrid,uEx,uBase,uSkirt;uniform vec3 uImgT;",
"uniform highp sampler2D uDem;",
"varying vec2 vUV;varying float vSh;",
"float dec(highp vec4 c){return c.r*65280.0+c.g*255.0+c.b*0.99609375-32768.0;}",
"highp vec4 tap(vec2 p){vec2 e=vec2(0.5/256.0);return texture2D(uDem,clamp(p,e,1.0-e));}",
"float hAt(vec2 g){vec2 t=uDemT.xy+g*uDemT.z;vec2 p=t*256.0-0.5;vec2 i=floor(p);vec2 f=p-i;vec2 b=(i+0.5)/256.0;",
" float h00=dec(tap(b)),h10=dec(tap(b+vec2(1.0/256.0,0.0))),h01=dec(tap(b+vec2(0.0,1.0/256.0))),h11=dec(tap(b+vec2(1.0/256.0)));",
" return mix(mix(h00,h10,f.x),mix(h01,h11,f.x),f.y);}",
"void main(){",
" vec2 g=clamp((aG-1.0)/uGrid,0.0,1.0);",
" float sk=(aG.x<0.5||aG.y<0.5||aG.x>uGrid+1.5||aG.y>uGrid+1.5)?1.0:0.0;",
" float h=0.0;float sh=1.0;",
" if(uDemT.w>0.5){",
"  h=hAt(g);float d=2.0/uGrid;",
"  vec2 gx1=min(g+vec2(d,0.0),1.0),gx0=max(g-vec2(d,0.0),0.0),gy1=min(g+vec2(0.0,d),1.0),gy0=max(g-vec2(0.0,d),0.0);",
"  float dzx=(hAt(gx1)-hAt(gx0))*uEx/((gx1.x-gx0.x)*uTile.z);",
"  float dzy=-(hAt(gy1)-hAt(gy0))*uEx/((gy1.y-gy0.y)*uTile.z);",
"  vec3 n=normalize(vec3(-dzx,-dzy,1.0));",
"  sh=0.5+0.65*clamp(dot(n,normalize(vec3(-0.55,0.6,0.75))),0.0,1.0);",
" }",
" float z=uDemT.w>0.5?(h-uBase)*uEx:0.0;",
" z-=sk*uSkirt;",
" vec2 w=vec2(uTile.x+g.x*uTile.z,uTile.y-g.y*uTile.z);",
" vUV=uImgT.xy+g*uImgT.z;vSh=sh;gl_Position=uVP*vec4(w,z,1.0);}"
].join("\n");
var FS_T=[
"precision mediump float;varying vec2 vUV;varying float vSh;uniform sampler2D uImg;uniform float uHasImg;uniform vec3 uBg;",
"void main(){vec3 c=uHasImg>0.5?texture2D(uImg,vUV).rgb:uBg;gl_FragColor=vec4(c*vSh,1.0);}"
].join("\n");
var VS_R=[
"precision highp float;attribute vec3 aP,aQ;attribute vec2 aS;attribute vec3 aC;",
"uniform mat4 uVP;uniform vec2 uRes;uniform float uW,uEx,uBase,uDemOn,uLift,uCase;uniform vec3 uCaseC;",
"varying vec3 vC;",
"vec4 pr(vec3 p){return uVP*vec4(p.xy,(p.z-uBase)*uEx*uDemOn+uLift,1.0);}",
"void main(){vec4 p=pr(aP),q=pr(aQ);vec2 sp=p.xy/p.w*uRes*0.5,sq=q.xy/q.w*uRes*0.5;",
" vec2 dv=aS.y<0.5?sq-sp:sp-sq;float l=length(dv);vec2 dir=l>0.0001?dv/l:vec2(1.0,0.0);",
" sp+=(aS.y<0.5?-dir:dir)*uW*0.5;sp+=vec2(-dir.y,dir.x)*aS.x*uW*0.5;",
" gl_Position=vec4(sp/(uRes*0.5)*p.w,p.z,p.w);vC=uCase>0.5?uCaseC:aC;}"
].join("\n");
var FS_R="precision mediump float;varying vec3 vC;void main(){gl_FragColor=vec4(vC,1.0);}";

function compile(gl,type,src){var s=gl.createShader(type);gl.shaderSource(s,src);gl.compileShader(s);
  if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(s));return s}
function program(gl,vs,fs){var p=gl.createProgram();gl.attachShader(p,compile(gl,gl.VERTEX_SHADER,vs));gl.attachShader(p,compile(gl,gl.FRAGMENT_SHADER,fs));
  gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(p));
  var u={},n=gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS),i;for(i=0;i<n;i++){var nm=gl.getActiveUniform(p,i).name;u[nm]=gl.getUniformLocation(p,nm)}
  return {p:p,u:u}}

function glInit(){
  if(G.ok!==null)return G.ok;
  try{
    var cv=$("glc"),gl=cv.getContext("webgl2",{antialias:true,alpha:false})||cv.getContext("webgl",{antialias:true,alpha:false});
    if(!gl)throw new Error("no webgl");
    if(gl.getParameter(gl.MAX_VERTEX_TEXTURE_IMAGE_UNITS)<1)throw new Error("no vtf");
    if(!(window.WebGL2RenderingContext&&gl instanceof WebGL2RenderingContext)&&!gl.getExtension("OES_element_index_uint"))throw new Error("no uint index");
    G.gl=gl;G.T=program(gl,VS_T,FS_T);G.R=program(gl,VS_R,FS_R);
    // ตาข่ายของไทล์: (N+3)^2 จุด รวมขอบกันรอยแยก (skirt)
    var N=64,M=N+3,vs=new Float32Array(M*M*2),ix=[],i,j;
    for(j=0;j<M;j++)for(i=0;i<M;i++){vs[(j*M+i)*2]=i;vs[(j*M+i)*2+1]=j}
    for(j=0;j<M-1;j++)for(i=0;i<M-1;i++){var a=j*M+i,b=a+1,c=a+M,d=c+1;ix.push(a,c,b,b,c,d)}
    G.grid=N;G.nIdx=ix.length;
    G.bufG=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,G.bufG);gl.bufferData(gl.ARRAY_BUFFER,vs,gl.STATIC_DRAW);
    G.bufI=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,G.bufI);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(ix),gl.STATIC_DRAW);
    G.blank=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,G.blank);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,1,1,0,gl.RGBA,gl.UNSIGNED_BYTE,new Uint8Array([128,128,128,255]));
    G.ok=true;
  }catch(e){G.ok=false;G.err=e&&e.message}
  return G.ok;
}

function texFor(img,isDem){
  var gl=G.gl;
  if(!img||!img.complete||!img.naturalWidth||img._noCors||img._bad)return null;
  var t=G.tex.get(img.src);if(t)return t;
  try{
    t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);
    gl.pixelStorei(gl.UNPACK_COLORSPACE_CONVERSION_WEBGL,isDem?gl.NONE:gl.BROWSER_DEFAULT_WEBGL);
    gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL,false);
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,img);
    var f=isDem?gl.NEAREST:gl.LINEAR,wi=img.naturalWidth,hi=img.naturalHeight,pot=(wi&(wi-1))===0&&(hi&(hi-1))===0,isG2=!!(window.WebGL2RenderingContext&&gl instanceof WebGL2RenderingContext);
    if(!isDem&&(pot||isG2)){gl.generateMipmap(gl.TEXTURE_2D);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);
      var an=gl.getExtension("EXT_texture_filter_anisotropic");if(an)gl.texParameterf(gl.TEXTURE_2D,an.TEXTURE_MAX_ANISOTROPY_EXT,Math.min(8,gl.getParameter(an.MAX_TEXTURE_MAX_ANISOTROPY_EXT)))}
    else gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,f);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,f);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
  }catch(e){img._bad=true;return null}
  if(G.tex.size>300){var n=0;G.tex.forEach(function(v,k){if(n++<80){gl.deleteTexture(v);G.tex.delete(k)}})}
  G.tex.set(img.src,t);return t;
}

/* ---- ความสูงพื้นจาก DEM ชุดเดียวกับที่วาด + ไทล์สำรองจากระดับที่หยาบกว่า ---- */
function srcChain(urlFn,z,x,y,k0,maxUp){
  var fineU=urlFn(z-k0,x>>k0,y>>k0),res={fine:getImg(fineU),img:null,ox:0,oy:0,sc:1,k:0},k,ok=function(im){return im&&im.complete&&im.naturalWidth&&!im._noCors&&!im._bad};
  if(ok(res.fine)){res.img=res.fine;res.ox=x/Math.pow(2,k0)-(x>>k0);res.oy=y/Math.pow(2,k0)-(y>>k0);res.sc=1/Math.pow(2,k0);res.k=k0;return res}
  var cz=Math.max(0,z-k0-maxUp),cu=urlFn(cz,x>>(z-cz),y>>(z-cz));if(!tileCache.has(cu))getImg(cu);
  for(k=k0+1;k<=k0+maxUp&&z-k>=0;k++){var im=getImg(urlFn(z-k,x>>k,y>>k));
    if(ok(im)){res.img=im;res.ox=x/Math.pow(2,k)-(x>>k);res.oy=y/Math.pow(2,k)-(y>>k);res.sc=1/Math.pow(2,k);res.k=k;break}}
  return res}
var DDC=new Map();
function demData(img){var e=DDC.get(img.src);if(e!==undefined)return e;
  try{var cv=document.createElement("canvas");cv.width=cv.height=256;var g=cv.getContext("2d",{willReadFrequently:true});g.drawImage(img,0,0,256,256);e=g.getImageData(0,0,256,256).data}catch(er){e=null}
  DDC.set(img.src,e);if(DDC.size>80)DDC.delete(DDC.keys().next().value);return e}
function pxH(d,x,y){x=x<0?0:x>255?255:x;y=y<0?0:y>255?255:y;var k=(y*256+x)*4;return d[k]*256+d[k+1]+d[k+2]/256-32768}
function dBil(d,tx,ty){var px=tx*256-0.5,py=ty*256-0.5,ix=Math.floor(px),iy=Math.floor(py),fx=px-ix,fy=py-iy,
  a=pxH(d,ix,iy),b=pxH(d,ix+1,iy),c=pxH(d,ix,iy+1),e=pxH(d,ix+1,iy+1);return (a+(b-a)*fx)*(1-fy)+(c+(e-c)*fx)*fy}
function terrH(u,v){ // ความสูงพื้น ณ (u,v) เหมือนที่ตาข่ายภูมิประเทศวาดจริง; null ถ้านอกกรอบหรือยังไม่มี DEM
  var z0=G.z0;if(!z0||!G.tm)return null;var nt=Math.pow(2,z0),X=u*nt,Y=v*nt,tx=Math.floor(X),ty=Math.floor(Y);
  if(ty<0||ty>=nt)return null;var s=G.tm[(((tx%nt)+nt)%nt)+","+ty];if(!s||!s.img)return null;var d=demData(s.img);if(!d)return null;
  var N=G.grid,fxg=(X-tx)*N,fyg=(Y-ty)*N,i=Math.min(N-1,Math.floor(fxg)),j=Math.min(N-1,Math.floor(fyg)),fx=fxg-i,fy=fyg-j,
  H=function(a,b){return dBil(d,s.ox+a/N*s.sc,s.oy+b/N*s.sc)},ha=H(i,j),hb=H(i+1,j),hc=H(i,j+1),hd=H(i+1,j+1);
  return fx+fy<=1?ha+fx*(hb-ha)+fy*(hc-ha):hd+(1-fx)*(hc-hd)+(1-fy)*(hb-hd)}
window.TCC_3D={terrH:terrH,G:G,draw:reqDraw,MV:function(){return MV}};
function drapeRoute(){ // วางเส้นทางลงบนพื้น DEM; จุดนอกกรอบใช้ความสูง GPX ปรับค่าเฉลี่ยส่วนต่างให้ต่อเนื่อง
  var n=route.n,hz=new Float32Array(n+1),ok=new Uint8Array(n+1),i,sum=0,cn=0;
  for(i=0;i<=n;i++){var h=terrH(route.mu[i],route.mv[i]);if(h!=null){hz[i]=h;ok[i]=1;sum+=h-route.se[i];cn++}}
  var bias=cn?sum/cn:0;G.bias=bias;for(i=0;i<=n;i++)if(!ok[i])hz[i]=route.se[i]+bias;
  var g=G.geo,d,o,P,Q;
  for(i=0;i<n;i++){P=i;Q=i+1;for(d=0;d<4;d++){o=(i*4+d)*8;var f=d<2;g[o+2]=hz[f?P:Q];g[o+5]=hz[f?Q:P]}}
  var gl=G.gl;gl.bindBuffer(gl.ARRAY_BUFFER,G.bufGeo);gl.bufferData(gl.ARRAY_BUFFER,g,gl.STATIC_DRAW)}
/* ---- เส้นทางสำหรับ 3D ---- */
function buildRoute3d(){
  var gl=G.gl,n=route.n,i,u0=0,v0=0,mn=1e9,sum=0;
  for(i=0;i<=n;i++){u0+=route.mu[i];v0+=route.mv[i];if(route.se[i]<mn)mn=route.se[i];sum+=route.se[i]}
  G.u0=u0/(n+1);G.v0=v0/(n+1);G.mpu=40075016.686*Math.cos(route.lat[Math.floor(n/2)]*Math.PI/180);G.base=mn;G.eleMean=sum/(n+1);
  var X=function(k){return (route.mu[k]-G.u0)*G.mpu},Y=function(k){return -(route.mv[k]-G.v0)*G.mpu};
  var geo=new Float32Array(n*4*8),idx=new Uint32Array(n*6),o=0;
  for(i=0;i<n;i++){
    var P=i,Q=i+1,defs=[[P,Q,-1,0],[P,Q,1,0],[Q,P,-1,1],[Q,P,1,1]];
    for(var d=0;d<4;d++){var a=defs[d][0],b=defs[d][1];
      geo[o++]=X(a);geo[o++]=Y(a);geo[o++]=route.se[a];geo[o++]=X(b);geo[o++]=Y(b);geo[o++]=route.se[b];geo[o++]=defs[d][2];geo[o++]=defs[d][3]}
    var v=i*4;idx.set([v,v+1,v+2,v+2,v+1,v+3],i*6);
  }
  G.geo=geo;G.hSig=null;G.hRoute=null;G.nSeg=n;G.bufGeo=G.bufGeo||gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,G.bufGeo);gl.bufferData(gl.ARRAY_BUFFER,geo,gl.STATIC_DRAW);
  G.bufRI=G.bufRI||gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,G.bufRI);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,idx,gl.STATIC_DRAW);
  G.bufCol=G.bufCol||gl.createBuffer();G.col=new Float32Array(n*4*3);
  G.gcol=new Float32Array(n*3);for(i=0;i<n;i++){var c=gcRGB(route.grade[i]);G.gcol[i*3]=c[0]/255;G.gcol[i*3+1]=c[1]/255;G.gcol[i*3+2]=c[2]/255}
  G.routeFor=route;G.lastRi=-2;G.lastSel=null;
}
function updateColors3d(ri){
  var gl=G.gl,n=G.nSeg,muted=css("--muted"),mc=hexRGB(muted),ink=hexRGB(css("--ink")),i,k;
  for(i=0;i<n;i++){
    var c;
    if(selSeg&&i>=selSeg.a&&i<selSeg.b)c=ink;
    else if(i<ri)c=mc;
    else c=[G.gcol[i*3],G.gcol[i*3+1],G.gcol[i*3+2]];
    for(k=0;k<4;k++){var q=(i*4+k)*3;G.col[q]=c[0];G.col[q+1]=c[1];G.col[q+2]=c[2]}
  }
  gl.bindBuffer(gl.ARRAY_BUFFER,G.bufCol);gl.bufferData(gl.ARRAY_BUFFER,G.col,gl.DYNAMIC_DRAW);
  G.lastRi=ri;G.lastSel=selSeg;G.lastMuted=muted;
}

/* ---- วาด 3D ---- */
function draw3d0(){
  var ov=$("map3d");if(ov.offsetParent===null||!route)return;
  if(G.routeFor!==route)buildRoute3d();
  var gl=G.gl,r=ov.getBoundingClientRect(),W=r.width,H=r.height,dpr=Math.min(window.devicePixelRatio||1,2);
  var gw=Math.round(W*dpr),gh=Math.round(H*dpr),glc=$("glc");
  if(glc.width!==gw||glc.height!==gh){glc.width=gw;glc.height=gh}
  if(ov.width!==gw||ov.height!==gh){ov.width=gw;ov.height=gh}
  MV.w=W;MV.h=H;
  var ex=EXS[G.exI],ri=idxAt(runnerKm());
  if(G.lastRi!==ri||G.lastSel!==selSeg||G.lastMuted!==css("--muted"))updateColors3d(ri);
  // กล้อง
  var fov=0.7854,mpp=G.mpu/(256*Math.pow(2,MV.z)),d=(H*mpp/2)/Math.tan(fov/2);
  var pr=clamp(cam.p,2,75)*Math.PI/180,bb=cam.b*Math.PI/180,hx=Math.sin(bb),hy=Math.cos(bb);
  var tx=(MV.u-G.u0)*G.mpu,ty=-(MV.v-G.v0)*G.mpu,tz=G.demOn?(G.eleMean-G.base)*ex:0;
  var eye=[tx-d*Math.sin(pr)*hx,ty-d*Math.sin(pr)*hy,tz+d*Math.cos(pr)];
  var VP=m4mul(m4persp(fov,W/H,d*0.02,d*60),m4look(eye,[tx,ty,tz],[0,0,1]));G.VP=VP;
  // พื้นหลัง
  var bg=hexRGB(css("--bg"));
  gl.viewport(0,0,gw,gh);gl.clearColor(bg[0],bg[1],bg[2],1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  // ภูมิประเทศ
  var T=G.T,z0=clamp(Math.round(MV.z),3,16),nt=Math.pow(2,z0),cx=Math.floor(MV.u*nt),cy=Math.floor(MV.v*nt),R=z0>=13?3:2;
  var surf=hexRGB(css("--surface")),k0=Math.max(0,z0-14),centerDem=0,loading=0,imgFail=0,tl=[],sig=z0+":",tq,ty2,tx2;
  G.z0=z0;G.k0=k0;G.tm={};
  for(ty2=cy-R;ty2<=cy+R;ty2++){if(ty2<0||ty2>=nt)continue;for(tx2=cx-R;tx2<=cx+R;tx2++)tl.push({tx:tx2,ty:ty2,wx:((tx2%nt)+nt)%nt,d:Math.abs(tx2-cx)+Math.abs(ty2-cy)})}
  tl.sort(function(a,b){return a.d-b.d});
  gl.useProgram(T.p);gl.enable(gl.DEPTH_TEST);gl.depthFunc(gl.LEQUAL);gl.disable(gl.BLEND);
  gl.bindBuffer(gl.ARRAY_BUFFER,G.bufG);var aG=gl.getAttribLocation(T.p,"aG");gl.enableVertexAttribArray(aG);gl.vertexAttribPointer(aG,2,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,G.bufI);
  gl.uniformMatrix4fv(T.u.uVP,false,VP);gl.uniform1f(T.u.uGrid,G.grid);gl.uniform1f(T.u.uEx,ex);gl.uniform1f(T.u.uBase,G.base);gl.uniform1f(T.u.uSkirt,500);
  gl.uniform3f(T.u.uBg,surf[0],surf[1],surf[2]);gl.uniform1i(T.u.uImg,0);gl.uniform1i(T.u.uDem,1);
  for(tq=0;tq<tl.length;tq++){
    var tt=tl[tq],wx=tt.wx;ty2=tt.ty;tx2=tt.tx;
    var isrc=srcChain(baseUrl,z0,wx,ty2,0,4),dsrc=srcChain(demUrl,z0,wx,ty2,k0,4),img=isrc.fine,tex=isrc.img?texFor(isrc.img,false):null,dtex=dsrc.img?texFor(dsrc.img,true):null;
    G.tm[wx+","+ty2]=dsrc;sig+=(dtex?dsrc.k:"x");
    if(!tex){if(img&&img._noCors&&img.complete&&img.naturalWidth)imgFail++;else if(img&&img._bad)imgFail++;else if(!(img&&img._dead))loading++}
    gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,tex||G.blank);gl.uniform1f(T.u.uHasImg,tex?1:0);
    gl.uniform3f(T.u.uImgT,tex?isrc.ox:0,tex?isrc.oy:0,tex?isrc.sc:1);
    gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,dtex||G.blank);
    gl.uniform4f(T.u.uDemT,dtex?dsrc.ox:0,dtex?dsrc.oy:0,dtex?dsrc.sc:1,dtex?1:0);
    gl.uniform3f(T.u.uTile,(tx2/nt-G.u0)*G.mpu,-(ty2/nt-G.v0)*G.mpu,G.mpu/nt);
    gl.drawElements(gl.TRIANGLES,G.nIdx,gl.UNSIGNED_SHORT,0);
    if(dtex&&tx2===cx&&ty2===cy)centerDem=1;
  }
  gl.disableVertexAttribArray(aG);
  // โหลดล่วงหน้าระดับซูมถัดไปตอนที่ว่าง
  var pk=z0+"/"+cx+"/"+cy;
  if(!loading&&G.pfKey!==pk&&z0<16){G.pfKey=pk;var pz=z0+1,pn=Math.pow(2,pz),px0=cx*2-1,py0=cy*2-1,pi,pj;
    for(pj=0;pj<4;pj++)for(pi=0;pi<4;pi++){var qx=((px0+pi)%pn+pn)%pn,qy=py0+pj;if(qy<0||qy>=pn)continue;getImg(baseUrl(pz,qx,qy));if(pz<=14)getImg(demUrl(pz,qx,qy))}}
  // ความสูงของเส้นทาง = ความสูงพื้นที่วาดจริง (DEM) เมื่อไทล์เปลี่ยนระดับจึงคำนวณใหม่
  if(centerDem&&(G.hSig!==sig||G.hRoute!==route)){G.hSig=sig;G.hRoute=route;drapeRoute()}
  var wasOn=G.demOn;G.demOn=centerDem;if(wasOn!==centerDem){reqDraw()}
  // เส้นทาง (ไม่ตรวจความลึก วาดทับเสมอ)
  var Rp=G.R;gl.useProgram(Rp.p);gl.disable(gl.DEPTH_TEST);
  gl.uniformMatrix4fv(Rp.u.uVP,false,VP);gl.uniform2f(Rp.u.uRes,gw,gh);gl.uniform1f(Rp.u.uEx,ex);gl.uniform1f(Rp.u.uBase,G.base);gl.uniform1f(Rp.u.uDemOn,G.demOn);gl.uniform1f(Rp.u.uLift,1.5);
  gl.bindBuffer(gl.ARRAY_BUFFER,G.bufGeo);
  var aP=gl.getAttribLocation(Rp.p,"aP"),aQ=gl.getAttribLocation(Rp.p,"aQ"),aS=gl.getAttribLocation(Rp.p,"aS"),aC=gl.getAttribLocation(Rp.p,"aC");
  gl.enableVertexAttribArray(aP);gl.vertexAttribPointer(aP,3,gl.FLOAT,false,32,0);
  gl.enableVertexAttribArray(aQ);gl.vertexAttribPointer(aQ,3,gl.FLOAT,false,32,12);
  gl.enableVertexAttribArray(aS);gl.vertexAttribPointer(aS,2,gl.FLOAT,false,32,24);
  gl.bindBuffer(gl.ARRAY_BUFFER,G.bufCol);gl.enableVertexAttribArray(aC);gl.vertexAttribPointer(aC,3,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,G.bufRI);
  var cc=hexRGB(css("--surface"));
  gl.uniform1f(Rp.u.uCase,1);gl.uniform3f(Rp.u.uCaseC,cc[0],cc[1],cc[2]);gl.uniform1f(Rp.u.uW,14*dpr);gl.drawElements(gl.TRIANGLES,G.nSeg*6,gl.UNSIGNED_INT,0);
  gl.uniform1f(Rp.u.uCase,0);gl.uniform1f(Rp.u.uW,9*dpr);gl.drawElements(gl.TRIANGLES,G.nSeg*6,gl.UNSIGNED_INT,0);
  gl.disableVertexAttribArray(aP);gl.disableVertexAttribArray(aQ);gl.disableVertexAttribArray(aS);gl.disableVertexAttribArray(aC);

  // ส่วนซ้อนทับ: หมุด ป้าย ตำแหน่ง GPS
  var c=ov.getContext("2d");c.setTransform(dpr,0,0,dpr,0,0);c.clearRect(0,0,W,H);
  var demOn=G.demOn,zOf=function(u,v,k){var h=demOn?terrH(u,v):null;if(h==null)h=route.se[clamp(k||0,0,route.n)]+(G.bias||0);return (h-G.base)*ex*demOn+1.5};
  var proj=function(x,y,z){var m=VP,px=m[0]*x+m[4]*y+m[8]*z+m[12],py=m[1]*x+m[5]*y+m[9]*z+m[13],pw=m[3]*x+m[7]*y+m[11]*z+m[15];
    if(pw<=0)return null;return [(px/pw*0.5+0.5)*W,(1-(py/pw*0.5+0.5))*H]};
  var rp=function(k){return proj((route.mu[k]-G.u0)*G.mpu,-(route.mv[k]-G.v0)*G.mpu,zOf(route.mu[k],route.mv[k],k))};
  c.font="600 12px "+css("--mono");c.textBaseline="middle";c.lineJoin="round";
  if(!route.ghost)cps.forEach(function(cp){var p=rp(idxAt(Math.min(cp.km,route.total/1000)));if(!p)return;
    c.beginPath();c.arc(p[0],p[1],6,0,6.283);c.fillStyle=css("--surface");c.fill();c.lineWidth=2.5;c.strokeStyle=css("--ink");c.stroke();
    var right=p[0]>W-80;c.textAlign=right?"right":"left";var tx3=p[0]+(right?-11:11);
    c.lineWidth=3;c.strokeStyle=css("--surface");c.strokeText(cp.name,tx3,p[1]-11);c.fillStyle=css("--ink");c.fillText(cp.name,tx3,p[1]-11)});
  var strokeLine3=function(pts,col,alpha){ // pts: [u,v,ni]
    var step=Math.max(1,Math.ceil(pts.length/1500));
    var pp=[],k;for(k=0;k<pts.length;k+=step){var q=pts[k],ni=q[2];if(ni==null){ni=nearestIn(merc2lat(q[1]),q[0]*360-180,0,route.n).i;q[2]=ni}
      pp.push(proj((q[0]-G.u0)*G.mpu,-(q[1]-G.v0)*G.mpu,zOf(q[0],q[1],clamp(ni,0,route.n))))}
    if(pp.length<2)return;
    var path=function(){var open=false;c.beginPath();pp.forEach(function(p){if(!p){open=false;return}open?c.lineTo(p[0],p[1]):c.moveTo(p[0],p[1]);open=true})};
    c.lineJoin="round";c.lineCap="round";path();c.strokeStyle=css("--surface");c.globalAlpha=.9*alpha;c.lineWidth=9;c.stroke();
    path();c.strokeStyle=col;c.globalAlpha=alpha;c.lineWidth=5.5;c.stroke();c.globalAlpha=1};
  grp.friends.forEach(function(f){var tr=grp.trails[f.id];if(tr&&tr.length>1)strokeLine3(tr,f.color,f.stale?.5:1)});
  if(trail.length>1){var tr3=trail.map(function(q){return [q[2],q[3],q[4]]});strokeLine3(tr3,(grp.on&&!S.gView&&grp.myColor)?grp.myColor:css("--gps"),1)}
  var s0=route.ghost?null:rp(0);if(s0){c.beginPath();c.arc(s0[0],s0[1],5,0,6.283);c.fillStyle=css("--ok");c.fill();c.lineWidth=2;c.strokeStyle=css("--surface");c.stroke()}
  var rr=rp(ri);
  if(gpsFix){
    var gz=zOf(gpsFix.u,gpsFix.v,clamp(gpsFix.ni!=null?gpsFix.ni:ri,0,route.n)),gp=proj((gpsFix.u-G.u0)*G.mpu,-(gpsFix.v-G.v0)*G.mpu,gz);
    if(gp){
      if(offRoute&&gpsFix.ni!=null){var np=rp(gpsFix.ni);
        if(np){c.beginPath();c.moveTo(gp[0],gp[1]);c.lineTo(np[0],np[1]);c.setLineDash([6,5]);c.lineWidth=2.5;c.strokeStyle=css("--bad");c.stroke();c.setLineDash([]);
          c.beginPath();c.arc(np[0],np[1],5,0,6.283);c.fillStyle=css("--bad");c.fill();
          var lt=Math.round(gpsFix.off)+" ม.";c.textAlign="center";c.textBaseline="alphabetic";c.lineWidth=3;c.strokeStyle=css("--surface");
          c.strokeText(lt,(gp[0]+np[0])/2,(gp[1]+np[1])/2-6);c.fillStyle=css("--bad");c.fillText(lt,(gp[0]+np[0])/2,(gp[1]+np[1])/2-6)}}
      c.beginPath();c.arc(gp[0],gp[1],Math.max(9,gpsFix.acc/mpp),0,6.283);c.fillStyle=css("--gps");c.globalAlpha=.16;c.fill();c.globalAlpha=1;
      ownMarker(c,gp[0],gp[1]);
    }
  }
  if(rr){c.beginPath();c.arc(rr[0],rr[1],(RPON||route.ghost?.01:13),0,6.283);c.fillStyle=css("--accent");c.globalAlpha=.25;c.fill();c.globalAlpha=1;
    if(route.ghost){}else if(gpsFix){c.beginPath();c.arc(rr[0],rr[1],7,0,6.283);c.fillStyle=css("--accent");c.fill();c.lineWidth=2.5;c.strokeStyle=css("--surface");c.stroke()}else if(!route.ghost)ownMarker(c,rr[0],rr[1])}
  grp.friends.forEach(function(f){
    var fp=proj((f.u-G.u0)*G.mpu,-(f.v-G.v0)*G.mpu,zOf(f.u,f.v,clamp(f.ni||0,0,route.n)));if(fp)friendMarker(c,fp[0],fp[1],f)});
  if(RPON)rpOver3d(c,W,H,proj,zOf);
  // สถานะมุมกล้อง + เครดิต
  c.font="10px "+css("--font");c.textBaseline="alphabetic";
  var info="3D · เอียง "+Math.round(cam.p)+"° · สูง ×"+ex,at=[attrText(),G.demOn?DEM_ATTR:""].filter(Boolean).join(" · ");
  var tw=c.measureText(info).width;c.fillStyle=css("--surface");c.globalAlpha=.8;c.fillRect(8,H-19,tw+10,15);c.globalAlpha=1;c.fillStyle=css("--muted");c.textAlign="left";c.fillText(info,13,H-8);
  if(at){c.textAlign="right";tw=c.measureText(at).width;c.fillStyle=css("--surface");c.globalAlpha=.8;c.fillRect(W-tw-12,2,tw+10,15);c.globalAlpha=1;c.fillStyle=css("--muted");c.fillText(at,W-7,13)}
  // ข้อความสถานะ
  var nt2=$("mapNote");
  nt2.textContent=imgFail?"ภาพแผนที่ชุดนี้ไม่อนุญาตให้ใช้ใน 3D (CORS) ลองเปลี่ยนแหล่งภาพในแท็บตั้งค่า":
    (!G.demOn?(loading?"กำลังโหลดภูมิประเทศ... (ต้องออนไลน์ครั้งแรก)":"ยังไม่มีข้อมูลความสูงภูมิประเทศ แสดงเป็นพื้นราบ ตรวจอินเทอร์เน็ตหรือลิงก์ข้อมูลความสูง"):"");
  $("r3N").style.transform="rotate("+(-cam.b)+"deg)";
  if(loading)setTimeout(reqDraw,700); // ไทล์ที่ยังโหลดไม่เสร็จ: วาดซ้ำเมื่อพร้อม
}

function set3d(on){
  if(on&&!glInit()){$("mapNote").textContent="อุปกรณ์หรือเบราว์เซอร์นี้เปิด 3D ไม่ได้ ("+(G.err||"WebGL")+")";return}
  mode3d=on;$("m3d").setAttribute("aria-pressed",on);
  $("map").hidden=on;$("glc").hidden=!on;$("map3d").hidden=!on;$("ctl3d").hidden=!on;
  $("mapNote").textContent="";reqDraw();
}
$("m3d").onclick=function(){set3d(!mode3d)};
$("r3L").onclick=function(){cam.b=(cam.b-30)%360;reqDraw()};
$("r3R").onclick=function(){cam.b=(cam.b+30)%360;reqDraw()};
$("r3N").onclick=function(){cam.b=0;reqDraw()};
$("r3U").onclick=function(){cam.p=clamp(cam.p-10,0,75);reqDraw()};
$("r3D").onclick=function(){cam.p=clamp(cam.p+10,0,75);reqDraw()};
$("r3M").onclick=function(){orbit=!orbit;$("r3M").textContent=orbit?"ลาก:หมุน":"ลาก:เลื่อน";$("r3M").setAttribute("aria-pressed",orbit)};
$("r3E").onclick=function(){G.exI=(G.exI+1)%EXS.length;$("r3E").textContent="สูง×"+EXS[G.exI];S.ex=EXS[G.exI];save();reqDraw()};
(function input3d(){
  var cv=$("map3d"),ptrs=new Map(),prevD=0,prevA=0;
  function pos(e){var r=cv.getBoundingClientRect();return {x:e.clientX-r.left,y:e.clientY-r.top}}
  function pan(dx,dy){
    var mpp=G.mpu/(256*Math.pow(2,MV.z)),b=cam.b*Math.PI/180,k=1/Math.max(Math.cos(clamp(cam.p,0,75)*Math.PI/180),.35);
    var east=-dx*Math.cos(b)*mpp+dy*k*Math.sin(b)*mpp,north=dx*Math.sin(b)*mpp+dy*k*Math.cos(b)*mpp;
    MV.u+=east/G.mpu;MV.v=clamp(MV.v-north/G.mpu,0,1);
  }
  cv.addEventListener("contextmenu",function(e){e.preventDefault()});
  cv.addEventListener("pointerdown",function(e){try{cv.setPointerCapture(e.pointerId)}catch(x){}ptrs.set(e.pointerId,pos(e));prevD=0;prevA=0});
  cv.addEventListener("pointermove",function(e){
    if(!ptrs.has(e.pointerId))return;var p=pos(e),o=ptrs.get(e.pointerId);
    if(ptrs.size===1){
      if(orbit||e.shiftKey||e.buttons===2){cam.b=(cam.b-(p.x-o.x)*0.4)%360;cam.p=clamp(cam.p+(p.y-o.y)*0.3,0,75)}
      else{pan(p.x-o.x,p.y-o.y);if(follow&&Math.abs(p.x-o.x)+Math.abs(p.y-o.y)>2)setFollow(false)}
    }
    ptrs.set(e.pointerId,p);
    if(ptrs.size===2){var a=Array.from(ptrs.values()),d=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y),an=Math.atan2(a[1].y-a[0].y,a[1].x-a[0].x)*180/Math.PI;
      if(prevD>0&&d>0){MV.z=clamp(MV.z+Math.log(d/prevD)/Math.LN2,3,18);var da=an-prevA;if(da>180)da-=360;if(da<-180)da+=360;cam.b=(cam.b-da)%360}
      prevD=d;prevA=an}
    reqDraw();
  });
  function up(e){ptrs.delete(e.pointerId);prevD=0}
  cv.addEventListener("pointerup",up);cv.addEventListener("pointercancel",up);
  cv.addEventListener("wheel",function(e){e.preventDefault();MV.z=clamp(MV.z-e.deltaY*0.0018,3,18);reqDraw()},{passive:false});
})();

/* ================= เต็มจอ ================= */
var full=false;
function updHud(){
  if(!full)return;
  $("mapHud").textContent=$("cLabel").textContent.split(" · ")[0]+" · "+$("count").textContent+" · "+$("sKm").textContent+" · ชัน "+$("sGrade").textContent;
}
function setFull(on){
  full=on;$("mapbox").classList.toggle("full",on);document.body.style.overflow=on?"hidden":"";
  $("zFull").textContent=on?"✕":"⛶";$("zFull").setAttribute("aria-label",on?"ออกจากเต็มจอ":"เต็มจอ");$("mapHud").hidden=!on;
  if(on){try{var el=document.documentElement;if(el.requestFullscreen)el.requestFullscreen({navigationUI:"hide"}).catch(function(){})}catch(e){}}
  else if(document.fullscreenElement){try{document.exitFullscreen()}catch(e){}}
  updHud();reqDraw();setTimeout(reqDraw,120);
}
$("zFull").onclick=function(){setFull(!full)};
document.addEventListener("fullscreenchange",function(){if(!document.fullscreenElement&&full)setFull(false);else reqDraw()});
document.addEventListener("keydown",function(e){if(e.key==="Escape"&&full)setFull(false)});
setInterval(updHud,1000);

/* ================= hill list ================= */
function renderLegend(){
  var parts=[],g;for(g=-20;g<=22;g+=2)parts.push(gc(g)+" "+((g+20)/42*100).toFixed(1)+"%");
  $("legend").innerHTML='<span>ลง</span><span class="bar" style="background:linear-gradient(90deg,'+parts.join(",")+')"></span><span>ขึ้นชัน</span>';
}
function renderHills(){
  var box=$("hills");box.innerHTML="";
  if(!route){box.innerHTML='<div class="hempty">ยังไม่มีเส้นทาง</div>';return}
  var list=route.segs.filter(function(s){return hillFilter==="all"?(s.gain>=S.minGain||s.loss>=S.minGain):(s.up&&s.gain>=S.minGain)});
  var head=document.createElement("div");head.className="hhead";
  head.innerHTML="<span>ช่วง</span><span>ชัน</span><span>ขึ้น</span><span>ลง</span>";box.appendChild(head);
  if(!list.length){var em=document.createElement("div");em.className="hempty";em.textContent="ไม่มีช่วงที่เข้าเงื่อนไข ลองลดค่า 'ทางขึ้นสูงอย่างน้อย' ในแท็บตั้งค่า";box.appendChild(em);return}
  var km=runnerKm();
  list.forEach(function(s){
    var b=document.createElement("button");b.className="hrow";b.type="button";
    var a=s.a*route.step/1000,e=s.b*route.step/1000;
    var title=s.up?("ทางขึ้น "+(s.cn?s.cn+"/"+(climbs.length):"-")):"ทางลง";
    if(km>=a&&km<=e)b.classList.add("now");
    if(selSeg===s)b.classList.add("sel");
    b.innerHTML='<span class="name"><i class="chip" style="background:'+gc(s.avg)+'"></i><span><span class="t">'+title+'</span><span class="s">กม. '+a.toFixed(1)+"–"+e.toFixed(1)+" · ยาว "+(s.len/1000).toFixed(2)+" กม. · "+(s.up?"ชันสุด ":"ลงชันสุด ")+Math.abs(s.maxG).toFixed(0)+'%</span></span></span>'+
      '<span class="n mono">'+sgn(s.avg,0)+'%</span><span class="n mono">'+Math.round(s.gain)+' ม.</span><span class="n mono">'+Math.round(s.loss)+' ม.</span>';
    b.onclick=function(){selSeg=(selSeg===s)?null:s;renderHills();drawCharts();reqDraw();
      if(selSeg){$("scrub").textContent=title+" · กม. "+a.toFixed(1)+"–"+e.toFixed(1)+" · เฉลี่ย "+sgn(s.avg,0)+"%"}}
    box.appendChild(b);
  });
}
function filterBtns(){$("fUp").setAttribute("aria-pressed",hillFilter==="up");$("fAll").setAttribute("aria-pressed",hillFilter==="all")}
$("fUp").onclick=function(){hillFilter="up";filterBtns();renderHills()};
$("fAll").onclick=function(){hillFilter="all";filterBtns();renderHills()};
/* ===== กราฟทางชัน: ซูม เลื่อน (แถบเลื่อน) เต็มจอ ===== */
(function(){
  var ov=$("pfull"),L=42,R=10,c2=$("prof2"),c3=$("prof3");
  function span(){return pv.b-pv.a}
  function sbUpd(){["sb2","sb3"].forEach(function(id){var sb=$(id),t=sb.firstChild;t.style.left=(pv.a*100)+"%";t.style.width=(span()*100)+"%";sb.classList.toggle("off",span()>=0.999)})}
  function redraw(){if(!$("p-hill").hidden)drawProfile(c2,true);if(!ov.hidden)drawProfile(c3,true);sbUpd()}
  function setView(a,b){var w=clamp(b-a,0.01,1);a=clamp(a,0,1-w);pv.a=a;pv.b=a+w;redraw()}
  function zoomAt(f,k){var w=clamp(span()*k,0.01,1),rel=(f-pv.a)/span();setView(f-rel*w,f-rel*w+w)}
  function scrubTxt(){if(!route)return;var t="";
    if(scrubKm!=null){var i=idxAt(scrubKm);t="กม. "+scrubKm.toFixed(2)+" · สูง "+Math.round(route.se[i])+" ม. · ชัน "+sgn(route.grade[i],1)+"%";$("scrub").textContent=t}
    var r=rgText();$("pfInfo").textContent=t+(t&&r?"\n":"")+r}
  function kmAt(cx,cv){var r=cv.getBoundingClientRect();return (pv.a+clamp((cx-r.left-L)/(r.width-L-R),0,1)*span())*route.total/1000}
  function rgUi(){
    ["rgOn","pfRg"].forEach(function(id){var b=$(id);if(b)b.setAttribute("aria-pressed",rg.on)});
    var has=route&&rg.a!=null&&rg.b!=null&&Math.abs(rg.b-rg.a)>0;
    if(document.activeElement!==$("rgA"))$("rgA").value=has?+Math.min(rg.a,rg.b).toFixed(2):"";
    if(document.activeElement!==$("rgB"))$("rgB").value=has?+Math.max(rg.a,rg.b).toFixed(2):"";
    renderRange();scrubTxt();if(route)redraw()}
  function rgSet(a,b){if(!route)return;var T=route.total/1000;rg.a=clamp(a,0,T);rg.b=clamp(b,0,T);rgUi()}
  window.tccRgUi=function(){rgUi()};
  function attach(cv,full){
    var ptr={},pinch=null,drag=null,rgSel=false;
    function rect(){return cv.getBoundingClientRect()}
    function fracAt(cx){var r=rect();return pv.a+clamp((cx-r.left-L)/(r.width-L-R),0,1)*span()}
    function scrubAt(cx){if(!route)return;scrubKm=fracAt(cx)*route.total/1000;scrubTxt();redraw()}
    function pts(){return Object.keys(ptr).map(function(k){return ptr[k]})}
    cv.addEventListener("wheel",function(e){if(!full&&!e.ctrlKey)return;e.preventDefault();zoomAt(fracAt(e.clientX),e.deltaY<0?.8:1.25)},{passive:false});
    cv.addEventListener("pointerdown",function(e){try{cv.setPointerCapture(e.pointerId)}catch(x){}
      ptr[e.pointerId]={x:e.clientX,y:e.clientY,x0:e.clientX};var p=pts();
      if(p.length===2){pinch={d:Math.abs(p[0].x-p[1].x)||1,mid:(p[0].x+p[1].x)/2,a:pv.a,b:pv.b};drag=null;rgSel=false}
      else if(rg.on&&route){var kk=kmAt(e.clientX,cv);if(rg.pend){rgSet(rg.a,kk);rg.pend=false;rgSel=false}else{rgSel=true;rgSet(kk,kk)}}
      else if(span()<0.999){drag={x:e.clientX,a:pv.a,moved:false}}
      else scrubAt(e.clientX)});
    cv.addEventListener("pointermove",function(e){
      if(!ptr[e.pointerId]){if(e.pointerType==="mouse")scrubAt(e.clientX);return}
      ptr[e.pointerId].x=e.clientX;var p=pts(),r=rect(),pw=r.width-L-R;
      if(pinch&&p.length>=2){var d=Math.abs(p[0].x-p[1].x)||1,mid=(p[0].x+p[1].x)/2,w0=pinch.b-pinch.a,w=clamp(w0*pinch.d/d,0.01,1),
        f0=pinch.a+clamp((pinch.mid-r.left-L)/pw,0,1)*w0,rel=clamp((mid-r.left-L)/pw,0,1);setView(f0-rel*w,f0-rel*w+w)}
      else if(rgSel){rgSet(rg.a,kmAt(e.clientX,cv))}
      else if(drag){if(Math.abs(e.clientX-drag.x)>5)drag.moved=true;if(drag.moved){var w2=span(),a=drag.a-(e.clientX-drag.x)/pw*w2;setView(a,a+w2)}}
      else scrubAt(e.clientX)});
    function up(e){var q=ptr[e.pointerId];delete ptr[e.pointerId];if(pts().length<2)pinch=null;
      if(rgSel){rgSel=false;if(Math.abs(rg.b-rg.a)<0.05){rg.b=rg.a;rg.pend=true;rgUi()}}
      if(drag&&!drag.moved&&q)scrubAt(q.x);drag=null}
    cv.addEventListener("pointerup",up);cv.addEventListener("pointercancel",up);
  }
  attach(c2,false);attach(c3,true);
  function wireSb(id){var sb=$(id),d=null;
    sb.addEventListener("pointerdown",function(e){if(span()>=0.999)return;try{sb.setPointerCapture(e.pointerId)}catch(x){}
      var r=sb.getBoundingClientRect(),f=(e.clientX-r.left)/r.width,w=span();
      if(f<pv.a||f>pv.b)setView(f-w/2,f+w/2);d={x:e.clientX,a:pv.a}});
    sb.addEventListener("pointermove",function(e){if(!d)return;var r=sb.getBoundingClientRect(),w=span(),a=d.a+(e.clientX-d.x)/r.width;setView(a,a+w)});
    var up=function(){d=null};sb.addEventListener("pointerup",up);sb.addEventListener("pointercancel",up)}
  wireSb("sb2");wireSb("sb3");
  function rgToggle(){rg.on=!rg.on;rg.pend=false;rgUi()}
  $("rgOn").onclick=rgToggle;$("pfRg").onclick=rgToggle;$("rgClr").onclick=rgClear;
  function rgIn(){var a=parseFloat($("rgA").value),b=parseFloat($("rgB").value);if(isFinite(a)&&isFinite(b)){rg.pend=false;rgSet(a,b)}}
  $("rgA").oninput=rgIn;$("rgB").oninput=rgIn;
  function mid(){return (pv.a+pv.b)/2}
  $("z2In").onclick=$("pfIn").onclick=function(){zoomAt(mid(),.5)};
  $("z2Out").onclick=$("pfOut").onclick=function(){zoomAt(mid(),2)};
  $("z2All").onclick=$("pfReset").onclick=function(){setView(0,1)};
  function open(){ov.hidden=false;document.body.style.overflow="hidden";scrubTxt();setTimeout(redraw,30)}
  function close(){ov.hidden=true;document.body.style.overflow="";drawCharts();sbUpd()}
  $("pFullBtn").onclick=open;$("pfClose").onclick=close;
  document.addEventListener("keydown",function(e){if(!ov.hidden&&e.key==="Escape")close()});
  window.addEventListener("resize",function(){if(!ov.hidden)redraw()});
  window.tccSbUpd=sbUpd;sbUpd();
})();

/* ================= alerts ================= */
var AC=null,swReg=null,bannerTimer=0;
function unlockAudio(){try{AC=AC||new (window.AudioContext||window.webkitAudioContext)();if(AC.state==="suspended")AC.resume()}catch(e){}}
document.addEventListener("pointerdown",unlockAudio,{once:true});
function beep(){if(!AC)return;try{[0,0.22].forEach(function(dt){var o=AC.createOscillator(),g=AC.createGain();o.type="sine";o.frequency.value=dt?1040:880;
  g.gain.setValueAtTime(0.0001,AC.currentTime+dt);g.gain.exponentialRampToValueAtTime(0.35,AC.currentTime+dt+0.02);g.gain.exponentialRampToValueAtTime(0.0001,AC.currentTime+dt+0.18);
  o.connect(g);g.connect(AC.destination);o.start(AC.currentTime+dt);o.stop(AC.currentTime+dt+0.2)})}catch(e){}}
function showBanner(text,keep){
  $("bannerText").textContent=text;$("banner").hidden=false;clearTimeout(bannerTimer);
  if(!keep)bannerTimer=setTimeout(function(){$("banner").hidden=true},14000);
}
$("bannerX").onclick=function(){$("banner").hidden=true};
function describe(ev,dist){
  if(ev.kind==="climb"){var s=ev.s;
    return "ทางขึ้นอีก "+dist+" ม. · "+s.cn+"/"+climbs.length+" · ชันเฉลี่ย "+s.avg.toFixed(0)+"% · +"+Math.round(s.gain)+" ม. · ยาว "+(s.len/1000).toFixed(1)+" กม."}
  return "ช่วงชันอีก "+dist+" ม. · "+ev.avg.toFixed(0)+"% · ยาว "+Math.round(ev.len)+" ม."}
function fire(text){
  showBanner(text,false);
  if(S.vib&&navigator.vibrate){try{navigator.vibrate([300,120,300,120,300])}catch(e){}}
  if(S.snd)beep();
  if(document.hidden&&swReg&&window.Notification&&Notification.permission==="granted"){
    try{swReg.showNotification("Trail Cutoff Clock",{body:text,tag:"hill",renotify:true,vibrate:[300,120,300]})}catch(e){}}
}
function checkAlerts(km){
  if(lastKm==null){lastKm=km;return}
  if(S.alertOn&&route){
    events.forEach(function(ev){
      var lead=(ev.kind==="pitch"?Math.min(S.lead,200):S.lead)/1000,trig=ev.start-lead;
      if(lastKm<trig&&km>=trig&&km<ev.end){fire(describe(ev,Math.max(0,Math.round((ev.start-km)*1000/10)*10)))}
    });
  }
  lastKm=km;
}
function hillLine(km){
  var el=$("hillLine");
  if(!route){el.textContent="";el.className="hillline";return}
  var i=idxAt(km),cur=null,nxt=null,x;
  for(x=0;x<climbs.length;x++){var s=climbs[x],a=s.a*route.step/1000,b=s.b*route.step/1000;
    if(km>=a-0.005&&km<=b){cur=s;break}if(a>km&&!nxt)nxt=s}
  if(cur){var left=Math.max(0,route.se[cur.b]-route.se[i]),dl=Math.max(0,(cur.b-i)*route.step/1000);
    el.className="hillline on";el.textContent="กำลังขึ้น "+cur.cn+"/"+climbs.length+" · เหลือ +"+Math.round(left)+" ม. อีก "+dl.toFixed(1)+" กม. · ชัน "+sgn(route.grade[i],0)+"%"}
  else if(nxt){el.className="hillline";el.textContent="ถัดไป ทางขึ้น "+nxt.cn+"/"+climbs.length+" · อีก "+(nxt.a*route.step/1000-km).toFixed(1)+" กม. · ชัน "+nxt.avg.toFixed(0)+"% · +"+Math.round(nxt.gain)+" ม. · ยาว "+(nxt.len/1000).toFixed(1)+" กม."}
  else{el.className="hillline";el.textContent=climbs.length?"ไม่มีทางขึ้นเหลือแล้ว":"ไม่พบทางขึ้นที่เข้าเงื่อนไข"}
}

/* ================= cutoff table + tick ================= */
function renderCps(){
  if($("p-plan")&&!$("p-plan").hidden)setTimeout(renderPlan,0);
  resolveCps();var tb=$("cpBody");tb.innerHTML="";
  cps.forEach(function(cp,i){
    var tr=document.createElement("tr");tr.id="cp"+i;
    tr.innerHTML='<td><input aria-label="ชื่อจุด"></td><td><input class="km mono" type="number" step="0.1" min="0" aria-label="กม."></td><td><input class="tm mono" type="time" aria-label="เวลา Cutoff"></td><td><select class="cpd" aria-label="วัน"></select></td><td class="mono" data-left></td><td><span class="pill wait" data-st></span></td><td><button class="x" aria-label="ลบจุดนี้">×</button></td>';
    var ins=tr.getElementsByTagName("input");
    ins[0].value=cp.name;ins[1].value=cp.km;ins[2].value=cp.time;
    ins[0].oninput=function(){cp.name=ins[0].value;save();drawAll()};
    ins[1].oninput=function(){var v=parseFloat(ins[1].value);if(!isNaN(v)){cp.km=v;save();drawAll();tick()}};
    ins[2].oninput=function(){if(ins[2].value){cp.time=ins[2].value;save();tick();drawAll()}};
    var sel=tr.querySelector(".cpd");sel.onchange=function(){if(sel.value==="")delete cp.d;else cp.d=+sel.value;save();renderCps();drawAll();tick()};
    var nb=document.createElement("button");nb.className="x";nb.textContent="⇩";nb.title="เอาเวลาปิดออก (เก็บเป็นจุดบริการ)";nb.setAttribute("aria-label","เอาเวลาปิดจุดออก");
    nb.onclick=function(){S.xst=S.xst||[];S.xst.push({name:cp.name,km:cp.km});cps.splice(i,1);save();renderCps();drawAll();tick();if(!$("p-plan").hidden)renderPlan()};tr.lastChild.appendChild(nb);
    tr.querySelector(".x").onclick=function(){cps.splice(i,1);save();renderCps();drawAll();tick()};
    tb.appendChild(tr);
  });
  renderXs();cpDayRefresh();try{renderDiff()}catch(e){}
}
function renderXs(){
  var tb=$("xsBody");if(!tb)return;tb.textContent="";var xs=S.xst||[];$("xsBox").hidden=!xs.length;
  xs.forEach(function(x,xi){var tr=document.createElement("tr");
    tr.innerHTML='<td><input aria-label="ชื่อจุด"></td><td><input class="km mono" type="number" step="0.1" min="0" aria-label="กม."></td><td><input class="tm mono" type="time" aria-label="ตั้งเวลาปิดจุด"></td><td><button class="x" aria-label="ลบจุดนี้">×</button></td>';
    var ins=tr.getElementsByTagName("input");ins[0].value=x.name;ins[1].value=x.km;
    ins[0].oninput=function(){x.name=ins[0].value;save();drawAll()};
    ins[1].oninput=function(){var v=parseFloat(ins[1].value);if(!isNaN(v)){x.km=v;save();drawAll()}};
    ins[2].onchange=function(){if(!ins[2].value)return;cps.push({name:x.name,km:x.km,time:ins[2].value});cps.sort(function(a,b){return a.km-b.km});S.xst.splice(xi,1);save();renderCps();drawAll();tick();if(!$("p-plan").hidden)renderPlan()};
    tr.querySelector(".x").onclick=function(){S.xst.splice(xi,1);save();renderXs();drawAll();if(!$("p-plan").hidden)renderPlan()};
    tb.appendChild(tr)})}
function cpDayRefresh(){
  cps.forEach(function(cp,i){var tr=$("cp"+i);if(!tr)return;var sel=tr.querySelector(".cpd");if(!sel||document.activeElement===sel)return;
    var want=sel.getAttribute("data-k"),k=cps.length+"|"+raceDate()+"|"+planStart+"|"+cpDay(cp)+"|"+(cp.d==null?"a":cp.d);if(want===k)return;sel.setAttribute("data-k",k);
    sel.textContent="";var o=document.createElement("option");o.value="";o.textContent="อัตโนมัติ · "+(cpDay(cp)>0?"+"+cpDay(cp):"วันแรก")+(dayTxt(cpDay(cp))?" ("+dayTxt(cpDay(cp))+")":"");sel.appendChild(o);
    for(var d=0;d<=3;d++){var q=document.createElement("option");q.value=d;q.textContent=(d?"+"+d+" วัน":"วันแรก")+(dayTxt(d)?" ("+dayTxt(d)+")":"");sel.appendChild(q)}
    sel.value=cp.d==null?"":String(cp.d)})}
function tick(){
  resolveCps();cpDayRefresh();
  var now=nowMs(),d=new Date(now);
  $("clock").textContent=pad(d.getHours())+":"+pad(d.getMinutes())+":"+pad(d.getSeconds());
  var km=runnerKm();
  var sorted=cps.map(function(c,i){return {c:c,i:i}}).sort(function(a,b){return a.c.km-b.c.km}),nextI=-1;
  for(var q=0;q<sorted.length;q++){if(km<sorted[q].c.km-0.05){nextI=sorted[q].i;break}}
  var started=startTs!=null,elapsed=started?now-startTs:0;
  $("sElapsed").textContent=hms(elapsed);$("sKm").textContent=km.toFixed(1)+" กม.";
  $("sGrade").textContent=route?sgn(route.grade[idxAt(km)],0)+"%":"-";
  var cnt=$("count"),lab=$("cLabel"),dl=$("cDeadline"),btn=$("startBtn");
  cnt.className="count";btn.textContent=started?"วิ่งอยู่":"สตาร์ท";btn.disabled=started;
  $("startNote").textContent=started?("สตาร์ทเมื่อ "+hhmm(startTs)+" น. (นับ Cutoff จากเวลานี้)"):"กดสตาร์ทตอนปล่อยตัว ถ้ากดผิดไปที่แท็บตั้งค่าแล้วรีเซ็ต";
  cps.forEach(function(cp,i){
    var tr=$("cp"+i);if(!tr)return;
    var left=tr.querySelector("[data-left]"),st=tr.querySelector("[data-st]"),tm=tr.querySelector(".tm");
    if(document.activeElement!==tm)tm.value=cp.time;
    var passed=km>=cp.km-0.05;tr.className=(i===nextI)?"isnext":"";
    if(!started){left.textContent="-";st.className="pill wait";st.textContent="รอ";return}
    var ms=startTs+offsetMs(cp)-now;
    if(passed){left.textContent="";st.className="pill done";st.textContent="ผ่านแล้ว"}
    else if(ms<0){left.textContent=hms(ms);st.className="pill miss";st.textContent="เกินเวลา"}
    else{left.textContent=hms(ms);st.className="pill "+(i===nextI?"next":"wait");st.textContent=i===nextI?"ถัดไป":"รอ"}
  });
  if(!started){lab.textContent="ยังไม่สตาร์ท";dl.textContent="ปล่อยตัว "+planStart+" น.";cnt.textContent="--:--:--";$("sReq").textContent="-";$("sBuf").textContent="-";return}
  if(nextI<0){lab.textContent="ครบทุกจุดแล้ว";dl.textContent="";cnt.textContent=hms(elapsed);cnt.classList.add("ok");$("sReq").textContent="-";$("sBuf").textContent="-";return}
  var cp=cps[nextI],dead=startTs+offsetMs(cp),left2=dead-now,dist=cp.km-km;
  lab.textContent="ถึง "+cp.name+" · "+cp.km+" กม. (เหลือ "+Math.max(dist,0).toFixed(1)+")";
  dl.textContent="ปิด "+hhmm(dead)+" น.";cnt.textContent=hms(left2);
  $("sReq").textContent=left2>0&&dist>0?pace(left2/dist):"-";
  var bufMs=km>0.5&&elapsed>0?left2-dist*(elapsed/km):left2;
  $("sBuf").textContent=km>0.5&&elapsed>0?hms(bufMs):"-";
  cnt.classList.add(left2<0?"bad":(bufMs<0||left2<20*60000)?"warn":"ok");
}
function drawCharts(){if(window.tccSbUpd)window.tccSbUpd();drawProfile($("prof"),false);if(!$("p-hill").hidden)drawProfile($("prof2"),true);if(!$("pfull").hidden)drawProfile($("prof3"),true)}
function drawAll(){drawCharts();reqDraw()}
function onPos(){var km=runnerKm();checkAlerts(km);hillLine(km);if(follow)centerRunner();drawAll();tick();
  if(!$("p-hill").hidden)renderHills()}

/* ================= route UI ================= */
function setRoute(r,persist){
  if(!r){route=null;selSeg=null;scrubKm=null;lastKm=null;pv.a=0;pv.b=1;buildEvents();$("simKm").max=1;
    $("gTotal").textContent="-";$("gGain").textContent="-";$("gMax").textContent="-";
    renderHills();renderDiff();updateTileEstimate();hillLine(runnerKm());rgClear();wptUI();drawAll();tick();return}
  route=r;selSeg=null;scrubKm=null;lastKm=null;pv.a=0;pv.b=1;buildEvents();
  var km=Math.floor(r.total/100)/10;$("simKm").max=Math.max(km,1);
  if(simKm>km){simKm=0;$("simKm").value=0;$("simKmV").textContent="0.0"}
  $("gTotal").textContent=(r.total/1000).toFixed(1)+" กม.";$("gGain").textContent=Math.round(r.gain)+" ม.";$("gMax").textContent=Math.round(r.max)+" ม.";
  if(persist){var ok=LS.set("tcc.route",JSON.stringify({name:r.name,pts:r.pts,wpts:r.wpts||[]}));
    $("gpxMsg").className="msg";$("gpxMsg").textContent=(r.name?r.name+" · ":"")+(r.total/1000).toFixed(1)+" กม. "+(ok?"บันทึกไว้ใช้ออฟไลน์แล้ว":"โหลดแล้ว แต่บันทึกไว้ในเครื่องไม่ได้")}
  fitRoute();renderHills();renderDiff();updateTileEstimate();hillLine(runnerKm());rgClear();wptUI();drawAll();tick();
}
/* ===== waypoint ในไฟล์ GPX -> CP ===== */
var TNT_RULES={"A1#2":330,"A3#1":660,"A4#1":780,"A6#1":1110,"A7#1":1410,"CP3#1":1650},TNT_FIN=1740,TNT_CODES=["A1","A2","A3","A4","A5","A6","A7","CP1","CP2","CP3"];
function wptCode(n){var m=/^\s*([A-Za-z]{1,3}\d{1,2})(?![A-Za-z0-9])/.exec(n||"");return m?m[1].toUpperCase():""}
function wptPasses(w){ // ทุกครั้งที่เส้นทางผ่านจุดนี้ (ห่างไม่เกิน 120 ม. และห่างกันเกิน 1 กม.)
  var n=route.n,la=route.lat,lo=route.lon,kx=Math.cos(w.lat*Math.PI/180)*111320,g=[],cur=null,i,km;
  for(i=0;i<=n;i++){var dy=(la[i]-w.lat)*110540,dx=(lo[i]-w.lon)*kx,d=Math.sqrt(dx*dx+dy*dy);if(d>120)continue;km=i*route.step/1000;
    if(!cur||km-cur.last>1){cur={i:i,d:d,km:km,last:km};g.push(cur)}else{cur.last=km;if(d<cur.d){cur.d=d;cur.i=i;cur.km=km}}}
  return g.map(function(x){return {km:x.km,off:x.d}})}
function wptCps(){
  var W=route&&route.wpts||[],tot=route?route.total/1000:0,items=[],skipped=0;
  W.forEach(function(w){var ps=wptPasses(w);
    if(!ps.length){var q=nearestIn(w.lat,w.lon,0,route.n);if(q.off>1000){skipped++;return}ps=[{km:q.km,off:q.off}]}
    ps=ps.filter(function(p){return p.km>=0.15&&p.km<=tot-0.3});
    var code=wptCode(w.name),rest=String(w.name||"จุด").replace(/^\s*[A-Za-z]{1,3}\d{1,2}[_\s]*/,"").trim()||"";
    var tm=/(\d{1,2}):(\d{2})/.exec((w.desc||"")+" "+(w.name||""));
    ps.forEach(function(p,k){var nm=String(w.name||"จุด");
      if(ps.length>1)nm=code?code+"_R"+(k+1)+(rest?" "+rest:""):nm+" ("+(k+1)+")";
      items.push({name:nm.slice(0,30),km:Math.round(p.km*10)/10,code:code,occ:k+1,hasT:!!(tm&&+tm[1]<24&&+tm[2]<60),tm:tm})})});
  items.sort(function(a,b){return a.km-b.km});
  var ded=[];items.forEach(function(it){var l=ded[ded.length-1];if(l&&it.km-l.km<0.3){if(!l.code&&it.code)ded[ded.length-1]=it;return}ded.push(it)});
  // นับรอบหลังตัดจุดซ้ำ (A1 ผ่าน 3 รอบ → occ 1..3)
  var cnt={};ded.forEach(function(it){if(it.code){cnt[it.code]=(cnt[it.code]||0)+1;it.occ=cnt[it.code]}});
  var tnt=TNT_CODES.filter(function(c){return cnt[c]}).length>=6,ps0=toMin(planStart),out=[],xs=[];
  var clk=function(el){var a=ps0+el;return {time:pad(Math.floor((a%1440)/60))+":"+pad(a%60),d:Math.floor(a/1440)}};
  ded.forEach(function(it){var o={name:it.name,km:it.km},el=tnt&&it.code?TNT_RULES[it.code+"#"+it.occ]:null;
    if(el!=null){var c=clk(el);o.time=c.time;o.d=c.d;out.push(o)}
    else if(it.hasT&&!tnt){o.time=pad(+it.tm[1])+":"+it.tm[2];out.push(o)}
    else xs.push({name:o.name,km:o.km})});
  if(tnt){var c=clk(TNT_FIN);out.push({name:"Finish",km:Math.round(tot*10)/10,time:c.time,d:c.d})}
  out.sort(function(a,b){return a.km-b.km});xs.sort(function(a,b){return a.km-b.km});
  if(!tnt){out.forEach(function(o){delete o.d})}
  return {cps:out,xs:xs,skipped:skipped,tnt:tnt}}
function applyWpts(auto){
  var r=wptCps(),msg=$("gpxMsg");
  if(auto&&!r.tnt)return false;
  if(!r.cps.length&&!r.xs.length){msg.className="msg err";msg.textContent="waypoint อยู่ห่างเส้นทางเกิน 1 กม. ทั้งหมด จึงไม่ได้นำมาใช้";return false}
  if(r.tnt&&!S.pdate){S.pdate="2026-12-19";if($("cutDate"))$("cutDate").value=S.pdate;if($("plDate"))$("plDate").value=S.pdate}
  if(r.cps.length)cps=r.cps;S.xst=r.xs;S.pman={};save();renderCps();drawAll();tick();if(!$("p-plan").hidden)renderPlan();
  msg.className="msg";msg.textContent=(auto?"ตรวจพบจุดของ TNT100 ในไฟล์ · ":"")+"นำ waypoint มาใช้แล้ว: "+r.cps.length+" จุดมีเวลาปิดจุด (เป็น CP) · "+r.xs.length+" จุดไม่มีเวลา (เป็นจุดบริการในแท็บแผน)"+(r.tnt?" · ใช้เวลาปิดจุดตามตาราง TNT100 (นับจากเวลาปล่อยตัว) ข้ามวันอัตโนมัติ":"")+(r.skipped?" · ข้าม "+r.skipped+" จุดที่อยู่ไกลเส้นทาง":"");
  return true}
function wptUI(){
  var row=$("wptRow");if(!row)return;var n=route&&route.wpts?route.wpts.length:0;row.hidden=!n;
  if(n)$("wptBtn").textContent="ใช้ waypoint ในไฟล์เป็น CP ("+n+" จุด)"}
$("wptBtn").onclick=function(){if(!route||!route.wpts||!route.wpts.length)return;applyWpts(false)};
function afterGpx(R,msg){
  var hm=gpxStartTh(R&&R.t0),add="";
  if(hm){planStart=hm;$("planStart").value=hm;save();add=" · เวลาปล่อยตัวจากไฟล์ "+hm+" น. (เวลาไทย)"}
  var base=msg.textContent&&msg.textContent!=="กำลังอ่าน..."?msg.textContent+" · ":"";
  var prev=(base?base.replace(/ · $/,""):((R.name?R.name+" · ":"")+(R.total/1000).toFixed(1)+" กม."))+add;
  msg.textContent=prev;
  if(R.wpts&&R.wpts.length&&applyWpts(true))msg.textContent=prev+" · "+msg.textContent;
  tick();renderDiff()}
$("file").addEventListener("change",function(e){
  var f=e.target.files&&e.target.files[0];if(!f)return;
  var msg=$("gpxMsg");msg.className="msg";msg.textContent="กำลังอ่าน...";
  if(f.size>6*1048576){
    gpxStream(f,function(p){msg.textContent="กำลังอ่านไฟล์ใหญ่ "+Math.round(f.size/1048576)+" MB… "+Math.round(p*100)+"%"}).then(function(res){
      try{var R0=build(gpxStreamRoute(res,f.name.replace(/\.gpx$/i,"")));setRoute(R0,true);msg.className="msg";msg.textContent="อ่านไฟล์ใหญ่สำเร็จ ("+res.count.toLocaleString("en-US")+" จุด ลดเหลือที่ใช้งาน)";afterGpx(R0,msg)}catch(err){msg.className="msg err";msg.textContent=err.message}
    }).catch(function(err){msg.className="msg err";msg.textContent=err.message});return}
  var fr=new FileReader();
  fr.onload=function(){try{var R1=build(parseGpx(String(fr.result),f.name.replace(/\.gpx$/i,"")));setRoute(R1,true);msg.className="msg";afterGpx(R1,msg)}catch(err){msg.className="msg err";msg.textContent=err.message}};
  fr.onerror=function(){msg.className="msg err";msg.textContent="อ่านไฟล์ไม่สำเร็จ"};
  fr.readAsText(f);
});
$("dPace").value=dPace();$("dFat").value=String(dFat());
$("dPace").oninput=function(){var v=parseFloat($("dPace").value);if(isFinite(v)&&v>=2&&v<=30){S.dpace=v;save();renderDiff()}};
$("dFat").onchange=function(){S.dfat=parseFloat($("dFat").value);save();renderDiff()};
$("sampleBtn").onclick=function(){setRoute(sampleRoute(),false);$("gpxMsg").className="msg";$("gpxMsg").textContent="ใช้เส้นทางตัวอย่าง ไม่ได้บันทึกไว้ในเครื่อง"};
var clearArm=false;
$("clearBtn").onclick=function(){var b=$("clearBtn");
  if(!clearArm){clearArm=true;b.textContent="กดอีกครั้งเพื่อยืนยัน";setTimeout(function(){clearArm=false;b.textContent="ล้างเส้นทางที่บันทึกไว้"},3000);return}
  clearArm=false;b.textContent="ล้างเส้นทางที่บันทึกไว้";LS.del("tcc.route");setRoute(null,false);$("gpxMsg").className="msg";$("gpxMsg").textContent="ล้างแล้ว ยังไม่มีเส้นทาง นำเข้าไฟล์ GPX หรือโหลดจากกลุ่ม"};

/* ================= start / inputs ================= */
$("startBtn").onclick=function(){unlockAudio();if(startTs==null){startTs=nowMs();save();tick()}};
var rstArm=false;
$("resetBtn").onclick=function(){var b=$("resetBtn");
  if(!rstArm){rstArm=true;b.textContent="กดอีกครั้งเพื่อยืนยัน";setTimeout(function(){rstArm=false;b.textContent="รีเซ็ตการสตาร์ท"},3000);return}
  rstArm=false;b.textContent="รีเซ็ตการสตาร์ท";startTs=null;save();tick()};
$("planStart").oninput=function(e){if(e.target.value){planStart=e.target.value;save();tick();renderDiff()}};
$("addCp").onclick=function(){var last=cps[cps.length-1];cps.push({name:"CP"+(cps.length+1),km:last?last.km:0,time:last?last.time:"12:00"});save();renderCps();tick()};
$("simKm").oninput=function(e){simKm=parseFloat(e.target.value)||0;$("simKmV").textContent=simKm.toFixed(1);save();onPos()};
$("shift").oninput=function(e){shiftH=parseFloat(e.target.value)||0;$("shiftV").textContent=shiftH.toFixed(1);save();tick()};

/* alert settings */
function readSettings(){
  S.alertOn=$("aOn").checked;S.vib=$("aVib").checked;S.snd=$("aSnd").checked;
  S.lead=clamp(parseInt($("aLead").value)||300,50,2000);S.minGain=clamp(parseInt($("aGain").value)||30,5,500);S.steep=clamp(parseInt($("aSteep").value)||12,5,40);S.offOn=$("aOff").checked;S.offDist=clamp(parseInt($("aOffD").value)||50,20,500);
  save();buildEvents();renderHills();hillLine(runnerKm());drawAll();
}
["aOn","aVib","aSnd","aLead","aGain","aSteep","aOff","aOffD"].forEach(function(id){$(id).addEventListener("change",readSettings)});
$("aTest").onclick=function(){unlockAudio();var ev=events[0];
  fire(ev?describe(ev,S.lead):"ทางขึ้นอีก "+S.lead+" ม. · ชันเฉลี่ย 9% · +120 ม. · ยาว 1.4 กม. (ข้อความทดสอบ)")};
$("aNotif").onclick=function(){
  var m=$("aNote");
  if(!window.Notification){m.textContent="เบราว์เซอร์นี้ไม่รองรับแจ้งเตือนของระบบ (บน iPhone ต้องติดตั้งลงหน้าโฮมก่อน)";return}
  Notification.requestPermission().then(function(p){m.textContent=p==="granted"?"เปิดแจ้งเตือนของระบบแล้ว จะแสดงเมื่อแอปอยู่เบื้องหลัง":"ไม่ได้รับอนุญาต เปิดได้ที่การตั้งค่าเบราว์เซอร์หรือแอป"})};

/* ================= GPS ================= */
var ARR=["↑","↗","→","↘","↓","↙","←","↖"],DIR=["เหนือ","ตะวันออกเฉียงเหนือ","ตะวันออก","ตะวันออกเฉียงใต้","ใต้","ตะวันตกเฉียงใต้","ตะวันตก","ตะวันตกเฉียงเหนือ"];
function nearestIn(lat,lon,i0,i1){
  var best=1e18,bi=i0,kx=Math.cos(lat*Math.PI/180);
  for(var i=i0;i<=i1;i++){var dx=(route.lon[i]-lon)*kx,dy=route.lat[i]-lat,d=dx*dx+dy*dy;if(d<best){best=d;bi=i}}
  return {i:bi,km:bi*route.step/1000,off:Math.sqrt(best)*111320};
}
function dirTxt(lat,lon,i){
  var dy=route.lat[i]-lat,dx=(route.lon[i]-lon)*Math.cos(lat*Math.PI/180),a=(Math.atan2(dx,dy)*180/Math.PI+360)%360,k=Math.round(a/45)%8;
  return ARR[k]+" "+DIR[k];
}
function merc(lat){var r=lat*Math.PI/180;return (1-Math.log(Math.tan(r)+1/Math.cos(r))/Math.PI)/2}
function saveTrail(){LS.set("tcc.trail",JSON.stringify(trail.map(function(q){return [Math.round(q[0]*1e6)/1e6,Math.round(q[1]*1e6)/1e6]})))}
function loadTrail(){var r=LS.get("tcc.trail");if(!r)return;try{trail=JSON.parse(r).map(function(q){return [q[0],q[1],(q[1]+180)/360,merc(q[0])]})}catch(e){trail=[]}}
function showOff(){
  var el=$("offLine");
  if(!offRoute||!gpsFix){el.hidden=true;return}
  el.hidden=false;
  el.textContent="ออกนอกเส้นทาง "+Math.round(gpsFix.off)+" ม. · ทางกลับอยู่ทาง "+dirTxt(gpsFix.lat,gpsFix.lon,gpsFix.ni)+" (เส้นทาง กม. "+(gpsFix.ni*route.step/1000).toFixed(1)+")";
}
function onFix(p){
  if(!route){
    var la0=p.coords.latitude,lo0=p.coords.longitude,ac0=p.coords.accuracy||0,m0=$("gpsMsg");
    if(!gpsFix)setFollow(true);
    gpsFix={lat:la0,lon:lo0,acc:ac0,t:Date.now(),u:(lo0+180)/360,v:merc(la0),off:0,ni:null};offRoute=false;
    var l0=trail[trail.length-1];
    if(!l0||hav(l0[0],l0[1],la0,lo0)>Math.max(8,ac0)){trail.push([la0,lo0,gpsFix.u,gpsFix.v,null]);if(trail.length>4000)trail.splice(0,1000);if(trail.length-trailSaved>=15){trailSaved=trail.length;saveTrail()}}
    LS.set("tcc.lastpos",JSON.stringify([gpsFix.u,gpsFix.v]));
    m0.className="msg";m0.textContent="จับสัญญาณแล้ว ±"+Math.round(ac0)+" ม. (ยังไม่มีเส้นทาง แสดงตำแหน่งบนแผนที่)";
    $("offLine").hidden=true;setTimeout(histRec,0);if(follow)centerRunner();reqDraw();if(grp.on)renderGroup();return}
  var lat=p.coords.latitude,lon=p.coords.longitude,acc=p.coords.accuracy||0,t=Date.now(),m=$("gpsMsg");
  var thr=Math.max(S.offDist,acc),res=null,tgt;
  if(gpsKm==null){
    tgt=nearestIn(lat,lon,0,route.n);if(tgt.off<=thr)res=tgt;
  }else{
    // หาตำแหน่งในช่วงใกล้ความคืบหน้าเดิมก่อน กันกระโดดไปเส้นที่ซ้อนกัน
    var dt=gpsFix?Math.max(1,(t-gpsFix.t)/1000):1;
    var back=idxAt(Math.max(0,gpsKm-0.25)),fwd=idxAt(gpsKm+Math.max(0.8,dt/3600*20));
    var w=nearestIn(lat,lon,back,fwd);
    if(w.off<=thr){res=w;reloc=null;tgt=w}
    else{
      tgt=nearestIn(lat,lon,idxAt(Math.max(0,gpsKm-0.5)),idxAt(gpsKm+3)); // จุดกลับ: บริเวณที่ออกจากเส้น
      var g=nearestIn(lat,lon,0,route.n);
      if(g.off<=thr){ // กลับเข้ามาที่จุดอื่นของเส้นทาง ต้องเจอซ้ำ 3 ครั้งถึงย้ายตำแหน่ง
        if(reloc&&Math.abs(reloc.km-g.km)<0.3)reloc.n++;else reloc={km:g.km,n:1};
        if(reloc.n>=3){res=g;tgt=g;reloc=null}
      }else reloc=null;
    }
  }
  gpsFix={lat:lat,lon:lon,acc:acc,t:t,u:(lon+180)/360,v:merc(lat),off:tgt.off,ni:tgt.i};
  setTimeout(histRec,0);
  if(res){
    gpsKm=res.km;offFixes=0;
    if(offRoute){offRoute=false;showBanner("กลับเข้าเส้นทางแล้ว",false);if(S.vib&&navigator.vibrate){try{navigator.vibrate(200)}catch(e){}}}
    m.className="msg";m.textContent="จับสัญญาณแล้ว · บนเส้นทาง (ห่าง "+Math.round(res.off)+" ม.) ±"+Math.round(acc)+" ม.";
  }else{
    offFixes++;
    if(gpsKm!=null&&offFixes>=2){
      var txt="ออกนอกเส้นทาง "+Math.round(tgt.off)+" ม. · ทางกลับอยู่ทาง "+dirTxt(lat,lon,tgt.i);
      if(!offRoute){offRoute=true;lastOffAlert=t;if(S.offOn)fire(txt)}
      else if(S.offOn&&t-lastOffAlert>60000){lastOffAlert=t;fire(txt)}
    }
    m.className="msg err";m.textContent=(gpsKm!=null?"ออกนอกเส้นทาง ":"ยังไม่อยู่บนเส้นทาง ห่าง ")+Math.round(tgt.off)+" ม. ±"+Math.round(acc)+" ม.";
  }
  // รอยทางที่เดินจริง (บันทึกเมื่อขยับเกิน 8 ม.)
  var last=trail[trail.length-1];
  if(!last||hav(last[0],last[1],lat,lon)>8){
    trail.push([lat,lon,gpsFix.u,gpsFix.v,gpsFix.ni]);if(trail.length>4000)trail.splice(0,1000);
    if(trail.length-trailSaved>=15){trailSaved=trail.length;saveTrail()}
  }
  showOff();onPos();
}
function stopGps(msg,isErr){
  if(gpsWatch!=null){try{navigator.geolocation.clearWatch(gpsWatch)}catch(e){}}
  gpsWatch=null;gpsKm=null;gpsFix=null;offRoute=false;offFixes=0;reloc=null;saveTrail();
  $("gpsBtn").setAttribute("aria-pressed","false");$("offLine").hidden=true;
  var m=$("gpsMsg");m.className="msg"+(isErr?" err":"");m.textContent=msg;onPos();
}
$("gpsBtn").onclick=function(){
  var b=$("gpsBtn"),m=$("gpsMsg");
  if(gpsWatch!=null){navigator.geolocation.clearWatch(gpsWatch);stopGps("ปิดแล้ว",false);return}
  if(!navigator.geolocation){m.className="msg err";m.textContent="อุปกรณ์นี้ไม่รองรับ GPS ในเบราว์เซอร์";return}
  m.className="msg";m.textContent="กำลังหาสัญญาณ...";b.setAttribute("aria-pressed","true");
  try{
    gpsWatch=navigator.geolocation.watchPosition(onFix,function(err){
      if(err&&err.code===1)stopGps("ใช้ GPS ไม่ได้ (ไม่ได้รับอนุญาตตำแหน่ง) ใช้ตัวเลื่อนทดลองแทน",true);
      else{m.className="msg err";m.textContent="ยังไม่พบสัญญาณ GPS รอสักครู่..."}
    },{enableHighAccuracy:true,maximumAge:3000,timeout:30000});
  }catch(e){stopGps("ใช้ GPS ไม่ได้ในหน้านี้",true)}
};
var trArm=false;
$("trClear").onclick=function(){var b=$("trClear");
  if(!trArm){trArm=true;b.textContent="กดอีกครั้งเพื่อยืนยัน";setTimeout(function(){trArm=false;b.textContent="ล้างรอยทางที่เดิน"},3000);return}
  trArm=false;b.textContent="ล้างรอยทางที่เดิน";trail=[];trailSaved=0;LS.del("tcc.trail");reqDraw();if(grp.on&&!S.gView)gDelFb("mine")};

/* ================= wake lock ================= */
var wl=null;
$("wakeBtn").onclick=async function(){
  var b=$("wakeBtn");
  if(wl){try{await wl.release()}catch(e){}wl=null;b.setAttribute("aria-pressed","false");b.textContent="เปิดจอค้าง";return}
  try{wl=await navigator.wakeLock.request("screen");b.setAttribute("aria-pressed","true");b.textContent="จอค้างอยู่";
    wl.addEventListener("release",function(){wl=null;b.setAttribute("aria-pressed","false");b.textContent="เปิดจอค้าง"})}
  catch(e){b.textContent="เปิดจอค้างไม่ได้";setTimeout(function(){b.textContent="เปิดจอค้าง"},2500)}
};
document.addEventListener("visibilitychange",function(){
  if(document.visibilityState==="visible"&&$("wakeBtn").getAttribute("aria-pressed")==="true"&&!wl){$("wakeBtn").click();$("wakeBtn").click()}});

/* ================= offline map download ================= */
var dlBusy=false,dlCancel=false;
function isOsm(u){return !u||/openstreetmap\.org/i.test(u)}
function tileList(zmin,zmax){
  var set=new Set(),z,i,dx,dy;
  if(!route)return [];
  for(z=zmin;z<=zmax;z++){var n=Math.pow(2,z);
    for(i=0;i<=route.n;i+=5){var tx=Math.floor(route.mu[i]*n),ty=Math.floor(route.mv[i]*n);
      for(dx=-1;dx<=1;dx++)for(dy=-1;dy<=1;dy++){var x=tx+dx,y=ty+dy;if(y>=0&&y<n)set.add(z+"/"+(((x%n)+n)%n)+"/"+y)}}}
  return Array.from(set);
}
function updateTileEstimate(){
  var zmax=parseInt($("tZ").value)||15,cnt=route?tileList(11,zmax).length:0;
  $("tCount").textContent=route?cnt.toLocaleString():"-";
  var osm=isOsm(S.tileUrl),btn=$("tGo");btn.disabled=osm||cnt>6000;
  if(!dlBusy){$("tMsg").className="msg";$("tMsg").textContent=osm?"ใช้ OpenStreetMap: เก็บเฉพาะส่วนที่คุณเลื่อนดู โหลดล่วงหน้าไม่ได้":(cnt>6000?"ไทล์เยอะเกิน ลดระดับซูมสูงสุด":"")}
  countHave();
}
function countHave(){
  if(!window.caches){$("tHave").textContent="-";return}
  caches.open(TILE_CACHE).then(function(c){return c.keys()}).then(function(k){$("tHave").textContent=k.length.toLocaleString()}).catch(function(){$("tHave").textContent="-"});
}
$("tUrl").addEventListener("change",function(){S.tileUrl=$("tUrl").value.trim();tileCache.clear();save();updateTileEstimate();reqDraw()});
$("tAttr").addEventListener("change",function(){S.tileAttr=$("tAttr").value.trim();save();reqDraw()});
$("tZ").addEventListener("change",updateTileEstimate);
async function runDownload(list,urlFn,b,label){
  var m=$("tMsg"),done=0,fail=0,i=0;
  if(dlBusy){dlCancel=true;return}
  if(!window.caches||!route)return;
  dlBusy=true;dlCancel=false;b.textContent="ยกเลิก";m.className="msg";
  try{
    var cache=await caches.open(TILE_CACHE);
    async function worker(){
      while(i<list.length&&!dlCancel){
        var key=list[i++],p=key.split("/"),url=urlFn(p[0],p[1],p[2]);
        try{var req=new Request(url,{mode:"cors"});
          if(!(await cache.match(req))){var res=await fetch(req);if(res.ok)await cache.put(req,res);else fail++}}
        catch(e){fail++}
        done++;if(done%10===0||done===list.length)m.textContent="โหลดแล้ว "+done+"/"+list.length+(fail?" · พลาด "+fail:"");
      }
    }
    await Promise.all([worker(),worker(),worker(),worker(),worker(),worker()]);
    m.textContent=(dlCancel?"หยุดแล้ว ":"เสร็จแล้ว ")+done+"/"+list.length+(fail?" · พลาด "+fail+" (ตรวจลิงก์)":"");
  }catch(e){m.className="msg err";m.textContent="โหลดไม่สำเร็จ: "+e.message}
  dlBusy=false;dlCancel=false;b.textContent=label;countHave();reqDraw();
}
$("tGo").onclick=function(){if(isOsm(S.tileUrl)&&!dlBusy)return;runDownload(tileList(11,parseInt($("tZ").value)||15),tileUrl,$("tGo"),"โหลดแผนที่ตามเส้นทาง")};
$("tDem").onclick=function(){runDownload(tileList(10,13),demUrl,$("tDem"),"โหลดข้อมูลความสูง 3D ล่วงหน้า")};
$("sUrl").addEventListener("change",function(){S.satUrl=$("sUrl").value.trim();save();reqDraw()});
$("sAttr").addEventListener("change",function(){S.satAttr=$("sAttr").value.trim();save();reqDraw()});
$("dUrl").addEventListener("change",function(){S.demUrl=$("dUrl").value.trim();save();reqDraw()});
var tcArm=false;
$("tClear").onclick=function(){var b=$("tClear");
  if(!tcArm){tcArm=true;b.textContent="กดอีกครั้งเพื่อยืนยัน";setTimeout(function(){tcArm=false;b.textContent="ล้างแผนที่ในเครื่อง"},3000);return}
  tcArm=false;b.textContent="ล้างแผนที่ในเครื่อง";
  if(window.caches)caches.delete(TILE_CACHE).then(function(){tileCache.clear();countHave();reqDraw()});
};


/* ================= กลุ่มวิ่ง (Firebase Realtime Database ผ่าน REST ไม่ต้องล็อกอิน) ================= */
var grp={on:false,room:"",name:"",friends:[],sentLocal:0,offset:0,lastOk:0,lastTry:0,lastFix:0,pushErr:"",pollErr:"",timer:0,busy:false,routeKey:"",routeTried:0,avKey:"",myColor:"",trails:{}};
var FCOL=["#d91e36","#2e9e44","#8e24aa","#00a6a6","#f2b600","#e91e8c","#795548","#7cb518","#455a64","#ff6d00","#1e88e5","#6a1b9a"];
var GRULES="{\n  \"rules\": {\n    \"rooms\": {\n      \"$room\": {\n        \".read\": true,\n        \"$uid\": {\n          \".write\": true,\n          \".validate\": \"newData.hasChildren(['n','la','lo','s']) && newData.child('n').isString() && newData.child('n').val().length <= 24 && newData.child('la').isNumber() && newData.child('lo').isNumber()\"\n        }\n      }\n    },\n    \"routes\": {\n      \"$room\": {\n        \".read\": true,\n        \".write\": true,\n        \".validate\": \"newData.hasChildren(['p','h']) && newData.child('p').isString() && newData.child('p').val().length < 90000\"\n      }\n    },\n    \"avatars\": {\n      \"$room\": {\n        \".read\": true,\n        \"$uid\": {\n          \".write\": true,\n          \".validate\": \"newData.isString() && newData.val().length < 3200\"\n        }\n      }\n    },\n    \"tracks\": {\n      \"$room\": {\n        \".read\": true,\n        \".write\": true,\n        \"$uid\": {\n          \"m\": { \".validate\": \"newData.hasChildren(['n'])\" },\n          \"c\": { \"$k\": { \".validate\": \"newData.isString() && newData.val().length < 9000\" } }\n        }\n      }\n    }\n  }\n}";
function myUid(){var u=LS.get("tcc.uid");if(!u){u=Math.random().toString(36).slice(2,10)+Date.now().toString(36).slice(-4);LS.set("tcc.uid",u)}return u}
function fbBase(){var u=(S.fbUrl||(window.TCC_CONFIG&&window.TCC_CONFIG.fbUrl)||"").trim();return u.replace(/\/+$/,"")}
function colorOf(id){var h=0;for(var i=0;i<id.length;i++)h=(h*31+id.charCodeAt(i))>>>0;return FCOL[h%FCOL.length]}
function assignColors(ids){var map={},used={},list=ids.slice().sort();
  list.forEach(function(id){var h=0;for(var i=0;i<id.length;i++)h=(h*31+id.charCodeAt(i))>>>0;var k=h%FCOL.length,t=0;while(used[k]&&t<FCOL.length){k=(k+1)%FCOL.length;t++}used[k]=1;map[id]=FCOL[k]});
  return map}
function initial(n){return String(n||"?").trim().charAt(0).toUpperCase()||"?"}
function ageTxt(ms){ms=Math.max(0,ms);var s=Math.round(ms/1000);if(s<60)return s+" วิ";var m=Math.round(s/60);if(m<60)return m+" นาที";return Math.floor(m/60)+" ชม. "+(m%60)+" น."}
function fetchT(url,opt,ms){var ac=window.AbortController?new AbortController():null,t=setTimeout(function(){if(ac)ac.abort()},ms||8000);
  opt=opt||{};if(ac)opt.signal=ac.signal;return fetch(url,opt).finally(function(){clearTimeout(t)})}
function roomOk(r){return /^[A-Z0-9]{4,12}$/.test(r)}

/* ===== ตัวละคร 16 บิต (สไตล์ SNES ประมาณ 32x48 พิกเซล) ===== */
var SPR=[{"n":"นักวิ่ง","cu":"131e49182f650384a527305b7f45211c2b65234a7e67888eb6a387009fc800a2cc00bbeb04b1dd3aadc7c3c3c3e03102fb3f01fe4d04e16f42d99671f0b787f3c79bffc8921b1b2f|32x48|z9x11z19x2r3q5r1p2x3z15x1r7q5p4x2z12x1r8q7p4x1z10x1r1q1r7q8p3x1z10x1q3r4q10p4x1z9x1q17p4x1z9x1r1q16p4x1z8x2q16p4x3z6x1p2e3p10q1r9x1z5x1p2e3p10r11x1z4x1r1q1e3p1r19x1z6x2e3t1u1i1e1w6t1e1s1t1s4x2z8x1e3t1i1h1a1t1w5h1d1e1u1t4x1z9x1e3u1i1a2t1w5e1a1e1u1t3x1z10x1w4u1e2w6i1e1i1u1t3x1z11x1w2u2w11t4x1z11x1w2t2u1w9u1t4x1z11x1w3u1w10u1t3x1z13x1w6t1s3u1w1u1t4x1z14x1w5t4u1w1t4x1z16x1w9u1t3x1z18x1v1w5u1t3i1x1z14x5k1m1n1o1i1u1t1i2h1c3x5z8x1m2j1c1j1k1l4k1j5c2j1m1k1j1c1x1z6x1k1l2j3k1l4k1j5c2j1l1k1j1c1x1z6x1j1l2j3k1l4k1j5c2j1l1k1j1c1x1z6x1j1l2j3k1l4k1j5c2j1l1k1j1c1x1z6x1j1m2j3k1m1l2m1k1j5c2j1l1k1j1c1x1z6x1j1k2j5k2j7c3k1j2c1x1z6x1j17c3j3c1x1z6x1j17c3j3c1x1z6x1j17c3j3c1x1z6x1j1n1o1v1h1j12c2n1o1v1i1n1x1z7x1v1w3n1j11c2h1w3v1x1z7x1w4h1g1b4g1c1g1b4c1i1w4x1z7x1w4x1f5a1g1f4a1d1x1w3x1z9x5f5a1x1f4a1d1x4z14x1f5a1x1f4a1d1x1z17x1f5a1x1f4a1d1x1z17x1f5a1x1f4a1d1x1z17x1f5a1x1f4a1d1x1z17x1f4g1d1x1f4g2x1z18x5o1x5o2x1z22x1o1x1z4x1o1x1z19x4o1x1z1x4o1x1z18x1o5x2o5x1z19x5z2x5z10"},{"n":"นินจา","cu":"141422151830191d3a1f2448252745282c574f2239302d4e4741537b4449d308089777689a7e71c19979de1317f71111ff1715ff2a24ee594ce8b78bf8c290ffc892ffc8921b1b2f|32x48|z9x8z22x2f3e1d2h1e1x2z19x1i1f3d5c2e1x1z18x1f5d5c3x1z16x1f6d6c3x1z6x1z7x1f7d7c3x1z4x1r1x1z6x1d1f7d6c3e1x1z1x2q1p1x1z5x1f1d1f6d8c3x2q1p2q1x1z4x1r1o19p5q1x1z4x1r1p24q1x1z4x1r20o1k1o1q1x2z6x1n1v3t1n1t1v6t1n1t1v3l1k3o1x1z6x1n1v3m1i1l1v6m1i1l1v3m1j1k3o1x1z5x1n1v3j1a1l1v6i1a1l1v3m1x1o1k1o1x1z6x1n1v3n1i1n1v6m1i1n1v3m1x4z7x1m1v17u1l1x1z10x1i1l1m13l3i1e1x1z11x1d14c4x1z12x1f1d13c3h1x1z13x1d12c4x1z14x1h1d11c3x1z16x1i1d9c2e1x1z18x1h1d6c4e1x1z13x5d3f1d2c4d1c1b1c1x5z7x1f1d3c1d2f3d6c1b2d3c1h1x1z6x1d1f1d2c1d2f3d6c1b2d4e1x1z6x1d1f1d2c1d2f3d6c1b2d4e1x1z6x1d1f1d2c1d2f3d6c1b2d4e1x1z6x1d4e1g14d4e1x1z6x1d4g1p14g1d3e1x1z6x1d4g1p14g1d3e1x1z6x1d4c1e12b2c1d3e1x1z6x1d2h1e1c1d11c1b2c1h2d1e1x1z6x1i1n1v1t1i1d11c1b2l1t1u1n1i1x1z6x1t1v3m1d11c1b2n1v3t1x1z6x1v4t1e1c4b1c5b1a1i1u1v4x1z7x1v3x2c1d1c2b2e1d1c3a1x1v4x1z9x3z1x1c1d1c2b1a1h1d1c3a1x5z14x1c1d1c2b1a1h1c4a1x1z18x1c4b1a1e1c4a1x1z18x1c4b1a1e1c4a1x1z18x1c4b1a1e1c4a1x1z18x1b4a2e1b4a1x1z17x1e1a5b1c1a6x1z16x1a6e1a7x1z16x1a6e1a7x1z17x1a1b4x2b4a1x1z19x5z2x5z12"},{"n":"หุ่นยนต์","cu":"111e3a25334c384a5e4c556a5c687f536d875e6b8765718b707a8d4a849c717d957782974babbd39d9e32efcff7e8aa3808ca1ff2f2f89889b919eb495a3b898a5baaab9d21b1b2f|32x48|z13x4z27x1r4x1z26x1r5x1z25x1r4x1z19x9s1i1x10z10x1v1u1v1w4v1u7t1q1i3l1x1z9x1u2w6v1u8l1i3x1z8x1u3w7u8q1i3x1z8x1u3w7u8q1i3x1z8x1u3w7u8q1i3x1z8x1u3w2v4u1q8l1i3x1z8x1u3q1b1a13b1g1i2x1z8x1u3d1a2j1n1m1b1a3c1n2j1a2d1i2x1z8x1u3d1a1j1o3j1a3n1o3c1a1d1i2x1z8x1u3d1a1j1o3m1a3n1o3j1a1d1i2x1z8x1u3d1a1c1o3j1a3m1o3b1a1d1i2x1z8x1u3d1a2j1n1j1a4b1m1n1c1a2d1i2x1z8x1u3d1a15d1i2x1z8x1u3q1c1b13c1h1i2x1z8x1u18q1i3x1z8x1u8t1l5t1u3q1i3x1z8x1u8e1b5i1u3q1i3x1z8x1t1u7q1i5q1u3q1i3x1z9x1t1u15t1i4x1z9x1t1q5t3q6k1i1l1q3x1z8x1v1w1v1t1p2u1v3t1p5e2t1w1u1t1l1x1z7x1w2v1u1p2v4u1m1p4e2t1w1u1t1l1x1z7x1w2v1u1p2v3n1o3m1p2e2t1w1u1t1l1x1z7x1w2v1u1p2t1v2o4n1p2e2t1w1u1t1l1x1z7x1v1w1u2p3t2n1o3n1p2e2t1w1u1t1l1x1z7x1u4p5m1n1o1n1p3e2q1u2t1l1x1z7x1u4p12e2q1u2t1l1x1z7x1u4p3k1h7k1e2q1u2t1l1x1z7x1u4p3i1e7i1e2q1u2t1l1x1z7x1u4q1p11e2q1u3q1x1z7x1u4q1l1k4i1p1k3h1e2q1u3v1x1z7x1v1u4h1k2g2d1h2k1g2d1e1v1u3x1z9x2v1x2g1k2g2d1h1k1l1h1g1d1x3v1x1z12x1z1x1g1k2g2d1h1k2h1g1d1x1z2x1z15x1g1h2g2d1h1g1h1g2d1x1z18x1g5d1h1g4d1x1z18x1g5d1h1g4d1x1z18x1g1e4d1h1g1e3d1x1z18x1e1d3c2d5c2x1z17x1d5c1d5c2x1z17x1d5c1d5c2x1z17x1d4c2x1d4c2x1z18x6z1x6z10"},{"n":"แมว","cu":"d87c00ea8600fb9a01ffa701523506996304db8903f19c02ffa502ffab03ffc707796136d38a22d89435e48c0ee9a848fea31bffb017f4b874d2c0b0f5d891eae6d3fffce61b1b2f|32x48|z5x1z17x1z12x1r1x2z13x2r1x1z11x1j1d1j1x1z2x5z3x2r1d2x1z11x1j1q2j1x2r1d1i1h1o1x3r1j1q2r1x1z11x1r1q1s1k3j1d3i1b1g1o1h1p1s1q1j1x1z11x1j1q1k5d5h1a2n1s1p1j1x1z11x1d1k6j1d5h1a2o1q1j1x1z11x1d1k7d6h1a2g1c1x1z11x1d1k7d6i1g1a2b1x1z10x1r1d1k7d7h1a3x1z10x1j1d1k6j1d7i1a3g1x1z9x1d2j1k5j1d8b1a3x1z8x1r1d3j1n1l1g1j1d6m1l1a1b1a3x1z8x1j1d4l2f1d7l2f1h1a3o1x1z7x1d5e2f1d7e2f1h1a3o1x1z7x1r1d4a1f1a1d7a1f1a1b1a3o1x1z8x1d2h3i1d3i3d4i1a4x1z9x1d3i1h3c1d1q1s1q1d1h4a4x1z9x1j1d8q1p1q1d4c1a3g1x1z10x1d1i1h4c1d5h3g1a3x1z11x1j1c1h1d11c1a3o1x1z12x1j1d11i1b1a2o1x1z14x1j1d9i1b1a2o1x1z13x4d8i1b1a2g1x4z10x1j1i1h1q1d1j2d2i1c1b1a2b1a2o1j1i1h1x1z8x1j1k1j1i1h1d1k1u3s5p1o1a1h1k1j1i1o1x1z7x1j1k1j1d1h1d1u1w7v1t1p1a1h1k1j1d1o1x1z7x1j1k1j1d1h1d1u1w7v1t1p1a1h1k1j1d1o1x1z7x1j1k1j1d1h1d1u1w7v1t1p1a1h1k1j1d1h1i1x1z6x1j2d2h1d1u1w7v1t1p1a1h1j1d5x1z5x1d4h1d1u1w7v1t1p1a1b1d6r1x1z4x1d4h1d1u1w7v1t1p1a1b1d6r1x1z4x1d4h1d1u1w7v1t1p1a1b1d6r1x1z4x1i1d3h1d1s1w7v1t1p1a1b1d6r1x1z4x1i1d3i1d1r1p1s6p2g1a1b1d6r1x1z4x1r1d3c6b1i1c4a2h1d6r1x1z4x1r1d3j1c1i2c2a1o1c1j1c2b1p1s1d6r1x1z5x2r1x2c1d2c2a1x1c1j1c2b1p1r1d6x1z8x1z1x1c1d2c2a1x1c1j1c2b2d7r1x1z9x1c5a1x1c4b1o1j1d5j1x1z10x1c5a1x1c4b1a1x3r1x3z11x1c5a1x1c4b1a1x1z2x1z14x1c4q1a1x1c4o1m1x1z18x5t1x6t1x1z22x1t1x1z4x1t1x1z22x1t1x1z4x1t1x1z21x1v1t1x1z3x1t2x1z22x2z5x2z11"},{"n":"เอเลี่ยน","cu":"02091608161e21543c32ac523bc55c47f2705157754fa3774ced754df67755647d55f48057ff875a767f58fc8557ff875e768890c965fffe197484a893a1ca8cacc09fafda1b1b2f|32x48|z8x2z11x3z15x1s2x1z9x1s3x1z14x1s2x11r1s2x1z15x2l2j1f3i1e3x4z15x1m4j1f5e4x1z15x1m6j1f6e3x1z14x1m6o1f7e3x1z12x1j1m7f7e4x1z10x1l1j1m7j1f7e4x1z9x1j2m7f8e5x1z8x1f2m6o1f9e2d1e1x1z7x1j1f1c2d1e1o1m2j1f8d1c3e1x1z7x1j1f1b1a3b1c1d2f4d1c2b1a3c1e1x1z7x1j1f1c1a1b1w1b1a2c1f3e1b1a2v1c1a2c1e2x1z6x1f2c1a1b1g1b1a2c1f4c1a2g1b1a2c1e2x1z6x1j1f1d1a6d1f4c1a6d1e2x1z6x1l1f1d1a5b1e1f4d1a6d1e2x1z6x1j1f1d1a5c1f5e1b1a4b1d1e1x1z7x1l1f1e1b1a4c1f6c1a4b1d1e1x1z8x1j1f1e1d1c1a2d1f6c1a2c2d1e2x1z8x1l1f4d1c1e1f6d1c1e5x1z10x1f15e5x1z10x1j1f7e1d2f4e4x1z12x1l1f12e4x1z12x3i2f9e3h1x4z9x1o1j1f1e1v1l2f5e3h1q1t1o1j1f1e1x1z7x1j1m1l1f1i1u1w3v2h3t1v1t3m1j1f1e1x1z7x1j1m1l1f1i1u1w5u5t3m1j1f1e1x1z7x1j1m1l1f1i1u1w5u5t3m1j1f1e1x1z7x1f1j2f1i1u2w3u6t3l1j1f1e1x1z7x1f4i1u11t3f3e1x1z7x1f4i1u11t3f3e1x1z7x1f4i1u11t3f3e1x1z7x1f4i1u11t3f3e1x1z7x1i1f3i1u11t3f4x1z7x1o1f3i1v1u2t3u4t2q1h1f4x1z8x1j1f3x1t1u1t2q2t1u1t3q1x1j1f2j1x1z9x1l2x2t1u1t2q1k1t1u1t3q1x2l1x2z11x2z1x1t1u1t2q1k1t1u1t3q1x1z1x1z16x1t4q1k1t5q1x1z18x1t4q1k1t5q1x1z18x1t4q1k1t5q1x1z18x1t4q1k1t4q1k1x1z18x1k2g4k3g3x1z17x1g1k1q1k1g3k1q1k1g3x1z17x1g7k1g5x1z18x1g5x1g6x1z19x5z1x6z10"},{"n":"อัศวิน","cu":"0d11221f2435555c6e71788d8794a21d49bd2257e8255ef45575be4272e78e99aa8698c2fb1826c2647393a1a896a1b197a4bdfae129a6af99a0aec6a8b5cdb8c7ddc6d4e81b1b2f|32x48|z16x4z27x1m4x1z25x1m6x1z18x7m6x5z13x1v3w3v7u1p1k2o1x1z11x1v3w5v7u1k3x1z11x1v2w7v7p1k2p1x1z10x1v2w7v7q1k2p1x1z10x1v2w7v7q1k2p1x1z10x1v2w7v7q1k2p1x1z10x1v2w6u1v1u1t5e2k1p1x1z10x1v1u1b1a6q1c1a6c1k1p1x1z10x1v1t1a7q1c1a6b1k1p1x1z10x1v1t1a7q1c1a6b1k1p1x1z10x1v1t1a7q1c1a6b1k1p1x1z10x1v1t1a7q1c1a6b1k1p1x1z10x1v2c1b6t1d1b6c1k1p1x1z10x1v16q1k2p1x1z10x1v3u13p1k2p1x1z10x1v3e14k2p1x1z10x1v4k2v2u1k1p1v2u1k1p1q1k2p1x1z10x1v3u1c2u1v1q1c2v2q1c2q1k2p1x1z10x1v4q1t1v3q1t1v3q1t1p1k2p1x1z10x1u1v14t1k3x1z11x2q2u1q1l9i1e1p1q1t1x2z9x1v1u1t1p1v1j1h3i1e2j1h1g1f1i1p1v1u1t1e1x1z6x2j1l2t1q1u1h4s1r2i1h1g1f2p1w1u1t1e1x1z5x1h4g1i1q1u1h4s1r2i1h1g1f2p1w1u1t1e1x1z5x1h4g1f1q1u1h4s1r2i1h1g1f2p1w1u1t1e1x1z5x1h2i2g1f1l2h4s1r2i1h1g1f2l1v1u1t1e1x1z5x1h2o1e1g1f1l1g1h4s1r2i1h1g1f2j1t3e1x1z5x1h2o1e1g1f1l1j1h4s1r2i1h1g1f2i1t3e1x1z5x1h2o1e1g1f1l1v1g1h3e1s2i1h1f3p1t3e1x1z5x1h2e2g1f1l1v1l1i10e1p1u3e1x1z5x1h2e2g1f1u1v11t1k1p1v3t1x1z5x1h2e2g1f1u6q1v2u3k1e1q1v4x1z5x1h2e2g1f1u1x1t1v1t1q1e2t1v1u1q1k1d1x1v4x1z5x1h2i2g1f1x2t1v1t1q1e1x1t1v1u1q1p1d1x2v1x2z6x1h4g1f1x2t1v1t1q1e1x1t1v1u1q1p1d1x1z1x1z8x1g2h1g1f2x2q1t1q2e1x1t2q2p1d1x1z11x2f2x2z1x1q4e1x1t1q3p1d1x1z13x2z3x1q4e1x1t1q3p1d1x1z18x1p3k1e1x1q1p3e1d1x1z18x1d4c2d5c1x1z17x1d5c1d6c1x1z17x1d5c1d6c1x1z18x1c1d3c1x1c1d3c2x1z19x5z1x6z9"},{"n":"พ่อมด","cu":"4a1ea05922c75922c75f24d36024d44d3644612ecf6226d96c2ee86856e1732efc732efc732efc6d71fd8f5824b67b5ea671b9f3c283dec3b27b32fb843af8b38debf8f7f91b1b2f|32x48|z13x7z24x1t1k3t2u1x2z21x1u1k9x1z20x1t1k3t1u1k4t1x1z18x1t1k3u1r2q1k4x1z17x1u1k4q1r3k4t1x1z16x1k5u1r2q1k5t1x1z14x1k7t2k7x1z10x4t1k17x3z6x1g1b2d1e18d1b2x1z5x1b25x1z4x1n1g1b24x1z4x1n4v1q2s5q10x4z5x1n4w1s1r2s4r8p2x1z9x1v2w2r4s1f1r5p1f1r2p2x1z9x1o2w2r4f2r5f2p1r1p2r1x1z8x1o2w2r4p2r5p1o1r2p3x1z8x1o2w2s1r4s6r4p2x1z9x1o2w2s1r2s1w6s4p3x1z9x1o2w3r1w4s1o4w1s3p2x1z9x1o2w15s3x1z10x1o2w16s2x1z10x1o2w16s3x1z9x1o2w16s3x2z8x1o2v3w12s3u1t1i1x1z7x1o2u2t1v1w11s2v1u1t2i1x1z6x1o2u2t1k1v1w9s2q1i1u2t1i1x1z6x1o2u2t1k2u1v1w5s2v1j1b1i1u2t1i1x1z6x1o2u2t1k2t1u4j2u1t1k1d1b1i1u2t1i1x1z6x1o2u2t1k12d1b1i1u1t2i1x1z6x1o2u1t2k12d1b1i1t3i1x1z6x1o2u1t2k12d1b1i1t3i1x1z6x1o2u1t2k12d1b1i1t3i1x1z6x1o2q1s2q1k11d1b1g1q1s1q1j1x1z6x1o2r1s1g2h11d2g2q1r1s1x1z6x1o2r1q1e17g1r2x1z6x1o2s1q1e18s1x1z7x1o2w1g1e18x1z8x1o2v1e19h1x1z7x1o2q1e19h1x1z7x1o2g1e20x1z7x1o2g1e20h1x1z6x1o2g1e20h1x1z6x1o2g1e20h1x1z6x1o2g4d13g5x1z6x1o2x4f13x5z7x1o2x1z3x1f5x2f4x1z13x2z5x5z2x4z10"},{"n":"แพนด้า","cu":"161926181d2a191d2a1c212e1f2533242a373d414c4b4e595b5e68696b74787a8280828996979eadafb4babbbfcccdd0e0e1e3efeff0fdfdfdffffffffffffffffffffffff1b1b2f|32x48|z8x4z27x1f1e3x1z25x1f1b4e1x5z20x1c1b3h1k1p1t4x2z17x1d1b3k1s1t8x1z17x1b2h1r1t10x1z16x1e1g1p1t12x1z16x1o1t14x1z15x1t15x1z14x1t17x1z13x1t3r1n2q1t7r1n2x1z13x1t2q1h1b2f1o1t5q1h1b2d1x1z12x1t2j1b1i1k1e1g1r1t4j1b1i1k1e1d1x1z10x1t2q1e2q1t1i1b1n1t3q1e2q1t1i1b1x1z10x1t2q1d1b1j1l1f1b1n1t3q1d1b1j1l1f1b1x1z11x1t1s1h1b4e1q1t3s1h1b4d1x1z11x1t2o1f1b2c1m1t1r1o1q1t1o1f1b2c1f1x1z11x1t3p1k1j1n1s1t1j1b1g1r1t1p1k1j1x2z12x1t9n1i1m1s1t4x1z14x1t15x1z15x1t7s1m1k2q1t3x1z16x1t13x1z18x1t11x1z17x4t9x1z17x1e1b2l1t5s1t1x4z15x1d1e1c1b1k1t11x1z14x1d1e1c1b1k1t11x1z14x1d1e1c1b1k1t11x1z14x1d1e1c1b1k1t11x1z14x1b1c1b2k1t11x1z14x1b4k1t11x1z14x1b4k1t11x1z14x1b4k1t11x1z14x1b4k1t11x1z14x1e1b3k1t11x1z14x1f1b3h1p1j1i3j1q1m1i3a1x1z14x1d1b1d1e1x1d1e1c1b1a1x1f1e1d1b1a1c1x1z14x5d1e1c1b1a1x1f1e1d1b1a1c1x1z18x1d1e1c1b1a1x1f1e1d1b1a1c1x1z18x1c2b2a1x1e1c1b2a1c1x1z18x1b4a1x1e1b3a1c1x1z18x1b4a1x1e1b3a1c1x1z18x1b4a1x1e1b3a1c1x1z17x1f1d2b2a1f1d2c1b1a2x1z17x1c1d2b2a1f1c1d1c1b2a1x1z17x1d1b4a1f1b5a1x1z18x1d5x1d4c1d1x1z19x5z1x6z8"},{"n":"นักเดินป่า","cu":"2a29252b3a263a392f5a36252f55213b76244c812b77533155a02d3e413e4b50478257445da43f7e9d4372c949867a609c9d9877d04ed17b57ea986ffaa880cdc4bdfcfcfb1b1b2f|32x48|z12x9z21x2k1c1j6k1x2z18x1j2g1i3o5k1j1x1z16x1k1e1i3o1r6o1g1k1x1z15x1k1i3o1r8o1k1x1z14x1k1i3o1r4m5o1j1k1x3z11x1b1i3o1r2f1e3f4b4k1x1z10x1b1g1i2m2e1i4g7i1f1k1x1z9x1b1e3a1b1g4e1a6e2f1b1x1z9x1j1a5l9h1a1b3x1z10x1j1a4d1s1h3s3l1h2c1x3z7x5k1d4s2l1h1d1s1t2h3c1x1z8x1k1b4a1l1s1d2t1u1w1q1d1t1u1t1d1q1v1d1x1z7x1p1f1i2m2f1s2h2u2w1q1d1t1u1t1d1q1v1d1x1z6x1p1g1i4m1g1l1s3u4s1u1t2s1t2d1x1z6x1j1i3m1g1i2d1h1s2u5t1s2u2s1d1x1z6x1c1g1i2m1g1i1g1e1a1s2t1u4s3u2s1d1x1z6x1j1g1i3f2e2a1h1l1t1u8s1p1k1x1z6x1j1g1i2g1e3b3e1l1s1t3s3l1a1c1x1z2x3z2x1k1e1f5e1a1b1e1f1e1s7c1b1c1x1z1x1k1d1k1x1z2x1c1b1e1f1g1f1p1v1q1k1e1g1j1v1s4v1k1g1a1p1x2c1d1k1x1z2x1j1f1g1i1f1k1w3v1b1g1f1j1w1v3w1k1m1k1v1k1x1a1d1j1x1z2x1j1i3d1v1w3q1b1g2j1w5k1i1k1v1l1p1h1d1l1x1z2x1k1i1o1e1s2t1v2c1k1m1g1j1w5k1g1j1v1s5d1x1z1x1j1g1i1d1t1u1s1l2s1u2t1h1w5k1f1c1u1t1s1h1s2d1x1z1x1k1f1e1c1s1u7t1h1w5k1f1c1t2s1a1l1s1d1x2j1g1i1f1c1s1u7t1d1w5n1g1a1l1s1l1a1l1s1k1x2j1e4d1s1t6s1p1w5v1g1c1x1d2a1d1j1x1z1x1j1f1g1f1e2d1h6q1w7g1b1x3c1d1j1x1z1x1j1f3e1f1e3b2k1q1w8q1c1x1z1x1c1d1j1x1z1x1j1e1f1e2f1e3j1k1q1w9v1j1x1z1x1c1a1j1x1z1x1k1b1e3f1e2b1q4v8q1j1x1z1x1c1d1j1x1z2x1k1b1e2f2e1a1b4e7b2a1x1z1x1j1h1j1x1z3x1k1c1e4b1f1g1m1i1m1o4m3i1b1x1z1x1j1h1j1x1z4x2c1b3a1g2m1o1r3o3r2o1c1x1z1x1j1h1j1x1z6x4j1g1i1o1r3m1g1i2o1r1o1j1x1z1x1c1h1j1x1z9x1j1g1i1r4m1e1i1o1r2o1c1x1z1x1j1h1j1x1z9x1c1f1i1o4m1e1m1o3m1c1x1z1x1j1h1j1x1z9x1k1a1b1c3a1j1a1b1c3b1k1x1z1x1c1h1j1x1z10x1k1s2t2h1x1c1s1t3k1x1z2x1j1h1j1x1z10x1j1s2t2l1x1a1l1s1t2j1x1z2x1j1h1j1x1z10x1c1a1c1j2c1x1a2c1j2a1x1z2x1j1h1j1x1z10x1c2j1k1j1c1x1a2c1j2a1x1z2x1c1h1j1x1z10x1c2j2c2x1a2c3j1x1z2x1c1h1j1x1z10x1c1a1c1j3k1c1a2c1j3x1z1x1j1c1j1x1z10x1a4c1a1j1c1a3c3x1z2x1c1x1z11x1j1a2c3x2c5j1x1z2x1p1x1z12x6z2x6z4x1z3"}];
var CUI=99,SPC={},CUC={},AVC={},AVT={},CHS="abcdefghijklmnopqrstuvwx";
function cuDecode(str){
  if(typeof str!=="string"||str.length>3000)return null;if(CUC[str]!==undefined)return CUC[str];
  var r=null,m=/^((?:[0-9a-f]{6}){1,24})\|(\d{1,2})x(\d{1,2})\|((?:[a-xz]\d{1,4})+)$/.exec(str);
  if(m){var pal=m[1].match(/.{6}/g),W=+m[2],H=+m[3];
    if(W>=4&&H>=4&&W<=48&&H<=64){var cv=document.createElement("canvas");cv.width=W;cv.height=H;var g=cv.getContext("2d"),pos=0,ok=true,re=/([a-xz])(\d{1,4})/g,t;
      while((t=re.exec(m[4]))){var n=+t[2];if(t[1]!=="z"){var k=CHS.indexOf(t[1]);if(k>=pal.length){ok=false;break}g.fillStyle="#"+pal[k];
          for(var q=0;q<n;q++){var p=pos+q;g.fillRect(p%W,Math.floor(p/W),1,1)}}pos+=n;if(pos>W*H){ok=false;break}}
      if(ok&&pos===W*H)r=cv}}
  var ks=Object.keys(CUC);if(ks.length>60)delete CUC[ks[0]];CUC[str]=r;return r}
function cuHash(str){var h=5381;for(var i=0;i<str.length;i++)h=((h*33)^str.charCodeAt(i))>>>0;return h.toString(36)}
function isCustom(){return (S.gAv|0)===CUI&&!!S.gCu&&!!cuDecode(S.gCu)}
function myAv(){if(isCustom())return cuDecode(S.gCu);var a=S.gAv|0;if(a===CUI)a=0;return clamp(a,0,SPR.length-1)}
function avFallback(id){var h=0;for(var i=0;i<id.length;i++)h=(h*31+id.charCodeAt(i))>>>0;return h%SPR.length}
function avIdx(v,id){var a=Math.round(+v);return (isFinite(a)&&a>=0&&a<SPR.length)?a:avFallback(id)}
var BLANK=null;
function spriteImg(i){if(i&&i.nodeType)return i;var d=SPR[clamp(i|0,0,SPR.length-1)],im=d&&d.cu?cuDecode(d.cu):null;
  if(im)return im;if(!BLANK){BLANK=document.createElement("canvas");BLANK.width=BLANK.height=16}return BLANK}
function spriteDim(im,px){var D=px*(im.height>im.width?1.35:1);return im.height>im.width?{w:D*im.width/im.height,h:D}:{w:D,h:D*im.height/im.width}}
function drawSprite(c,i,cx,by,px){var im=spriteImg(i),d=spriteDim(im,px);c.save();c.imageSmoothingEnabled=false;c.drawImage(im,Math.round(cx-d.w/2),Math.round(by-d.h),Math.round(d.w),Math.round(d.h));c.restore()}
function spriteCanvas(i,px){var im=spriteImg(i),cv=document.createElement("canvas"),k=px/Math.max(im.width,im.height);cv.width=im.width;cv.height=im.height;
  cv.style.width=Math.round(im.width*k)+"px";cv.style.height=Math.round(im.height*k)+"px";cv.style.imageRendering="pixelated";
  cv.getContext("2d").drawImage(im,0,0);return cv}
function marker8(c,x,y,av,color,name,stale){
  c.save();c.globalAlpha=stale?.55:1;
  c.beginPath();c.ellipse(x,y,10,4.5,0,0,6.283);c.fillStyle=color;c.fill();c.lineWidth=2;c.strokeStyle=css("--surface");c.stroke();
  if(stale){c.setLineDash([3,3]);c.lineWidth=1.5;c.strokeStyle=color;c.beginPath();c.ellipse(x,y,15,7,0,0,6.283);c.stroke();c.setLineDash([])}
  drawSprite(c,av,x,y+3,38);
  if(name){c.font="600 11px "+css("--font");c.textAlign="center";c.textBaseline="alphabetic";c.lineWidth=3;c.strokeStyle=css("--surface");c.strokeText(name,x,y+19);c.fillStyle=css("--ink");c.fillText(name,x,y+19)}
  c.restore()}
function friendMarker(c,x,y,f){marker8(c,x,y,f.av,f.color,f.name,f.stale)}
function ownMarker(c,x,y){if(RPON)return;marker8(c,x,y,myAv(),(grp.on&&!S.gView&&grp.myColor)?grp.myColor:css("--gps"),(grp.on&&grp.name&&!S.gView)?grp.name:"",false)}
function spriteAt(c,i,x,yPt,sz){var d=spriteDim(spriteImg(i),sz),by=Math.max(yPt-4,d.h+2);drawSprite(c,i,x,by,sz)}

async function gPush(){
  if(S.gView||!S.gShare||!gpsFix)return;
  var now=Date.now();
  if(now-grp.lastTry<8000&&gpsFix.t===grp.lastFix)return;
  if(gpsFix.t===grp.lastFix&&now-grp.lastTry<30000)return;
  grp.lastTry=now;
  var body=JSON.stringify({n:grp.name,la:Math.round(gpsFix.lat*1e6)/1e6,lo:Math.round(gpsFix.lon*1e6)/1e6,ac:Math.round(gpsFix.acc),t:gpsFix.t,k:(route&&!route.sample&&gpsKm!=null?Math.round(gpsKm*100)/100:null),av:(isCustom()?CUI:myAv()),ch:(isCustom()?cuHash(S.gCu):null),s:{".sv":"timestamp"}});
  try{
    var t0=Date.now(),r=await fetchT(fbBase()+"/rooms/"+grp.room+"/"+myUid()+".json",{method:"PUT",body:body,headers:{"Content-Type":"application/json"}},8000);
    if(!r.ok)throw new Error("HTTP "+r.status);
    grp.sentLocal=(t0+Date.now())/2;grp.lastOk=Date.now();grp.lastFix=gpsFix.t;grp.pushErr="";
  }catch(e){grp.pushErr=(e&&/HTTP (401|403)/.test(e.message))?"ฐานข้อมูลไม่อนุญาต ตรวจกฎ (rules)":"ส่งตำแหน่งไม่ได้ (ไม่มีสัญญาณ)"}
}
async function gSyncAv(){
  if(S.gView||!isCustom())return;var key=grp.room+"|"+cuHash(S.gCu);if(grp.avKey===key)return;
  var r=await fetchT(fbBase()+"/avatars/"+grp.room+"/"+myUid()+".json",{method:"PUT",body:JSON.stringify(S.gCu),headers:{"Content-Type":"application/json"}},10000);
  if(!r.ok)throw new Error("HTTP "+r.status);grp.avKey=key}
function gDelMine(room){try{fetchT(fbBase()+"/rooms/"+room+"/"+myUid()+".json",{method:"DELETE"},5000);fetchT(fbBase()+"/avatars/"+room+"/"+myUid()+".json",{method:"DELETE"},5000)}catch(e){}}
async function gPoll(){
  try{
    var r=await fetchT(fbBase()+"/rooms/"+grp.room+".json",{cache:"no-store"},8000);
    if(!r.ok)throw new Error("HTTP "+r.status);
    var data=await r.json(),me=null,list=[],mine=myUid();
    if(data&&typeof data==="object"){
      Object.keys(data).forEach(function(k){
        if(k==="_route")return;var d=data[k];if(!d||typeof d!=="object")return;
        var la=+d.la,lo=+d.lo,s=+d.s;if(!isFinite(la)||!isFinite(lo)||!isFinite(s)||Math.abs(la)>90||Math.abs(lo)>180)return;
        if(k===mine){me=d;return}
        list.push({id:k,av:(+d.av===CUI?CUI:avIdx(d.av,k)),ch:String(d.ch||"").slice(0,12),k:(d.k==null?null:+d.k),name:String(d.n||"?").slice(0,24),lat:la,lon:lo,acc:+d.ac||0,t:+d.t||s,s:s,color:colorOf(k)});
      });
    }
    if(me&&isFinite(+me.s)&&grp.sentLocal)grp.offset=+me.s-grp.sentLocal;
    var now=Date.now()+grp.offset;
    list.forEach(function(f){
      f.u=(f.lon+180)/360;f.v=merc(f.lat);f.age=Math.max(0,now-f.s);f.stale=f.age>5*60000;
      f.km=null;f.off=null;f.ni=0;
      if(route&&!route.sample){var q=nearestIn(f.lat,f.lon,0,route.n);f.km=q.km;f.off=q.off;f.ni=q.i}
      else if(isFinite(f.k)&&f.k!=null){f.km=f.k;f.ni=route?clamp(Math.round(f.k*1000/route.step),0,route.n):0}
    });
    list=list.filter(function(f){return f.age<12*3600000});
    var cmap=assignColors(list.map(function(f){return f.id}).concat([mine]));grp.myColor=cmap[mine];
    list.forEach(function(f){f.color=cmap[f.id]||f.color});
    var need=[];
    list.forEach(function(f){if(f.av!==CUI)return;var key=f.id+"|"+f.ch;if(AVC[key]){f.av=AVC[key]}else{f.av=avFallback(f.id);need.push({f:f,key:key})}});
    for(var ni=0;ni<need.length&&ni<6;ni++){var nd=need[ni];if(Date.now()-(AVT[nd.key]||0)<20000)continue;AVT[nd.key]=Date.now();
      try{var ar=await fetchT(fbBase()+"/avatars/"+grp.room+"/"+nd.f.id+".json",{cache:"no-store"},8000);
        if(ar.ok){var cs=await ar.json(),cc=cuDecode(cs);if(cc&&cuHash(cs)===nd.f.ch){AVC[nd.key]=cc;nd.f.av=cc}}}catch(e){}}
    list.forEach(function(f){var tr=grp.trails[f.id]||(grp.trails[f.id]=[]),last=tr[tr.length-1];
      if(!last||Math.abs(last[0]-f.u)+Math.abs(last[1]-f.v)>2e-8){tr.push([f.u,f.v,f.ni||0]);if(tr.length>900)tr.splice(0,200)}});
    grp.friends=list;grp.pollErr="";
  }catch(e){grp.pollErr=(e&&/HTTP (401|403)/.test(e.message))?"ฐานข้อมูลไม่อนุญาต ตรวจกฎ (rules)":"ไม่มีสัญญาณอินเทอร์เน็ต"}
}
function routeId(r){return Math.round(r.total)+"_"+r.n}
function routePack(){var st=Math.max(1,Math.round(40/route.step)),out=[],pl=0,po=0,pe=0,i,idx=[];
  for(i=0;i<route.n;i+=st)idx.push(i);idx.push(route.n);
  idx.forEach(function(i){var la=Math.round(route.lat[i]*1e5),lo=Math.round(route.lon[i]*1e5),el=Math.round(route.ele[i]);out.push((la-pl)+","+(lo-po)+","+(el-pe));pl=la;po=lo;pe=el});
  return out.join(";")}
function routeUnpack(p){var pts=[],la=0,lo=0,el=0;
  String(p).split(";").forEach(function(t){var q=t.split(",");la+=+q[0];lo+=+q[1];el+=+q[2];
    if(!isFinite(la)||!isFinite(lo)||!isFinite(el)||Math.abs(la)>9e6||Math.abs(lo)>18e6)throw new Error("bad route");pts.push([la/1e5,lo/1e5,el])});
  if(pts.length<2)throw new Error("bad route");return pts}
function restoreOwn(){
  if(ownPlan){cps=ownPlan.cps;planStart=ownPlan.ps;ownPlan=null;renderCps();$("planStart").value=planStart;save()}
  if(route&&route.viewer){var r=LS.get("tcc.route"),nr=null;if(r){try{nr=build(JSON.parse(r))}catch(e){}}setRoute(nr,false)}
}
async function gSyncRoute(){
  var base=fbBase()+"/routes/"+grp.room,real=route&&!route.sample&&!route.viewer;
  if(real&&!S.gView){
    var id=routeId(route),key=grp.room+"|"+id;if(grp.routeKey===key)return;
    var r=await fetchT(base+"/h.json",{cache:"no-store"},8000);if(!r.ok)throw new Error("HTTP "+r.status);
    var hh=await r.json();
    if(hh!==id){
      var body=JSON.stringify({nm:String(route.name||"").slice(0,40),h:id,tot:Math.round(route.total),p:routePack(),
        c:JSON.stringify(cps.map(function(x){return [String(x.name||"").slice(0,20),x.km,x.time].concat(x.d==null?[]:[x.d])})),ps:planStart,s:{".sv":"timestamp"}});
      var r2=await fetchT(base+".json",{method:"PUT",body:body,headers:{"Content-Type":"application/json"}},15000);
      if(!r2.ok)throw new Error("HTTP "+r2.status);
    }
    grp.routeKey=key;return;
  }
  if(real||!S.gView)return;
  var now=Date.now();if(now-grp.routeTried<(route&&route.viewer?60000:15000))return;grp.routeTried=now;
  var q=await fetchT(base+".json",{cache:"no-store"},15000);if(!q.ok)throw new Error("HTTP "+q.status);
  var d=await q.json();if(!d||!d.p)return;
  if(route&&route.viewer&&route.vh===d.h)return;
  var R=build({name:String(d.nm||"เส้นทางจากกลุ่ม"),pts:routeUnpack(d.p)});R.viewer=true;R.vh=d.h;
  if(S.gView&&d.c){try{var cc=JSON.parse(d.c).map(function(x){return x[3]!=null&&isFinite(+x[3])?{name:String(x[0]),km:+x[1],time:String(x[2]),d:+x[3]}:{name:String(x[0]),km:+x[1],time:String(x[2])}}).filter(function(x){return isFinite(x.km)&&/^\d{1,2}:\d{2}$/.test(x.time)});
    if(cc.length){if(!ownPlan)ownPlan={cps:cps,ps:planStart};cps=cc;if(/^\d{1,2}:\d{2}$/.test(d.ps||""))planStart=d.ps;renderCps();$("planStart").value=planStart}}catch(e){}}
  setRoute(R,false);$("gpxMsg").className="msg";$("gpxMsg").textContent="ใช้เส้นทางจากกลุ่ม "+grp.room+" (ดูอย่างเดียว ไม่ได้บันทึกในเครื่อง)";
}
async function gCycle(){
  if(!grp.on||grp.busy)return;grp.busy=true;
  try{try{await gSyncAv()}catch(e){}await gPush();try{await gSyncRoute()}catch(e){}try{await histFlush()}catch(e){}await gPoll()}finally{grp.busy=false}
  renderGroup();drawAll();
}
function gLoop(){clearTimeout(grp.timer);if(!grp.on)return;gCycle().then(function(){grp.timer=setTimeout(gLoop,5000)})}

function gStatus(){
  var m=$("gMsg");
  if(!fbBase()){m.className="msg err";m.textContent="ยังไม่ได้ตั้งค่าฐานข้อมูล Firebase (ดูหัวข้อ ตั้งค่า Firebase ด้านล่าง)";return}
  if(!grp.on){m.className="msg";m.textContent="ยังไม่ได้เข้ากลุ่ม";return}
  var err=grp.pushErr||grp.pollErr;
  if(err){m.className="msg err";m.textContent=err+(grp.lastOk?" · ส่งสำเร็จล่าสุด "+hhmm(grp.lastOk)+" น.":"");return}
  m.className="msg";
  if(S.gView){m.textContent="โหมดผู้ชม · เชื่อมต่อแล้ว (ไม่ส่งตำแหน่งของคุณ)";return}
  m.textContent="เชื่อมต่อแล้ว · "+(S.gShare?(gpsFix?"ส่งตำแหน่งล่าสุด "+hhmm(grp.lastOk||Date.now())+" น.":"เปิด GPS ที่แท็บตั้งค่าเพื่อแชร์ตำแหน่ง"):"หยุดแชร์ตำแหน่งของคุณอยู่ (ยังเห็นเพื่อน)");
}
function renderGroup(){
  gStatus();
  var box=$("gList");box.textContent="";
  $("gLeave").hidden=!grp.on;$("gJoin").textContent=grp.on?"อัปเดตชื่อ/รหัส":"เข้าร่วมกลุ่ม";
  var line=$("grpLine");
  if(!grp.on){line.hidden=true;return}
  var viewer=!!S.gView,rt=route&&!route.sample?route.total/1000:null,myKm=runnerKm(),rows=(viewer?[]:[{me:true,av:myAv(),name:grp.name||"ฉัน",km:myKm,color:grp.myColor||"#e8590c",off:offRoute?(gpsFix?gpsFix.off:0):null,age:0,stale:false}]).concat(grp.friends.map(function(f){return f}));
  rows.sort(function(a,b){return (b.km==null?-1:b.km)-(a.km==null?-1:a.km)});
  var head=document.createElement("div");head.className="ghead";["ชื่อ","กม.",viewer?"เหลือ":"ต่างจากฉัน","เห็นเมื่อ"].forEach(function(t){var s=document.createElement("span");s.textContent=t;head.appendChild(s)});box.appendChild(head);
  rows.forEach(function(f){
    var r=document.createElement("div");r.className="grow"+(f.me?" me":"");
    var nm=document.createElement("span");nm.className="gn";
    var dot=document.createElement("i");dot.className="gdot";dot.style.background=f.color;dot.appendChild(spriteCanvas(f.av==null?myAv():f.av,24));
    var tx=document.createElement("span");var t1=document.createElement("b");t1.textContent=f.name+(f.me?" (ฉัน)":"");
    var t2=document.createElement("small");
    var offLim=Math.max(S.offDist||50,f.acc||0);
    if(f.me)t2.textContent=f.off!=null?"ออกนอกเส้นทาง "+Math.round(f.off)+" ม.":(gpsFix?"บนเส้นทาง":"ยังไม่เปิด GPS");
    else if(f.off!=null&&f.off>offLim){t2.textContent="ออกนอกเส้นทาง "+Math.round(f.off)+" ม.";t2.className="bad"}
    else t2.textContent=f.km!=null?"บนเส้นทาง":"ไม่มีเส้นทาง";
    if(!f.me&&f.stale){t2.textContent+=" · สัญญาณเก่า";t2.className="bad"}
    tx.appendChild(t1);tx.appendChild(document.createElement("br"));tx.appendChild(t2);nm.appendChild(dot);nm.appendChild(tx);r.appendChild(nm);
    var c2=document.createElement("span");c2.className="n mono";c2.textContent=f.km!=null?f.km.toFixed(1):"-";r.appendChild(c2);
    var c3=document.createElement("span");c3.className="n mono";c3.textContent=viewer?(f.km!=null&&rt!=null?Math.max(0,rt-f.km).toFixed(1)+" กม.":"-"):f.me?"-":(f.km!=null?(f.km-myKm>=0?"+":"−")+Math.abs(f.km-myKm).toFixed(1)+" กม.":"-");r.appendChild(c3);
    var c4=document.createElement("span");c4.className="n mono"+(f.stale?" bad":"");c4.textContent=f.me?"ตอนนี้":ageTxt(f.age)+"ก่อน";r.appendChild(c4);
    box.appendChild(r);
  });
  if(!grp.friends.length){var em=document.createElement("div");em.className="hempty";em.textContent=(viewer?"ยังไม่มีเพื่อนส่งตำแหน่งในกลุ่มนี้":"ยังไม่มีเพื่อนในกลุ่ม ส่งลิงก์เชิญให้เพื่อนเปิดแล้วกดเข้าร่วม");box.appendChild(em)}
  // สรุปบนหน้าหลัก
  var ahead=null,behind=null;
  grp.friends.forEach(function(f){if(f.km==null)return;var d=f.km-myKm;if(d>=0&&(!ahead||d<ahead.d))ahead={d:d,f:f};if(d<0&&(!behind||-d<behind.d))behind={d:-d,f:f}});
  var txt=viewer?"ผู้ชม · กลุ่ม "+grp.room+" · "+grp.friends.length+" คนกำลังวิ่ง":"กลุ่ม "+grp.room+" · "+(grp.friends.length+1)+" คน";
  if(viewer){var lead=null;grp.friends.forEach(function(f){if(f.km!=null&&(!lead||f.km>lead.km))lead=f});if(lead)txt+=" · นำ: "+lead.name+" กม. "+lead.km.toFixed(1)}
  if(!viewer&&ahead)txt+=" · นำหน้า: "+ahead.f.name+" +"+ahead.d.toFixed(1)+" กม.";
  if(!viewer&&behind)txt+=" · ตามหลัง: "+behind.f.name+" −"+behind.d.toFixed(1)+" กม.";
  line.hidden=false;line.textContent=txt;
}
function joinGroup(){
  var name=$("gName").value.trim().slice(0,24),room=$("gRoom").value.trim().toUpperCase().replace(/[^A-Z0-9]/g,""),m=$("gMsg");
  if(!name&&S.gView)name="ผู้ชม";
  if(!name){m.className="msg err";m.textContent="ใส่ชื่อของคุณก่อน (หรือเลือกโหมดผู้ชม)";return}
  if(!roomOk(room)){m.className="msg err";m.textContent="รหัสกลุ่มต้องเป็นตัวอักษร A-Z หรือเลข 4-12 ตัว";return}
  if(!fbBase()){gStatus();return}
  var changed=grp.on&&(grp.room!==room);
  if(changed){gDelMine(grp.room)}
  grp.on=true;grp.room=room;grp.name=name;grp.friends=[];grp.trails={};grp.lastFix=0;grp.lastTry=0;grp.routeKey="";grp.routeTried=0;grp.avKey="";grp.avKey="";
  S.gName=S.gView&&name==="ผู้ชม"?(S.gName||""):name;S.gRoom=room;S.gOn=true;save();$("gRoom").value=room;unlockAudio();
  gLoop();renderGroup();
}
function leaveGroup(){
  if(!grp.on)return;
  gDelMine(grp.room)
  grp.on=false;grp.friends=[];grp.trails={};clearTimeout(grp.timer);S.gOn=false;save();restoreOwn();renderGroup();drawAll();
}
/* ===== ประวัติเส้นทาง (log ย้อนหลัง) + เล่นย้อนหลัง ===== */
var HQ={pts:[],last:null,lastFlush:0,metaKey:"",err:"",room:""};
function hqLoad(){try{var o=JSON.parse(LS.get("tcc.hq")||"null");if(o&&o.room&&Array.isArray(o.pts)){HQ.room=o.room;HQ.pts=o.pts}}catch(e){}}
function hqSave(){LS.set("tcc.hq",JSON.stringify({room:HQ.room,pts:HQ.pts.slice(-3000)}))}
hqLoad();
function histRec(){
  if(!grp.on||S.gView||!S.gShare||!gpsFix)return;
  if(HQ.room!==grp.room){HQ.room=grp.room;HQ.pts=[];HQ.last=null}
  var f=gpsFix,L=HQ.last;
  if(f.acc>80)return; // สัญญาณหยาบเกินไปไม่เก็บ
  if(L){var dtS=(f.t-L[0])/1000,dm=Math.hypot((f.lat-L[1])*111320,(f.lon-L[2])*111320*Math.cos(f.lat*Math.PI/180));
    if(!(dtS>=30&&dm>=6)&&dm<20&&dtS<120)return; if(dtS<5)return}
  var p=[f.t,Math.round(f.lat*1e5)/1e5,Math.round(f.lon*1e5)/1e5,(route&&!route.sample&&gpsKm!=null)?Math.round(gpsKm*100)/100:null];
  HQ.pts.push(p);HQ.last=p;hqSave();
}
function hqEnc(pts){ // ชุดจุด -> สตริงสั้น: t0|lat0,lon0|dt,dla,dlo,km;...
  var a=pts[0],t=a[0],la=Math.round(a[1]*1e5),lo=Math.round(a[2]*1e5),o=[];
  for(var i=0;i<pts.length;i++){var p=pts[i],pla=Math.round(p[1]*1e5),plo=Math.round(p[2]*1e5);
    o.push(Math.round((p[0]-t)/1000).toString(36)+","+(pla-la).toString(36)+","+(plo-lo).toString(36)+","+(p[3]==null?"":Math.round(p[3]*100).toString(36)));
    t=p[0];la=pla;lo=plo}
  return a[0].toString(36)+"|"+Math.round(a[1]*1e5).toString(36)+","+Math.round(a[2]*1e5).toString(36)+"|"+o.join(";")}
function hqDec(s){
  if(typeof s!=="string")return[];var m=s.split("|");if(m.length!==3)return[];
  var t=parseInt(m[0],36),ll=m[1].split(","),la=parseInt(ll[0],36),lo=parseInt(ll[1],36),out=[];
  if(!isFinite(t)||!isFinite(la)||!isFinite(lo))return[];
  m[2].split(";").forEach(function(r){var q=r.split(",");if(q.length<3)return;var dt=parseInt(q[0],36),dla=parseInt(q[1],36),dlo=parseInt(q[2],36);
    if(!isFinite(dt)||!isFinite(dla)||!isFinite(dlo))return;
    t+=dt*1000;la+=dla;lo+=dlo;var k=q[3]?parseInt(q[3],36)/100:null;out.push([t,la/1e5,lo/1e5,isFinite(k)?k:null])});
  return out}
async function histFlush(force){
  if(!grp.on||S.gView||!HQ.pts.length||HQ.room!==grp.room)return;
  var now=Date.now();if(!force&&now-HQ.lastFlush<300000)return;
  HQ.lastFlush=now;
  var base=fbBase()+"/tracks/"+grp.room+"/"+myUid();
  try{
    var mk=grp.name+"|"+(isCustom()?cuHash(S.gCu):myAv());
    if(HQ.metaKey!==mk){
      var mr=await fetchT(base+"/m.json",{method:"PUT",body:JSON.stringify({n:grp.name,av:(isCustom()?CUI:myAv()),cu:(isCustom()?S.gCu:null)}),headers:{"Content-Type":"application/json"}},10000);
      if(!mr.ok)throw new Error("HTTP "+mr.status);HQ.metaKey=mk}
    var n=Math.min(HQ.pts.length,300),chunk=HQ.pts.slice(0,n),key="c"+chunk[0][0].toString(36);
    var r=await fetchT(base+"/c/"+key+".json",{method:"PUT",body:JSON.stringify(hqEnc(chunk)),headers:{"Content-Type":"application/json"}},10000);
    if(!r.ok)throw new Error("HTTP "+r.status);
    HQ.pts.splice(0,n);hqSave();HQ.err="";
    if(HQ.pts.length)HQ.lastFlush=0; // ยังเหลือ ส่งต่อรอบหน้า
  }catch(e){HQ.err=(e&&/HTTP (401|403)/.test(e.message))?"บันทึกประวัติไม่ได้: ต้องอัปเดตกฎ (rules) ใน Firebase":"บันทึกประวัติไม่ได้ (ไม่มีสัญญาณ) เก็บไว้ในเครื่องก่อน"}
}
document.addEventListener("visibilitychange",function(){if(document.hidden&&grp.on)histFlush(true).catch(function(){})});

/* ----- หน้าเล่นย้อนหลัง (ใช้แผนที่เดิม 2D/ดาวเทียม/3D) ----- */
var RP={open:false,data:[],t0:0,t1:0,T:0,play:false,speed:60,raf:0,last:0,cs:[],ph:null,mv:null,rec:null};
function rpFinish(list,emptyMsg){
  var m=$("rpMsg");RP.data=list;
  if(!list.length){m.className="msg";m.textContent=emptyMsg;rpDraw();return}
  RP.t0=Math.min.apply(null,list.map(function(x){return x.pts[0][0]}));RP.t1=Math.max.apply(null,list.map(function(x){return x.pts[x.pts.length-1][0]}));
  RP.T=RP.t0;m.textContent="";rpSplits();rpFit();rpDraw()}
function rpKm(pts){if(route){pts.forEach(function(p){if(p[3]==null){var q=nearestIn(p[1],p[2],0,route.n);p[3]=q.off<300?q.km:null}})}}
function rpLoad(){
  var m=$("rpMsg");m.textContent="กำลังโหลดประวัติ…";m.className="msg";
  return histFlush(true).catch(function(){}).then(function(){return fetchT(fbBase()+"/tracks/"+grp.room+".json",{cache:"no-store"},15000)}).then(function(r){
    if(!r.ok)throw new Error("HTTP "+r.status);return r.json()}).then(function(j){
    var ids=Object.keys(j||{}),colors=assignColors(ids),list=[];
    ids.forEach(function(id){var u=j[id]||{},mm=u.m||{},pts=[];
      Object.keys(u.c||{}).sort().forEach(function(k){hqDec(u.c[k]).forEach(function(p){pts.push(p)})});
      pts.sort(function(a,b){return a[0]-b[0]});
      var dd=[];pts.forEach(function(p){if(!dd.length||p[0]>dd[dd.length-1][0])dd.push(p)});pts=dd;
      if(pts.length<2)return;
      var av=(mm.av===CUI&&typeof mm.cu==="string"&&cuDecode(mm.cu))?cuDecode(mm.cu):avIdx(mm.av,id);
      rpKm(pts);
      list.push({id:id,name:String(mm.n||"?").slice(0,24),av:av,color:colors[id],pts:pts,me:id===myUid()})});
    rpFinish(list,"ยังไม่มีประวัติในกลุ่มนี้ (ประวัติจะถูกบันทึกจากเครื่องของคนที่เปิดแอปและแชร์ตำแหน่งระหว่างวิ่ง)");
  }).catch(function(e){m.className="msg err";m.textContent=(e&&/HTTP (401|403)/.test(e.message))?"อ่านประวัติไม่ได้: ต้องอัปเดตกฎ (rules) ใน Firebase ก่อน":"โหลดประวัติไม่ได้ (ไม่มีสัญญาณ)"});
}
/* นำเข้า GPX (มีเวลา) มาเล่นย้อนหลังในเครื่อง ไม่ส่งขึ้น Firebase */
function gpxTimed(text,synth){
  var doc=new DOMParser().parseFromString(text,"application/xml");
  if(doc.getElementsByTagName("parsererror").length)throw new Error("อ่านไฟล์ไม่ได้");
  var tags=function(n,name){var l=n.getElementsByTagNameNS("*",name);return l.length?l:n.getElementsByTagName(name)};
  var nodes=tags(doc,"trkpt");if(!nodes.length)nodes=tags(doc,"rtept");
  var raw=[],timed=[];
  for(var i=0;i<nodes.length;i++){var la=parseFloat(nodes[i].getAttribute("lat")),lo=parseFloat(nodes[i].getAttribute("lon"));if(isNaN(la)||isNaN(lo))continue;
    var te=tags(nodes[i],"time")[0],t=te?Date.parse(te.textContent.trim()):NaN,ee=tags(nodes[i],"ele")[0],ev=ee?parseFloat(ee.textContent):NaN;
    raw.push({la:la,lo:lo,e:isNaN(ev)?null:ev});if(!isNaN(t))timed.push([t,Math.round(la*1e5)/1e5,Math.round(lo*1e5)/1e5,null])}
  if(raw.length<2)throw new Error("ไม่พบจุดเส้นทางในไฟล์ (trkpt/rtept)");
  var pts;
  if(timed.length>=2&&timed.length>=raw.length*.5){pts=timed;pts.sort(function(a,b){return a[0]-b[0]})}
  else{
    if(!synth){var er=new Error("NOTIME");er.notime=true;throw er}
    // ไม่มีเวลา (เช่นเส้นทางแผนจากแอปอื่น): สร้างเวลาสมมติจากเพซ + เวลาเพิ่มตามทางขึ้น
    var d=0,asc=0,t0=synth.start,base=raw[0].e;pts=[];
    raw.forEach(function(p,k){if(k){d+=hav(raw[k-1].la,raw[k-1].lo,p.la,p.lo)}
      if(p.e!=null){if(base==null)base=p.e;if(p.e-base>=3){asc+=p.e-base;base=p.e}else if(p.e<base)base=p.e}
      pts.push([t0+(d/1000*synth.pace*60+asc*6)*1000,Math.round(p.la*1e5)/1e5,Math.round(p.lo*1e5)/1e5,null])})}
  var out=[];pts.forEach(function(p){var l=out[out.length-1];if(!l||p[0]-l[0]>=5000)out.push(p)});
  if(out.length<2)throw new Error("จุดเวลาไม่พอ");
  if(out.length>4000){var o2=[],st=(out.length-1)/3999;for(var q=0;q<4000;q++)o2.push(out[Math.round(q*st)]);out=o2}
  return out}
function rpImportFiles(files){
  var m=$("rpMsg");m.className="msg";m.textContent="กำลังอ่านไฟล์…";
  var list0=Array.prototype.slice.call(files,0,8),prog=list0.map(function(){return 0});
  var jobs=list0.map(function(f,idx){var nm=f.name.replace(/\.gpx$/i,"").slice(0,24);
    return gpxStream(f,function(p){prog[idx]=p;m.textContent="กำลังอ่านไฟล์ "+Math.round(prog.reduce(function(a,b){return a+b},0)/prog.length*100)+"%"+(f.size>6*1048576?" (ไฟล์ใหญ่ "+Math.round(f.size/1048576)+" MB)":"")}).then(function(res){
      try{return {name:nm,res:res,pts:gpxStreamTimed(res),idx:idx}}catch(e){return e.notime?{name:nm,res:res,need:true,idx:idx,fn:f.name}:{err:f.name+": "+e.message}}
    }).catch(function(e){return {err:f.name+": "+e.message}})});
  Promise.all(jobs).then(function(rs){
    var needs=rs.filter(function(r){return r.need}),synthNote="";
    if(needs.length){
      var pv=prompt("ไฟล์ GPX "+needs.length+" ไฟล์ไม่มีเวลาบันทึก (เช่นเส้นทางแผนจากแอปอื่น) จะเล่นตามเพซสมมติ\nใส่เพซบนทางราบ (นาที/กม.) ช่วงไต่จะเพิ่มเวลาให้อัตโนมัติ:","7"),pace=parseFloat(String(pv||"").replace(",","."));
      if(isFinite(pace)&&pace>=2&&pace<=30){
        var ps=/^\d{1,2}:\d{2}$/.test(planStart||"")?planStart:"06:00",hm=ps.split(":"),dt=new Date();dt.setHours(+hm[0],+hm[1],0,0);
        needs.forEach(function(r){try{r.pts=gpxStreamTimed(r.res,{pace:pace,start:dt.getTime()});r.need=false;r.name=(r.name+" (สมมติ)").slice(0,24);synthNote="เวลาสมมติเพซ "+pace+" นาที/กม. ออกตัว "+ps}catch(e){r.err=r.fn+": "+e.message}})
      }else needs.forEach(function(r){r.err=r.fn+": ไม่มีเวลาในไฟล์ และไม่ได้ใส่เพซสมมติ"})}
    var errs=rs.filter(function(r){return r.err}).map(function(r){return r.err}),ok=rs.filter(function(r){return !r.err&&r.pts});
    if(!ok.length){m.className="msg err";m.textContent=errs.join(" · ")||"ไม่มีไฟล์ที่เล่นได้";return}
    if(!route){try{var R=build(gpxStreamRoute(ok[0].res,ok[0].name));RP.tmpRoute=true;setRoute(R,false)}catch(e){}}
    ok.forEach(function(r){r.res=null});
    var ids=ok.map(function(r,i){return "g"+i}),colors=assignColors(ids);
    var list=ok.map(function(r,i){rpKm(r.pts);return {id:ids[i],name:r.name,av:avFallback(ids[i]+r.name),color:colors[ids[i]],pts:r.pts,me:false}});
    rpFinish(list,"");m.className="msg";m.textContent=synthNote;if(errs.length){m.className="msg err";m.textContent="ข้ามบางไฟล์: "+errs.join(" · ")}
  })}
function rpAt(d,T){var p=d.pts;if(T<p[0][0])return null;var n=p.length;if(T>=p[n-1][0])return {lat:p[n-1][1],lon:p[n-1][2],km:p[n-1][3],end:true,i:n-1};
  var lo=0,hi=n-1;while(hi-lo>1){var m=(lo+hi)>>1;if(p[m][0]<=T)lo=m;else hi=m}
  var a=p[lo],b=p[hi],f=(T-a[0])/(b[0]-a[0]);if(b[0]-a[0]>600000)f=0; // ขาดหายนานกว่า 10 นาที ค้างจุดเดิม
  return {lat:a[1]+(b[1]-a[1])*f,lon:a[2]+(b[2]-a[2])*f,km:(a[3]!=null&&b[3]!=null)?a[3]+(b[3]-a[3])*f:a[3],end:false,i:lo,gap:b[0]-a[0]>600000}}
function rpFit(){
  var u0=1,u1=0,v0=1,v1=0,cv=$("map"),i;
  function add(u,v){if(u<u0)u0=u;if(u>u1)u1=u;if(v<v0)v0=v;if(v>v1)v1=v}
  if(route)for(i=0;i<=route.n;i+=3)add(route.mu[i],route.mv[i]);
  RP.data.forEach(function(d){d.pts.forEach(function(p,k){if(k%3===0)add((p[2]+180)/360,merc(p[1]))})});
  if(u1<u0)return;
  if(cv.clientWidth>0){MV.w=cv.clientWidth;MV.h=cv.clientHeight}
  var du=Math.max(u1-u0,1e-6),dv=Math.max(v1-v0,1e-6);
  MV.u=(u0+u1)/2;MV.v=(v0+v1)/2;MV.z=clamp(Math.log(Math.min(MV.w/(du*256),MV.h/(dv*256))*.86)/Math.LN2,3,17);reqDraw()}
function rpDraw(){
  RP.cs=[];
  if(RP.data.length){
    $("rpTime").textContent=hhmm(RP.T)+" น. · ผ่านไป "+Math.floor((RP.T-RP.t0)/3600000)+":"+pad(Math.floor((RP.T-RP.t0)/60000)%60);
    var s=$("rpSl");if(document.activeElement!==s||true)s.value=Math.round((RP.T-RP.t0)/Math.max(1,RP.t1-RP.t0)*1000);
    RP.data.forEach(function(d){var cur=rpAt(d,RP.T);if(cur)RP.cs.push({d:d,cur:cur})});
    var info=RP.cs.slice().sort(function(a,b){return (b.cur.km==null?-1:b.cur.km)-(a.cur.km==null?-1:a.cur.km)});RP.info=info;
    var box=$("rpList");box.textContent="";
    info.forEach(function(x){var r=document.createElement("div");r.className="rprow";var dot=document.createElement("i");dot.className="gdot";dot.style.background=x.d.color;dot.appendChild(spriteCanvas(x.d.av,22));
      var n=document.createElement("b");n.textContent=x.d.name+(x.d.me?" (ฉัน)":"");var k=document.createElement("span");k.className="mono";k.textContent=(x.cur.km!=null?x.cur.km.toFixed(1)+" กม.":"-")+(x.cur.end?" · จบข้อมูล":"");
      if(RP.mode==="gpx"){dot.style.cursor="pointer";dot.title="แตะเพื่อเปลี่ยนตัวละคร";dot.onclick=function(){x.d.av=((typeof x.d.av==="number"?x.d.av:-1)+1)%SPR.length;rpDraw()}}
      r.appendChild(dot);r.appendChild(n);r.appendChild(k);box.appendChild(r)})}
  reqDraw()}
function rpIdx(cur){return cur.km!=null&&route?idxAt(clamp(cur.km,0,route.total/1000)):null}
function rpPts(d,cur){ // จุดเส้นทางที่ผ่านมาแล้ว ตัดเส้นเมื่อขาดหาย
  var out=[],p=d.pts,prev=0,seg=null;
  for(var i=0;i<=cur.i&&i<p.length;i++){if(p[i][0]>RP.T)break;
    if(!seg||p[i][0]-prev>600000){seg=[];out.push(seg)}seg.push(p[i]);prev=p[i][0]}
  if(seg&&!cur.gap)seg.push([RP.T,cur.lat,cur.lon,cur.km]);else if(!seg)out.push([[RP.T,cur.lat,cur.lon,cur.km]]);
  return out}
function rpDrawAll(c,pf){
  RP.cs.forEach(function(x){
    rpPts(x.d,x.cur).forEach(function(seg){
      if(seg.length<2)return;var step=Math.max(1,Math.ceil(seg.length/1200)),pp=[];
      for(var k=0;k<seg.length;k+=step)pp.push(pf(seg[k][1],seg[k][2],seg[k][3]));pp.push(pf(seg[seg.length-1][1],seg[seg.length-1][2],seg[seg.length-1][3]));
      var path=function(){var open=false;c.beginPath();pp.forEach(function(p){if(!p){open=false;return}open?c.lineTo(p[0],p[1]):c.moveTo(p[0],p[1]);open=true})};
      c.lineJoin="round";c.lineCap="round";path();c.strokeStyle=css("--surface");c.globalAlpha=.9;c.lineWidth=8;c.stroke();
      path();c.strokeStyle=x.d.color;c.globalAlpha=1;c.lineWidth=5;c.stroke()})});
  RP.cs.forEach(function(x){var p=pf(x.cur.lat,x.cur.lon,x.cur.km);if(p)marker8(c,p[0],p[1],x.d.av,x.d.color,x.d.name,x.cur.end||x.cur.gap)})}
function rpOver2d(c,W,H,ws){rpDrawAll(c,function(lat,lon){return [W/2+((lon+180)/360-MV.u)*ws,H/2+(merc(lat)-MV.v)*ws]})}
function rpOver3d(c,W,H,proj,zOf){var last=0;
  rpDrawAll(c,function(lat,lon,km){var u=(lon+180)/360,v=merc(lat),k=km!=null?idxAt(clamp(km,0,route.total/1000)):last;last=k;
    return proj((u-G.u0)*G.mpu,-(v-G.v0)*G.mpu,zOf(u,v,clamp(k,0,route.n)))})}
function rpSplits(){
  var box=$("rpSplit");box.textContent="";if(!RP.data.length||!cps.length)return;
  var sorted=cps.slice().sort(function(a,b){return a.km-b.km});
  var tb=document.createElement("table");tb.className="rptb";
  var hd=document.createElement("tr");hd.appendChild(document.createElement("th")).textContent="จุด";
  RP.data.forEach(function(d){var th=document.createElement("th");th.textContent=d.name;th.style.color=d.color;hd.appendChild(th)});tb.appendChild(hd);
  sorted.forEach(function(cp){
    var tr=document.createElement("tr"),th=document.createElement("th");th.textContent=cp.name+" ("+cp.km+")";tr.appendChild(th);
    var times=RP.data.map(function(d){var p=d.pts;for(var i=1;i<p.length;i++){if(p[i][3]!=null&&p[i][3]>=cp.km){var a=p[i-1],b=p[i];
          if(a[3]!=null&&b[3]>a[3]&&b[0]-a[0]<=600000)return a[0]+(b[0]-a[0])*(cp.km-a[3])/(b[3]-a[3]);return b[0]}}return null});
    var best=Math.min.apply(null,times.filter(function(x){return x!=null}).concat([Infinity]));
    times.forEach(function(t){var td=document.createElement("td");td.className="mono";
      if(t==null)td.textContent="-";else{td.textContent=hhmm(t);if(t-best>=60000){var s=document.createElement("small");s.textContent=" +"+Math.round((t-best)/60000)+"น.";td.appendChild(s)}}tr.appendChild(td)});
    tb.appendChild(tr)});
  box.appendChild(tb)}
function rpTick(ts){
  if(!RP.play||!RP.open)return;
  var dt=RP.last?Math.min(200,ts-RP.last):16;RP.last=ts;
  RP.T+=dt*RP.speed;if(RP.T>=RP.t1){RP.T=RP.t1;rpPlay(false);if(RP.rec)setTimeout(function(){rpDraw();setTimeout(function(){rpRecStop(true)},400)},50)}
  rpDraw();RP.raf=requestAnimationFrame(rpTick)}
function rpPlay(on){RP.play=on;RP.last=0;$("rpPlay").textContent=on?"⏸ หยุด":"▶ เล่น";cancelAnimationFrame(RP.raf);
  if(on){if(RP.T>=RP.t1)RP.T=RP.t0;RP.raf=requestAnimationFrame(rpTick)}}
function rpOpen(mode){
  if(mode!=="gpx"&&(!grp.on||!fbBase())){var gm=$("gMsg");gm.className="msg err";gm.textContent="เข้าร่วมกลุ่มและตั้งค่า Firebase ก่อน หรือใช้ปุ่มเล่นจากไฟล์ GPX";return}
  RP.mode=mode==="gpx"?"gpx":"fb";
  RP.open=true;RPON=true;RP.mv={u:MV.u,v:MV.v,z:MV.z};
  var mb=$("mapbox");RP.ph=document.createComment("mapbox");mb.parentNode.insertBefore(RP.ph,mb);$("rpHost").appendChild(mb);
  $("rpFull").hidden=false;$("rpTitle").textContent=RP.mode==="gpx"?"เล่นย้อนหลังจากไฟล์ GPX":"เล่นย้อนหลัง · กลุ่ม "+grp.room;
  RP.data=[];setFollow(false);rpDraw();setTimeout(function(){rpFit()},60);if(RP.mode==="fb")rpLoad();else{$("rpMsg").className="msg";$("rpMsg").textContent="เลือกไฟล์ GPX ที่มีเวลา (เลือกได้หลายไฟล์ = หลายคน)";$("rpFile").click()}}
function rpClose(){
  RP.fol=-1;RP.spin=false;$("rpLock").textContent="🎯 ไม่ล็อก";$("rpSpin").classList.remove("primary");
  if(RP.rec)rpRecStop(false);rpPlay(false);RP.open=false;RPON=false;$("rpFull").hidden=true;
  if(RP.ph&&RP.ph.parentNode){RP.ph.parentNode.insertBefore($("mapbox"),RP.ph);RP.ph.parentNode.removeChild(RP.ph)}
  if(RP.tmpRoute){RP.tmpRoute=false;setRoute(null,false)}
  $("rpFull").classList.remove("rp-fs");$("rpFs").textContent="⛶ เต็มจอ";try{if(document.fullscreenElement)document.exitFullscreen()}catch(e){}
  if(RP.mv){MV.u=RP.mv.u;MV.v=RP.mv.v;MV.z=RP.mv.z}reqDraw()}
/* ----- บันทึกเป็นวิดีโอ ----- */
function rpRecFrame(){
  var r=RP.rec;if(!r)return;var cv=r.cv,c=cv.getContext("2d"),W=cv.width,H=cv.height;
  c.fillStyle=css("--bg");c.fillRect(0,0,W,H);
  try{ if(mode3d){c.drawImage($("glc"),0,0,W,H);c.drawImage($("map3d"),0,0,W,H)}else c.drawImage($("map"),0,0,W,H)}catch(e){}
  var k=W/Math.max(1,$("map").clientWidth||W);c.save();c.scale(k,k);
  var w=W/k,h=H/k;c.font="700 15px "+css("--mono");c.textAlign="left";c.textBaseline="top";
  var t=hhmm(RP.T)+" น. · ผ่านไป "+Math.floor((RP.T-RP.t0)/3600000)+":"+pad(Math.floor((RP.T-RP.t0)/60000)%60);
  c.fillStyle=css("--surface");c.globalAlpha=.85;c.fillRect(8,8,c.measureText(t).width+16,26);c.globalAlpha=1;c.fillStyle=css("--ink");c.fillText(t,16,13);
  var lines=(RP.info||[]).slice(0,6);c.font="600 12px "+css("--font");
  lines.forEach(function(x,i){var s=(i+1)+". "+x.d.name+"  "+(x.cur.km!=null?x.cur.km.toFixed(1)+" กม.":"-"),y=40+i*20,tw=c.measureText(s).width;
    c.fillStyle=css("--surface");c.globalAlpha=.85;c.fillRect(8,y,tw+30,18);c.globalAlpha=1;c.fillStyle=x.d.color;c.fillRect(10,y+4,10,10);c.fillStyle=css("--ink");c.fillText(s,25,y+3)});
  c.restore()}
function rpRecStart(){
  var m=$("rpMsg");
  if(!RP.data.length){m.className="msg err";m.textContent="ยังไม่มีข้อมูลให้บันทึก";return}
  if(!window.MediaRecorder||!HTMLCanvasElement.prototype.captureStream){m.className="msg err";m.textContent="เบราว์เซอร์นี้บันทึกวิดีโอไม่ได้ (ต้องใช้ Chrome/Safari รุ่นใหม่)";return}
  var host=$("rpHost"),dpr=Math.min(window.devicePixelRatio||1,2),W=Math.round(host.clientWidth*dpr/2)*2,H=Math.round(host.clientHeight*dpr/2)*2,cv=document.createElement("canvas");cv.width=W;cv.height=H;
  var types=["video/mp4;codecs=avc1","video/mp4","video/webm;codecs=vp9","video/webm;codecs=vp8","video/webm"],mt="";
  for(var i=0;i<types.length;i++){if(MediaRecorder.isTypeSupported(types[i])){mt=types[i];break}}
  var st,mr,chunks=[];
  try{st=cv.captureStream(30);mr=mt?new MediaRecorder(st,{mimeType:mt,videoBitsPerSecond:4000000}):new MediaRecorder(st)}catch(e){m.className="msg err";m.textContent="เริ่มบันทึกวิดีโอไม่ได้";return}
  RP.rec={cv:cv,mr:mr,chunks:chunks,mt:mr.mimeType||mt||"video/webm"};
  mr.ondataavailable=function(e){if(e.data&&e.data.size)chunks.push(e.data)};
  mr.onstop=function(){var r=RP.rec;RP.rec=null;RPREC=null;$("rpRec").textContent="⏺ บันทึกวิดีโอ";if(!r||!r.save)return;
    var blob=new Blob(chunks,{type:r.mt}),ext=/mp4/.test(r.mt)?"mp4":"webm",a=document.createElement("a");a.href=URL.createObjectURL(blob);a.download="trail-replay-"+grp.room+"."+ext;
    document.body.appendChild(a);a.click();setTimeout(function(){URL.revokeObjectURL(a.href);a.remove()},4000);
    m.className="msg";m.textContent="บันทึกวิดีโอแล้ว ("+(blob.size/1048576).toFixed(1)+" MB) ดูไฟล์ "+a.download+" ในโฟลเดอร์ดาวน์โหลด"};
  RPREC=true;RP.T=RP.t0;rpDraw();
  try{rpRecFrame();cv.getContext("2d").getImageData(0,0,1,1)}catch(e){RP.rec=null;RPREC=null;m.className="msg err";m.textContent="แหล่งภาพแผนที่นี้ไม่อนุญาตให้บันทึกวิดีโอ (CORS) ลองใช้แผนที่ปกติหรือดาวเทียมค่าเริ่มต้น";return}
  mr.start(500);$("rpRec").textContent="⏹ หยุดและบันทึก";m.className="msg";m.textContent="กำลังบันทึกวิดีโอ… (เล่นอยู่ อย่าสลับแอป)";rpPlay(true)}
function rpRecStop(save){var r=RP.rec;if(!r)return;r.save=save!==false;RPREC=null;try{r.mr.stop()}catch(e){RP.rec=null}}
$("rpRec").onclick=function(){RP.rec?rpRecStop(true):rpRecStart()};
$("gReplay").onclick=function(){rpOpen("fb")};$("rpImport").onclick=function(){rpOpen("gpx")};$("rpPick").onclick=function(){$("rpFile").click()};$("rpFile").onchange=function(e){if(e.target.files&&e.target.files.length)rpImportFiles(e.target.files);e.target.value=""};
RP.fol=-1;RP.spin=false;
function rpAnim(ts){if(!RP.open||(!RP.spin&&RP.fol<0)){RP.anim=0;return}
  var dt=RP.al?Math.min(100,ts-RP.al):16;RP.al=ts;
  var tg=RP.fol>=0?RP.data[RP.fol]:(RP.info&&RP.info[0]?RP.info[0].d:RP.data[0]);
  var x=tg&&RP.cs.filter(function(q){return q.d===tg})[0];
  if(x){MV.u=(x.cur.lon+180)/360;MV.v=merc(x.cur.lat);
    if(RP.spin&&mode3d){var p=x.d.pts,i=x.cur.i,A=p[Math.max(0,i-3)],B=p[Math.min(p.length-1,i+4)],dy=B[1]-A[1],dx=(B[2]-A[2])*Math.cos(A[1]*Math.PI/180);
      if(Math.hypot(dx,dy)*111320>8){var tb=Math.atan2(dx,dy)*180/Math.PI,df=((tb-cam.b+540)%360)-180;cam.b=(cam.b+df*(1-Math.exp(-dt/700))+360)%360}}}
  reqDraw();RP.anim=requestAnimationFrame(rpAnim)}
function rpAnimOn(){if(!RP.anim){RP.al=0;RP.anim=requestAnimationFrame(rpAnim)}}
$("rpLock").onclick=function(){if(!RP.data.length)return;RP.fol++;if(RP.fol>=RP.data.length)RP.fol=-1;
  $("rpLock").textContent=RP.fol<0?"🎯 ไม่ล็อก":"🎯 "+RP.data[RP.fol].name;
  if(RP.fol>=0&&MV.z<14.5)MV.z=15.5;rpAnimOn();reqDraw()};
$("rpSpin").onclick=function(){RP.spin=!RP.spin;$("rpSpin").classList.toggle("primary",RP.spin);if(RP.spin&&!mode3d)$("rpMsg").textContent="หมุนตามทิศวิ่งใช้ได้ในโหมด 3D (กดปุ่ม 3D บนแผนที่)";rpAnimOn()};
$("rpFs").onclick=function(){var o=$("rpFull"),on=!o.classList.contains("rp-fs");o.classList.toggle("rp-fs",on);$("rpFs").textContent=on?"✕ ย่อ":"⛶ เต็มจอ";
  try{if(on&&o.requestFullscreen)o.requestFullscreen().catch(function(){});else if(!on&&document.fullscreenElement)document.exitFullscreen()}catch(e){}
  setTimeout(function(){reqDraw()},120)};
document.addEventListener("fullscreenchange",function(){if(!document.fullscreenElement&&RP.open&&$("rpFull").classList.contains("rp-fs")){$("rpFull").classList.remove("rp-fs");$("rpFs").textContent="⛶ เต็มจอ";setTimeout(reqDraw,120)}});
$("rpClose").onclick=rpClose;$("rpPlay").onclick=function(){rpPlay(!RP.play)};
$("rpSl").oninput=function(e){RP.T=RP.t0+(RP.t1-RP.t0)*(+e.target.value)/1000;rpDraw()};
Array.prototype.forEach.call(document.querySelectorAll("[data-rps]"),function(b){b.onclick=function(){RP.speed=+b.getAttribute("data-rps");
  Array.prototype.forEach.call(document.querySelectorAll("[data-rps]"),function(x){x.classList.toggle("primary",x===b)})}});

async function gPullRoute(){
  var m=$("gMsg");if(!grp.on||!fbBase()){m.className="msg err";m.textContent="เข้าร่วมกลุ่มก่อน";return}
  try{var q=await fetchT(fbBase()+"/routes/"+grp.room+".json",{cache:"no-store"},15000);if(!q.ok)throw new Error("HTTP "+q.status);
    var d=await q.json();if(!d||!d.p){m.className="msg err";m.textContent="กลุ่มนี้ยังไม่มีเส้นทางบน Firebase";return}
    var R=build({name:String(d.nm||"เส้นทางจากกลุ่ม"),pts:routeUnpack(d.p)});R.viewer=true;R.vh=d.h;
    if(d.c){try{var cc=JSON.parse(d.c).map(function(x){return x[3]!=null&&isFinite(+x[3])?{name:String(x[0]),km:+x[1],time:String(x[2]),d:+x[3]}:{name:String(x[0]),km:+x[1],time:String(x[2])}}).filter(function(x){return isFinite(x.km)&&/^\d{1,2}:\d{2}$/.test(x.time)});
      if(cc.length){if(!ownPlan)ownPlan={cps:cps,ps:planStart};cps=cc;if(/^\d{1,2}:\d{2}$/.test(d.ps||""))planStart=d.ps;renderCps();$("planStart").value=planStart}}catch(e){}}
    setRoute(R,false);$("gpxMsg").className="msg";$("gpxMsg").textContent="ใช้เส้นทางจากกลุ่ม "+grp.room+" (ไม่ได้บันทึกในเครื่อง)";
    m.className="msg";m.textContent="โหลดเส้นทางของกลุ่มแล้ว"
  }catch(e){m.className="msg err";m.textContent="โหลดเส้นทางไม่ได้ ("+((e&&e.message)||"ไม่มีสัญญาณ")+")"}}
async function gDelFb(what){ // what: "mine" = ประวัติของเรา, "all" = ประวัติของเรา + เส้นทางของกลุ่ม
  if(!grp.on||!fbBase())return true;
  var base=fbBase(),ok=true;
  try{
    var r1=await fetchT(base+"/tracks/"+grp.room+"/"+myUid()+".json",{method:"DELETE"},10000);ok=ok&&r1.ok;
    if(what==="all"){var r2=await fetchT(base+"/routes/"+grp.room+".json",{method:"DELETE"},10000);ok=ok&&r2.ok;grp.routeKey=""}
  }catch(e){ok=false}
  HQ.pts=[];HQ.last=null;HQ.metaKey="";hqSave();return ok}
$("gPullRoute").onclick=gPullRoute;
$("gClearFb").onclick=async function(){
  var m=$("gMsg");if(!grp.on){m.className="msg err";m.textContent="เข้าร่วมกลุ่มก่อน";return}
  if(S.gView){m.className="msg err";m.textContent="โหมดผู้ชมลบข้อมูลกลุ่มไม่ได้";return}
  if(!confirm("ลบเส้นทาง GPX ของกลุ่ม "+grp.room+" และประวัติของคุณบน Firebase? เพื่อนจะไม่เห็นเส้นทางนี้และเล่นย้อนหลังของคุณไม่ได้อีก"))return;
  var ok=await gDelFb("all");m.className=ok?"msg":"msg err";m.textContent=ok?"ลบเส้นทางของกลุ่มและประวัติของคุณบน Firebase แล้ว (ในเครื่องยังเก็บไว้ ใช้ปุ่มล้างเส้นทางเพื่อล้างในเครื่อง)":"ลบบน Firebase ไม่ได้ (ตรวจสัญญาณหรือกฎ rules)"};
/* ===== ภาพสรุป (จัดเลย์เอาต์เองได้ / ธีมสี / รูปถ่ายพื้นหลัง / โปร่งใส) ===== */
var SH=window.TCC_SH={src:[],cur:null,tmr:0,data:null,dk:null,pos:{},sel:"route",rects:{},order:[],photo:null,avOv:{},nmOv:{},drag:null,raf:0};
function hex2(h){h=h.replace("#","");if(h.length===3)h=h.replace(/(.)/g,"$1$1");return [parseInt(h.substr(0,2),16),parseInt(h.substr(2,2),16),parseInt(h.substr(4,2),16)]}
function rgba(h,a){var r=hex2(h);return "rgba("+r[0]+","+r[1]+","+r[2]+","+a+")"}
function lum(h){var r=hex2(h);return (0.299*r[0]+0.587*r[1]+0.114*r[2])/255}
function mixc(a,b,t){var x=hex2(a),y=hex2(b),m=function(i){return Math.round(x[i]+(y[i]-x[i])*t)};return "rgb("+m(0)+","+m(1)+","+m(2)+")"}
var SHT={green:["เขียวเข้ม","#1f3a2c","#2fd08f"],forest:["เขียวป่า","#0f2a1d","#8be28b"],mint:["มิ้นต์","#e6f4ec","#0a8f5a"],navy:["กรมท่า","#14213d","#ffb703"],ocean:["ทะเล","#0b3954","#5bc0eb"],sky:["ฟ้าใส","#e8f1fb","#1d6fd8"],
  black:["ดำ","#111111","#ff6b35"],graphite:["กราไฟต์","#2b2d31","#00d1b2"],cream:["ครีม","#f6f3ec","#d9480f"],sunset:["พระอาทิตย์ตก","#3a1c14","#ff8a3d"],orange:["ส้มสด","#e8590c","#fff3bf"],
  purple:["ม่วง","#2a1745","#c77dff"],wine:["ไวน์","#3b0d1f","#ff6b8b"],pink:["ชมพู","#fff0f5","#e0457b"],red:["แดง","#b3201a","#ffd166"],white:["ขาว","#ffffff","#e8590c"],custom:["กำหนดเอง","#1f3a2c","#2fd08f"]};
var SHFONT={app:null,serif:"Georgia,'Noto Serif Thai','Times New Roman',serif",mono:"ui-monospace,Menlo,Consolas,monospace",bold:"Impact,'Arial Black','Noto Sans Thai',sans-serif"};
var SHST=[["dist","ระยะทาง"],["gain","ไต่ขึ้นรวม"],["loss","ลงรวม"],["max","จุดสูงสุด"],["min","จุดต่ำสุด"],["time","เวลารวม"],["pace","เพซเฉลี่ย"],["speed","ความเร็วเฉลี่ย"],["keff","Km-effort"],["diff","ระดับความยาก"]];
var SHNAME={route:"เส้นทาง",title:"ชื่อรายการ",sub:"วันที่/คำบรรยาย",chart:"กราฟความสูง",chars:"ตัวละคร",foot:"ชื่อแอป"};
SHST.forEach(function(s){SHNAME["st_"+s[0]]=s[1]});
function shTheme(o){var t=SHT[o.theme]||SHT.green,bg=t[1],acc=t[2];if(o.theme==="custom"){bg=o.cbg;acc=o.cacc}
  var dark=lum(bg)<.55;return {bg:bg,acc:acc,ink:dark?"#ffffff":"#1b1b1b",sub:dark?"rgba(255,255,255,.75)":"rgba(27,27,27,.65)",fill:rgba(acc,.28),dark:dark}}
function shNorm(kind,pts){if(kind==="rp")return pts.map(function(p){return {lat:p[1],lon:p[2],t:p[0],km:p[3],ni:null}});
  return pts.map(function(q){return {lat:q[0],lon:q[1],t:null,km:null,ni:q[4]==null?null:q[4]}})}
function shSources(){
  var L=[];
  if(RP.open&&RP.data.length)RP.data.forEach(function(d){L.push({k:"rp:"+d.id,label:"วิ่งจริง: "+d.name,kind:"rp",name:d.name,pts:d.pts,av:d.av,color:d.color,ref:d})});
  if(trail.length>=10)L.push({k:"me",label:"รอยที่ฉันเดิน (GPS ในเครื่อง)",kind:"me",name:(grp.on&&grp.name&&!S.gView)?grp.name:"ฉัน",pts:trail,av:myAv(),color:(grp.on&&grp.myColor)||"#e8590c"});
  if(route&&!route.ghost)L.push({k:"gpx",label:"เส้นทาง GPX ของสนาม",kind:"gpx",name:"",pts:null,av:myAv(),color:"#e8590c"});
  return L}
function gainLoss(series){var g=0,l=0;if(series.length<2)return [0,0];var base=series[0].e;
  for(var k=1;k<series.length;k++){var df=series[k].e-base;if(df>=3){g+=df;base=series[k].e}else if(df<=-3){l-=df;base=series[k].e}}return [g,l]}
function shCompute(src){
  var o={dist:0,gain:0,loss:0,max:null,min:null,series:[],line:[],time:null,pace:null,hasEle:false};
  if(src.kind==="gpx"){var R=route,st=Math.max(1,Math.floor(R.n/400));
    for(var i=0;i<=R.n;i+=st){o.line.push([R.lat[i],R.lon[i]]);o.series.push({d:i*R.step,e:R.se[i]})}
    o.line.push([R.lat[R.n],R.lon[R.n]]);o.dist=R.total;var gl=gainLoss(o.series);o.gain=R.gain;o.loss=gl[1];o.max=R.max;o.min=Math.min.apply(null,o.series.map(function(s){return s.e}));o.hasEle=true;return o}
  var P=shNorm(src.kind==="rp"?"rp":"me",src.pts),d=0,prev=null;
  P.forEach(function(p){
    var jump=prev?hav(prev.lat,prev.lon,p.lat,p.lon):0,gap=prev&&p.t&&prev.t&&p.t-prev.t>600000;
    if(prev&&!gap&&jump<2000)d+=jump;
    if(!prev||gap||jump>=2000)o.line.push(null);
    o.line.push([p.lat,p.lon]);
    var e=null;
    if(route&&!route.ghost){var ix=p.km!=null?idxAt(clamp(p.km,0,route.total/1000)):(p.ni!=null?clamp(p.ni,0,route.n):null);
      if(ix==null){var q=nearestIn(p.lat,p.lon,0,route.n);if(q.off<400)ix=q.i}
      if(ix!=null)e=route.se[ix]}
    if(e!=null)o.series.push({d:d,e:e});
    prev=p});
  o.dist=d;o.hasEle=o.series.length>3;
  if(o.hasEle){var gl2=gainLoss(o.series);o.gain=gl2[0];o.loss=gl2[1];o.max=Math.max.apply(null,o.series.map(function(s){return s.e}));o.min=Math.min.apply(null,o.series.map(function(s){return s.e}))}
  if(o.series.length>500){var s2=[],st2=(o.series.length-1)/499;for(var z=0;z<500;z++)s2.push(o.series[Math.round(z*st2)]);o.series=s2}
  var f=P[0],l=P[P.length-1];if(f&&l&&f.t&&l.t&&l.t>f.t){o.time=l.t-f.t;if(d>500)o.pace=o.time/1000/(d/1000)}
  return o}
function shChars(src){
  var L=[];
  if(RP.open&&RP.data.length)RP.data.forEach(function(d){L.push({k:"rp:"+d.id,av:d.av,name:d.name,color:d.color,sel:src&&src.k==="rp:"+d.id})});
  else if(grp.on){if(!S.gView)L.push({k:"me",av:myAv(),name:grp.name||"ฉัน",color:grp.myColor||"#e8590c",sel:true});grp.friends.forEach(function(f){L.push({k:"f:"+f.id,av:f.av,name:f.name,color:f.color,sel:false})})}
  else L.push({k:"me",av:myAv(),name:"",color:"#e8590c",sel:true});
  L.forEach(function(x){var ok=SH.avOv[x.k];if(ok!=null)x.av=ok==="custom"?(isCustom()?cuDecode(S.gCu):x.av):ok;if(SH.nmOv[x.k]!=null&&x.sel)x.name=SH.nmOv[x.k]});
  return L}
function shFmtT(ms){var s=Math.round(ms/1000),h=Math.floor(s/3600),m=Math.floor(s/60)%60;return h+":"+pad(m)+":"+pad(s%60)}
function shFmtPace(sec){var m=Math.floor(sec/60),s=Math.round(sec%60);if(s===60){m++;s=0}return m+":"+pad(s)}
function shOpts(){var v=function(id){return $(id).value},c=function(id){return $(id).checked},st=[];
  Array.prototype.forEach.call(document.querySelectorAll("[data-st]"),function(e){if(e.checked&&!e.disabled)st.push(e.getAttribute("data-st"))});
  return {tpl:v("shTpl"),asp:v("shAsp"),bg:v("shBg"),theme:v("shTheme"),cbg:v("shCbg"),cacc:v("shCacc"),grad:c("shGrad"),txt:v("shTxt"),font:v("shFont"),dim:+v("shDim"),lw:+v("shLw"),
    lineOn:c("shLineOn"),lineCol:v("shLine"),title:v("shTitle"),date:v("shDate"),sub:v("shSub"),
    route:c("shRoute"),cps:c("shCps"),chart:c("shChart"),chars:c("shChars"),dateOn:c("shDateOn"),foot:c("shFoot"),grp:c("shGrp"),stats:st}}
function shDraw(cv,o,D,chars,pend,ui){
  var asp={"916":[1080,1920],"45":[1080,1350],"11":[1080,1080]}[o.asp]||[1080,1920],W=asp[0],H=asp[1];cv.width=W;cv.height=H;
  var U=Math.min(W,H*.5625),c=cv.getContext("2d"),T=shTheme(o),font=SHFONT[o.font]||css("--font")||"sans-serif",m=W*.075;
  var transp=o.bg==="none",mapBg=o.bg==="road"||o.bg==="sat",photo=o.bg==="photo"&&SH.photo,over=transp||mapBg||photo;
  var ink=over?(o.txt==="black"?"#111111":"#ffffff"):T.ink,sub=over?(o.txt==="black"?"rgba(0,0,0,.75)":"rgba(255,255,255,.85)"):T.sub;
  var lineCol=o.lineOn?o.lineCol:T.acc;
  c.clearRect(0,0,W,H);
  if(o.bg==="solid"){if(o.grad){var g=c.createLinearGradient(0,0,0,H);g.addColorStop(0,T.bg);g.addColorStop(1,mixc(T.bg,T.acc,.35));c.fillStyle=g}else c.fillStyle=T.bg;c.fillRect(0,0,W,H)}
  if(photo){var s=Math.max(W/SH.photo.width,H/SH.photo.height),pw=SH.photo.width*s,ph=SH.photo.height*s;c.drawImage(SH.photo,(W-pw)/2,(H-ph)/2,pw,ph);
    c.fillStyle="rgba(0,0,0,"+(o.dim/100)+")";c.fillRect(0,0,W,H)}
  // รายการบล็อก
  var nst=o.stats.length,rows=Math.ceil(nst/3),blocks=[],hasSub=(o.dateOn&&o.date)||o.sub;
  if(o.tpl==="route"){blocks=[{k:"route",w:6},{k:"title",w:1},{k:"sub",w:.55}]}
  else{
    if(o.route)blocks.push({k:"route",w:o.tpl==="poster"?3.2:2.2});
    if(o.title)blocks.push({k:"title",w:1});
    if(hasSub)blocks.push({k:"sub",w:.55});
    if(rows)blocks.push({k:"stats",w:1.25*rows});
    if(o.chart&&D.hasEle)blocks.push({k:"chart",w:1.5});
    if(o.chars)blocks.push({k:"chars",w:1.8});
  }
  if(o.foot)blocks.push({k:"foot",w:.55});
  var sum=blocks.reduce(function(a,b){return a+b.w},0)||1,avail=H-m*2,usable=o.tpl==="overlay"?avail*.62:avail,y=o.tpl==="overlay"?H-m-usable:m,R={};
  blocks.forEach(function(b){var h=usable*b.w/sum;R[b.k]={x:m,y:y,w:W-m*2,h:h};y+=h});
  if(R.stats&&o.tpl!=="route"){var sr=R.stats,rh=sr.h/rows;o.stats.forEach(function(id,i){R["st_"+id]={x:sr.x+(i%3)*sr.w/3,y:sr.y+Math.floor(i/3)*rh,w:sr.w/3,h:rh}});delete R.stats}
  SH.rects={};SH.order=[];
  var blk=function(k,fn){var r=R[k];if(!r)return;var p=SH.pos[k]||{dx:0,dy:0,s:1};if(k==="route"&&mapBg)p={dx:0,dy:0,s:1};
    var cx=r.x+r.w/2,cy=r.y+r.h/2;c.save();c.translate(cx+p.dx*W,cy+p.dy*H);c.scale(p.s,p.s);c.translate(-cx,-cy);fn(r);c.restore();
    var w=r.w*p.s,h=r.h*p.s;SH.rects[k]={x:cx+p.dx*W-w/2,y:cy+p.dy*H-h/2,w:w,h:h};SH.order.push(k)};
  // เส้นทาง + พื้นหลังแผนที่
  var pj=null;
  if(D.line.length>1&&(R.route||mapBg)){
    var box=R.route||{x:m,y:m,w:W-m*2,h:H*.4},u0=1,u1=0,v0=1,v1=0;
    D.line.forEach(function(q){if(!q)return;var u=(q[1]+180)/360,v=merc(q[0]);if(u<u0)u0=u;if(u>u1)u1=u;if(v<v0)v0=v;if(v>v1)v1=v});
    var du=Math.max(u1-u0,1e-6),dv=Math.max(v1-v0,1e-6),pd=.06,k=Math.min(box.w*(1-pd*2)/du,box.h*(1-pd*2)/dv),cu=(u0+u1)/2,cvv=(v0+v1)/2,cx=box.x+box.w/2,cy=box.y+box.h/2;
    pj={f:function(q){return [cx+((q[1]+180)/360-cu)*k,cy+(merc(q[0])-cvv)*k]}};
    if(mapBg){
      var z=clamp(Math.floor(Math.log(k/256)/Math.LN2),3,17),n=Math.pow(2,z);
      var tx0=Math.floor((cu-cx/k)*n),tx1=Math.floor((cu+(W-cx)/k)*n),ty0=Math.max(0,Math.floor((cvv-cy/k)*n)),ty1=Math.min(n-1,Math.floor((cvv+(H-cy)/k)*n));
      if((tx1-tx0+1)*(ty1-ty0+1)<=80){var ts=k/n;
        for(var ty=ty0;ty<=ty1;ty++)for(var tx=tx0;tx<=tx1;tx++){var im=getTile(z,((tx%n)+n)%n,ty);
          if(im.complete&&im.naturalWidth)c.drawImage(im,cx+(tx/n-cu)*k,cy+(ty/n-cvv)*k,ts+1,ts+1);else pend.n++}}
      var gr=c.createLinearGradient(0,0,0,H);gr.addColorStop(0,"rgba(0,0,0,.35)");gr.addColorStop(.5,"rgba(0,0,0,.2)");gr.addColorStop(1,"rgba(0,0,0,.6)");c.fillStyle=gr;c.fillRect(0,0,W,H)}
  }
  var shadow=function(on){c.shadowColor=on?"rgba(0,0,0,.55)":"transparent";c.shadowBlur=on?U*.012:0},sh=over;
  c.textBaseline="alphabetic";
  if(R.route&&pj)blk("route",function(){
    var path=function(){c.beginPath();var pen=false;D.line.forEach(function(q){if(!q){pen=false;return}var p=pj.f(q);pen?c.lineTo(p[0],p[1]):c.moveTo(p[0],p[1]);pen=true})};
    c.lineJoin="round";c.lineCap="round";var lw=U*o.lw/1000;
    path();c.strokeStyle=over?"rgba(0,0,0,.45)":(T.dark?"#ffffff":"#ffffff");c.lineWidth=lw*1.65;c.stroke();
    path();c.strokeStyle=lineCol;c.lineWidth=lw;c.stroke();
    if(o.cps&&route&&!route.ghost)cps.forEach(function(cp){var ix=idxAt(Math.min(cp.km,route.total/1000)),p=pj.f([route.lat[ix],route.lon[ix]]);c.beginPath();c.arc(p[0],p[1],U*.012,0,6.283);c.fillStyle="#fff";c.fill();c.lineWidth=U*.004;c.strokeStyle=lineCol;c.stroke()});
    var s0=D.line.filter(Boolean)[0];if(s0){var sp=pj.f(s0);c.beginPath();c.arc(sp[0],sp[1],U*.016,0,6.283);c.fillStyle="#d9480f";c.fill();c.lineWidth=U*.004;c.strokeStyle="#fff";c.stroke()}});
  var txtL=function(str,x,yy,size,weight,col){c.font=weight+" "+size+"px "+font;c.fillStyle=col;c.fillText(str,x,yy)};
  blk("title",function(r){if(!o.title)return;shadow(sh);c.textAlign="left";var ts=U*.072,y2=r.y+ts*.95;c.font="700 "+ts+"px "+font;c.fillStyle=ink;
    var words=o.title.split(/\s+/),lines=[],cur="";words.forEach(function(w){var t=cur?cur+" "+w:w;if(c.measureText(t).width>r.w&&cur){lines.push(cur);cur=w}else cur=t});if(cur)lines.push(cur);
    lines.slice(0,2).forEach(function(l,i){c.fillText(l,r.x,y2+i*ts*1.1)});shadow(false)});
  blk("sub",function(r){var parts=[];if(o.dateOn&&o.date)parts.push(o.date);if(o.sub)parts.push(o.sub);if(!parts.length)return;shadow(sh);c.textAlign="left";txtL(parts.join(" · "),r.x,r.y+U*.04,U*.036,"500",sub);shadow(false)});
  // ตัวเลข: แต่ละค่าเป็นบล็อกลากได้
  var val={dist:function(){return [(D.dist/1000).toFixed(1),"กม."]},gain:function(){return [Math.round(D.gain).toLocaleString("en-US"),"ม."]},loss:function(){return [Math.round(D.loss).toLocaleString("en-US"),"ม."]},
    max:function(){return [Math.round(D.max).toLocaleString("en-US"),"ม."]},min:function(){return [Math.round(D.min).toLocaleString("en-US"),"ม."]},time:function(){return [shFmtT(D.time),""]},
    pace:function(){return [shFmtPace(D.pace),"/กม."]},speed:function(){return [((D.dist/1000)/(D.time/3.6e6)).toFixed(1),"กม./ชม."]},keff:function(){var q=diffCalc(route,dPace(),dFat());return [q.keff.toFixed(0),""]},diff:function(){var q=diffCalc(route,dPace(),dFat());return [q.level,""]}};
  var lab={};SHST.forEach(function(s){lab[s[0]]=s[1]});
  if(o.tpl!=="route")o.stats.forEach(function(id){blk("st_"+id,function(r){shadow(sh);var vs=U*.075,v=val[id]();c.textAlign="left";c.font="700 "+vs+"px "+font;var w0=c.measureText(v[0]).width+(v[1]?c.measureText(" "+v[1]).width*.42:0);if(w0>r.w-U*.02)vs=vs*(r.w-U*.02)/w0;c.font="700 "+vs+"px "+font;c.fillStyle=ink;c.fillText(v[0],r.x,r.y+vs);var vw=c.measureText(v[0]).width;
      if(v[1]){c.font="600 "+vs*.42+"px "+font;c.fillStyle=sub;c.fillText(" "+v[1],r.x+vw,r.y+vs)}
      c.font="500 "+U*.032+"px "+font;c.fillStyle=sub;c.fillText(lab[id],r.x,r.y+vs+U*.045);shadow(false)})});
  blk("chart",function(cr){if(D.series.length<3)return;var mn=1e9,mx=-1e9,tot=D.series[D.series.length-1].d||1;D.series.forEach(function(s){if(s.e<mn)mn=s.e;if(s.e>mx)mx=s.e});var rg=Math.max(mx-mn,10);
    var X=function(d){return cr.x+d/tot*cr.w},Y=function(e){return cr.y+cr.h*.9-(e-mn)/rg*cr.h*.8};
    c.beginPath();c.moveTo(X(0),cr.y+cr.h*.95);D.series.forEach(function(s){c.lineTo(X(s.d),Y(s.e))});c.lineTo(X(tot),cr.y+cr.h*.95);c.closePath();c.fillStyle=over?"rgba(255,255,255,.22)":T.fill;c.fill();
    c.beginPath();D.series.forEach(function(s,i){i?c.lineTo(X(s.d),Y(s.e)):c.moveTo(X(s.d),Y(s.e))});c.lineJoin="round";c.strokeStyle=lineCol;c.lineWidth=U*.006;c.stroke()});
  blk("chars",function(chr){var ch=chars;if(!ch.length)return;var n2=ch.length,px2=Math.min(chr.h*.62,U*.2,(chr.w/n2)*.9/.75),gap=Math.min(chr.w/n2,px2*1.05),x0=chr.x+chr.w/2-gap*(n2-1)/2,by=chr.y+chr.h*.78;
    ch.forEach(function(q,i){var cx2=x0+i*gap;c.beginPath();c.ellipse(cx2,by+2,px2*.28,px2*.08,0,0,6.283);c.fillStyle=q.color||T.acc;c.globalAlpha=.9;c.fill();c.globalAlpha=1;
      drawSprite(c,q.av,cx2,by+px2*.04,px2);
      if(q.name){shadow(sh);c.textAlign="center";c.font="600 "+Math.min(U*.032,px2*.28)+"px "+font;c.fillStyle=ink;c.fillText(q.name,cx2,by+px2*.28);shadow(false)}})});
  blk("foot",function(r){shadow(sh);c.textAlign="center";c.font="600 "+U*.03+"px "+font;c.fillStyle=sub;c.fillText("Trail Cutoff Clock",W/2,r.y+r.h*.6);shadow(false)});
  if(ui&&SH.rects[SH.sel]){var q=SH.rects[SH.sel];c.save();c.setLineDash([14,10]);c.lineWidth=4;c.strokeStyle="#00a3ff";c.strokeRect(q.x,q.y,q.w,q.h);c.restore()}
}
function shRender(){
  var o=shOpts(),src=SH.src.filter(function(s){return s.k===$("shSrc").value})[0]||SH.src[0];if(!src)return;
  SH.cur=src;
  if(SH.dk!==src.k){SH.data=shCompute(src);SH.dk=src.k;
    var D=SH.data,av={dist:true,gain:D.hasEle,loss:D.hasEle,max:D.hasEle,min:D.hasEle,time:D.time!=null,pace:D.pace!=null,speed:D.time!=null,keff:!!(route&&!route.ghost),diff:!!(route&&!route.ghost)};
    Array.prototype.forEach.call(document.querySelectorAll("[data-st]"),function(e){var k=e.getAttribute("data-st");e.disabled=!av[k];if(!av[k])e.checked=false});
    var dc=$("shChart");if(!D.hasEle){dc.checked=false;dc.disabled=true}else dc.disabled=false;
    $("shAv").value=SH.avOv[shMyKey(src)]==null?"":String(SH.avOv[shMyKey(src)]);$("shName").value=SH.nmOv[shMyKey(src)]!=null?SH.nmOv[shMyKey(src)]:src.name}
  o=shOpts();
  var all=shChars(src),pick=o.grp?all:(all.filter(function(x){return x.sel}).length?all.filter(function(x){return x.sel}).slice(0,1):all.slice(0,1)),pend={n:0};
  shDraw($("shCv"),o,SH.data,pick,pend,true);
  $("shCv").classList.toggle("chk",o.bg==="none");
  $("shCbgw").hidden=o.theme!=="custom";
  var ss=$("shSel"),cur=ss.value;ss.textContent="";SH.order.forEach(function(k){var op=document.createElement("option");op.value=k;op.textContent=SHNAME[k]||k;ss.appendChild(op)});
  if(SH.order.indexOf(SH.sel)<0)SH.sel=SH.order[0]||"route";ss.value=SH.sel;$("shScale").value=Math.round(((SH.pos[SH.sel]||{s:1}).s)*100);
  clearTimeout(SH.tmr);if(pend.n>0&&(o.bg==="road"||o.bg==="sat")){SH.tmr=setTimeout(shRender,900)}}
function shMyKey(src){return src.kind==="rp"?src.k:(src.kind==="gpx"?"me":src.k)}
function shLater(){if(SH.raf)return;SH.raf=requestAnimationFrame(function(){SH.raf=0;shRender()})}
function shOpen(){
  SH.src=shSources();SH.dk=null;
  if(!SH.src.length){var m=$("gpxMsg");m.className="msg err";m.textContent="ยังไม่มีข้อมูลให้สร้างภาพ (เปิด GPS เดินสักพัก หรือโหลด GPX)";if(RP.open){var rm=$("rpMsg");rm.className="msg err";rm.textContent="ยังไม่มีข้อมูลให้สร้างภาพ"}return}
  var sel=$("shSrc");sel.textContent="";SH.src.forEach(function(s){var op=document.createElement("option");op.value=s.k;op.textContent=s.label;sel.appendChild(op)});
  if(!$("shTitle").value)$("shTitle").value=(route&&!route.ghost&&route.name)?route.name:"วิ่งเทรล";
  var d0=SH.src[0].kind==="rp"&&SH.src[0].pts[0]?SH.src[0].pts[0][0]:Date.now();
  if(!$("shDate").value)$("shDate").value=new Date(d0).toLocaleDateString("th-TH",{day:"numeric",month:"long",year:"numeric"});
  var av=$("shAv");if(!av.options.length){var o0=document.createElement("option");o0.value="";o0.textContent="ตามเดิม";av.appendChild(o0);SPR.forEach(function(s,i){var op=document.createElement("option");op.value=String(i);op.textContent=s.n;av.appendChild(op)});var oc=document.createElement("option");oc.value="custom";oc.textContent="ของฉัน (อัปโหลดรูป)";av.appendChild(oc)}
  $("shGrp").checked=shChars(SH.src[0]).length>1;
  $("shFull").hidden=false;shRender()}
function shClose(){$("shFull").hidden=true;clearTimeout(SH.tmr)}
function shBlob(){return new Promise(function(res,rej){try{var o=shOpts(),src=SH.cur,all=shChars(src),pick=o.grp?all:(all.filter(function(x){return x.sel}).length?all.filter(function(x){return x.sel}).slice(0,1):all.slice(0,1)),cv=document.createElement("canvas");
  shDraw(cv,o,SH.data,pick,{n:0},false);cv.toBlob(function(b){b?res(b):rej(new Error("toBlob"))},"image/png")}catch(e){rej(e)}})}
function shFail(e){var m=$("shMsg");m.className="msg err";m.textContent=(e&&e.name==="SecurityError")?"แหล่งภาพแผนที่ไม่อนุญาตให้บันทึกภาพ (CORS) ลองพื้นหลังสีทึบ โปร่งใส หรือรูปถ่าย":"บันทึกภาพไม่สำเร็จ"}
$("shBtn").onclick=shOpen;$("rpShare").onclick=shOpen;$("shClose").onclick=shClose;
Array.prototype.forEach.call(document.querySelectorAll("#shFull select,#shFull input"),function(el){if(el.id==="shPhoto"||el.id==="shScale")return;el.addEventListener("input",shLater);el.addEventListener("change",shLater)});
$("shSrc").addEventListener("change",function(){SH.dk=null;shRender()});
$("shAv").addEventListener("change",function(){var k=shMyKey(SH.cur),v=$("shAv").value;if(v==="")delete SH.avOv[k];else SH.avOv[k]=v==="custom"?"custom":(+v);
  if(SH.cur.kind==="rp"&&SH.cur.ref&&v!==""&&v!=="custom")SH.cur.ref.av=+v;shRender()});
$("shName").addEventListener("input",function(){var k=shMyKey(SH.cur);SH.nmOv[k]=$("shName").value;shLater()});
$("shPhoto").addEventListener("change",function(e){var f=e.target.files&&e.target.files[0];if(!f)return;var im=new Image();im.onload=function(){SH.photo=im;$("shBg").value="photo";shRender()};im.onerror=function(){$("shMsg").className="msg err";$("shMsg").textContent="อ่านรูปไม่ได้"};im.src=URL.createObjectURL(f);e.target.value=""});
$("shSel").addEventListener("change",function(){SH.sel=$("shSel").value;shRender()});
$("shScale").addEventListener("input",function(){var p=SH.pos[SH.sel]||(SH.pos[SH.sel]={dx:0,dy:0,s:1});p.s=clamp(+$("shScale").value/100,.3,3);shLater()});
$("shResetOne").onclick=function(){delete SH.pos[SH.sel];shRender()};$("shResetAll").onclick=function(){SH.pos={};shRender()};
["shTpl","shAsp"].forEach(function(id){$(id).addEventListener("change",function(){SH.pos={}})});
// ลากบนภาพ
(function(){var cv=$("shCv");
  function pt(e){var r=cv.getBoundingClientRect();return [(e.clientX-r.left)*cv.width/r.width,(e.clientY-r.top)*cv.height/r.height]}
  cv.addEventListener("pointerdown",function(e){var p=pt(e),hit=null;for(var i=SH.order.length-1;i>=0;i--){var q=SH.rects[SH.order[i]];if(q&&p[0]>=q.x&&p[0]<=q.x+q.w&&p[1]>=q.y&&p[1]<=q.y+q.h){hit=SH.order[i];break}}
    if(!hit)return;SH.sel=hit;var ps=SH.pos[hit]||(SH.pos[hit]={dx:0,dy:0,s:1});SH.drag={k:hit,x:p[0],y:p[1],dx:ps.dx,dy:ps.dy};try{cv.setPointerCapture(e.pointerId)}catch(er){}e.preventDefault();shLater()});
  cv.addEventListener("pointermove",function(e){if(!SH.drag)return;var p=pt(e),ps=SH.pos[SH.drag.k];ps.dx=SH.drag.dx+(p[0]-SH.drag.x)/cv.width;ps.dy=SH.drag.dy+(p[1]-SH.drag.y)/cv.height;shLater()});
  var end=function(){SH.drag=null};cv.addEventListener("pointerup",end);cv.addEventListener("pointercancel",end);
  cv.addEventListener("wheel",function(e){var ps=SH.pos[SH.sel]||(SH.pos[SH.sel]={dx:0,dy:0,s:1});ps.s=clamp(ps.s*(e.deltaY<0?1.06:.94),.3,3);e.preventDefault();shLater()},{passive:false})})();
$("shSave").onclick=function(){shBlob().then(function(b){var a=document.createElement("a");a.href=URL.createObjectURL(b);a.download="trail-summary.png";document.body.appendChild(a);a.click();setTimeout(function(){URL.revokeObjectURL(a.href);a.remove()},4000);
  var m=$("shMsg");m.className="msg";m.textContent="บันทึกภาพแล้ว (trail-summary.png) ดูในโฟลเดอร์ดาวน์โหลด"}).catch(shFail)};
$("shShare").onclick=function(){shBlob().then(function(b){var f=new File([b],"trail-summary.png",{type:"image/png"});
  if(navigator.canShare&&navigator.canShare({files:[f]}))return navigator.share({files:[f],title:"สรุปการวิ่ง"});
  var m=$("shMsg");m.className="msg err";m.textContent="เครื่องนี้แชร์ไฟล์ตรงไม่ได้ ใช้ปุ่มบันทึก PNG แทน"}).catch(function(e){if(e&&e.name==="AbortError")return;shFail(e)})};

$("gHistDel").onclick=function(){
  if(!grp.on||S.gView)return;
  if(!confirm("ลบประวัติเส้นทางของทั้งกลุ่ม "+grp.room+" ? ทุกคนจะดูย้อนหลังไม่ได้อีก"))return;
  fetchT(fbBase()+"/tracks/"+grp.room+".json",{method:"DELETE"},10000).then(function(r){
    var m=$("gMsg");if(r.ok){HQ.pts=[];HQ.last=null;HQ.metaKey="";hqSave();m.className="msg";m.textContent="ลบประวัติของกลุ่มแล้ว"}else{m.className="msg err";m.textContent="ลบไม่ได้ (HTTP "+r.status+")"}})
   .catch(function(){var m=$("gMsg");m.className="msg err";m.textContent="ลบไม่ได้ (ไม่มีสัญญาณ)"})};

$("gJoin").onclick=joinGroup;$("gLeave").onclick=leaveGroup;
$("gNew").onclick=function(){var a="ABCDEFGHJKLMNPQRSTUVWXYZ23456789",s="";for(var i=0;i<6;i++)s+=a.charAt(Math.floor(Math.random()*a.length));$("gRoom").value=s};
$("gView").onchange=function(e){S.gView=e.target.checked;save();
  if(grp.on){if(S.gView){gDelMine(grp.room)}else restoreOwn();grp.routeKey="";grp.routeTried=0;gLoop()}
  renderGroup();drawAll()};
$("gCopyV").onclick=function(){var room=($("gRoom").value||grp.room||"").trim().toUpperCase().replace(/[^A-Z0-9]/g,"");
  if(!roomOk(room)){$("gMsg").className="msg err";$("gMsg").textContent="สร้างหรือใส่รหัสกลุ่มก่อน";return}
  copyText(location.href.split("#")[0]+"#g="+room+"&v=1",$("gCopyV"),"คัดลอกลิงก์ผู้ชม")};
function pickAv(i){S.gAv=i;save();buildPicker();grp.lastFix=0;grp.lastTry=0;if(grp.on)gCycle();renderGroup();drawAll()}
/* รูปถ่าย -> พิกเซล 16x16 (ประมวลผลในเครื่อง ไม่อัปโหลดรูปจริง) */
function medianCut(cols,K){
  var boxes=[cols.slice()];
  while(boxes.length<K){
    var bi=-1,bs=0,ch=0;
    boxes.forEach(function(b,i){if(b.length<2)return;for(var k=0;k<3;k++){var lo=255,hi=0;b.forEach(function(p){if(p[k]<lo)lo=p[k];if(p[k]>hi)hi=p[k]});var sp=(hi-lo)*Math.sqrt(b.length);if(sp>bs){bs=sp;bi=i;ch=k}}});
    if(bi<0)break;var b=boxes[bi];b.sort(function(a,c){return a[ch]-c[ch]});var mid=b.length>>1;boxes.splice(bi,1,b.slice(0,mid),b.slice(mid));
  }
  return boxes.filter(function(b){return b.length}).map(function(b){var r=0,g=0,bl=0;b.forEach(function(p){r+=p[0];g+=p[1];bl+=p[2]});return [Math.round(r/b.length),Math.round(g/b.length),Math.round(bl/b.length)]});
}
function photoToCu(img,rmBg,K){K=K||23;
  var W=32,H=48,WW=192,WH=288,wc=document.createElement("canvas");wc.width=WW;wc.height=WH;var g=wc.getContext("2d");g.imageSmoothingQuality="high";
  g.fillStyle="#fff";g.fillRect(0,0,WW,WH);
  var sc,dw,dh;
  if(rmBg){sc=Math.min(WW/img.width,WH/img.height);dw=img.width*sc;dh=img.height*sc;g.drawImage(img,(WW-dw)/2,(WH-dh)/2,dw,dh)}
  else{sc=Math.max(WW/img.width,WH/img.height);dw=img.width*sc;dh=img.height*sc;g.drawImage(img,(WW-dw)/2,(WH-dh)*0.2,dw,dh)}
  var d=g.getImageData(0,0,WW,WH).data,n=WW*WH,px=new Array(n),i,x,y,k;
  for(i=0;i<n;i++){var r=d[i*4],gg=d[i*4+1],b=d[i*4+2],m=(r+gg+b)/3;
    r=clamp(m+(r-m)*1.25,0,255);gg=clamp(m+(gg-m)*1.25,0,255);b=clamp(m+(b-m)*1.25,0,255);
    r=clamp((r-128)*1.1+128,0,255);gg=clamp((gg-128)*1.1+128,0,255);b=clamp((b-128)*1.1+128,0,255);px[i]=[r,gg,b]}
  var dist=function(a,b){return Math.sqrt((a[0]-b[0])*(a[0]-b[0])+(a[1]-b[1])*(a[1]-b[1])+(a[2]-b[2])*(a[2]-b[2]))};
  var op=new Uint8Array(n);
  if(rmBg){
    var bg=[0,0,0],cs=[0,WW-1,WW*(WH-1),n-1];cs.forEach(function(c){bg[0]+=d[c*4]/4;bg[1]+=d[c*4+1]/4;bg[2]+=d[c*4+2]/4});
    var raw=function(c){return [d[c*4],d[c*4+1],d[c*4+2]]};
    for(i=0;i<n;i++)op[i]=1;var q=[];
    for(i=0;i<WW;i++){q.push(i,WW*(WH-1)+i)}for(i=0;i<WH;i++){q.push(i*WW,i*WW+WW-1)}
    while(q.length){k=q.pop();if(!op[k])continue;if(dist(raw(k),bg)>64)continue;op[k]=0;x=k%WW;y=(k-x)/WW;
      if(x>0)q.push(k-1);if(x<WW-1)q.push(k+1);if(y>0)q.push(k-WW);if(y<WH-1)q.push(k+WW)}
  }else{for(y=0;y<WH;y++)for(x=0;x<WW;x++){var ex=(x-(WW-1)/2)/(WW/2),ey=(y-(WH-1)/2)/(WH/2);op[y*WW+x]=ex*ex+ey*ey<=1?1:0}}
  // เก็บเฉพาะก้อนใหญ่ (ตัดข้อความ/ขอบจอ/สิ่งเล็กๆ รอบตัว)
  var lab=new Int32Array(n),sizes=[0],nl=0,stk=[];
  for(i=0;i<n;i++){if(!op[i]||lab[i])continue;nl++;lab[i]=nl;stk.push(i);var sz=0;
    while(stk.length){k=stk.pop();sz++;x=k%WW;y=(k-x)/WW;
      if(x>0&&op[k-1]&&!lab[k-1]){lab[k-1]=nl;stk.push(k-1)}if(x<WW-1&&op[k+1]&&!lab[k+1]){lab[k+1]=nl;stk.push(k+1)}
      if(y>0&&op[k-WW]&&!lab[k-WW]){lab[k-WW]=nl;stk.push(k-WW)}if(y<WH-1&&op[k+WW]&&!lab[k+WW]){lab[k+WW]=nl;stk.push(k+WW)}}
    sizes.push(sz)}
  var big=Math.max.apply(null,sizes.concat([1]));
  for(i=0;i<n;i++)if(op[i]&&sizes[lab[i]]<big*0.12)op[i]=0;
  var x0=WW,x1=-1,y0=WH,y1=-1;
  for(y=0;y<WH;y++)for(x=0;x<WW;x++)if(op[y*WW+x]){if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y}
  if(x1<0)throw new Error("empty");
  var bw=x1-x0+1,bh=y1-y0+1,s2=Math.min((W-2)/bw,(H-2)/bh),tw=Math.max(1,Math.round(bw*s2)),th=Math.max(1,Math.round(bh*s2)),
      ox=1+((W-2-tw)>>1),oy=rmBg?(H-1-th):(1+((H-2-th)>>1));
  var tp=new Array(W*H),to=new Uint8Array(W*H);
  for(var ty=0;ty<th;ty++)for(var tx=0;tx<tw;tx++){
    var sx0=x0+tx/s2,sx1=x0+(tx+1)/s2,sy0=y0+ty/s2,sy1=y0+(ty+1)/s2,r2=0,g2=0,b2=0,c2=0,tot=0;
    for(y=Math.floor(sy0);y<Math.ceil(sy1);y++)for(x=Math.floor(sx0);x<Math.ceil(sx1);x++){
      if(x<0||y<0||x>=WW||y>=WH)continue;tot++;var ix=y*WW+x;if(!op[ix])continue;c2++;r2+=px[ix][0];g2+=px[ix][1];b2+=px[ix][2]}
    if(tot&&c2/tot>=0.5){var o=(oy+ty)*W+ox+tx;to[o]=1;tp[o]=[r2/c2,g2/c2,b2/c2]}}
  // ลบจุดโดดเดี่ยว
  for(y=0;y<H;y++)for(x=0;x<W;x++){var o2=y*W+x;if(to[o2]&&!((x>0&&to[o2-1])||(x<W-1&&to[o2+1])||(y>0&&to[o2-W])||(y<H-1&&to[o2+W])))to[o2]=0}
  var cols=[];for(i=0;i<W*H;i++)if(to[i])cols.push(tp[i]);
  if(cols.length<30)throw new Error("empty");
  var pal=medianCut(cols,K).map(function(p){return [Math.round(p[0]),Math.round(p[1]),Math.round(p[2])]}),idx=new Array(W*H);
  for(i=0;i<W*H;i++){
    if(to[i]){var bi=0,bd=1e9;pal.forEach(function(p,k2){var dd=dist(p,tp[i]);if(dd<bd){bd=dd;bi=k2}});idx[i]=bi;continue}
    x=i%W;y=(i-x)/W;var nb=(x>0&&to[i-1])||(x<W-1&&to[i+1])||(y>0&&to[i-W])||(y<H-1&&to[i+W]);
    idx[i]=nb?pal.length:-1}
  var all=pal.concat([[27,27,47]]),hex=function(v){return (v<16?"0":"")+v.toString(16)},out=[],run=1,prev=idx[0];
  for(i=1;i<=W*H;i++){if(i<W*H&&idx[i]===prev){run++}else{out.push((prev<0?"z":CHS.charAt(prev))+run);prev=idx[i];run=1}}
  return all.map(function(p){return hex(p[0])+hex(p[1])+hex(p[2])}).join("")+"|"+W+"x"+H+"|"+out.join("");
}
var avImg=null;
function avProcess(){
  var m=$("avMsg");if(!avImg)return;
  try{var cu,ks=[23,16,12,8,6],ki=0;do{cu=photoToCu(avImg,$("avBg").checked,ks[ki++])}while(cu.length>2900&&ki<ks.length);if(cu.length>2900)throw new Error("big");if(!cuDecode(cu))throw new Error("bad");
    S.gCu=cu;S.gAv=CUI;save();buildPicker();grp.lastFix=0;grp.lastTry=0;if(grp.on)gCycle();renderGroup();drawAll();
    m.className="msg";m.textContent="สร้างตัวละครจากรูปแล้ว (รูปจริงไม่ถูกส่งออกจากเครื่อง ส่งเฉพาะภาพพิกเซลเล็กๆ)"}
  catch(e){m.className="msg err";m.textContent="แปลงรูปไม่สำเร็จ ลองรูปที่เห็นหน้าชัดขึ้น หรือลองติ๊ก/เอาติ๊ก ลบพื้นหลัง"}
}
$("avUp").onclick=function(){$("avFile").click()};
$("avFile").addEventListener("change",function(e){
  var f=e.target.files&&e.target.files[0];e.target.value="";if(!f)return;
  var m=$("avMsg");m.className="msg";m.textContent="กำลังแปลงรูป...";
  var url=URL.createObjectURL(f),im=new Image();
  im.onload=function(){URL.revokeObjectURL(url);avImg=im;avProcess()};
  im.onerror=function(){URL.revokeObjectURL(url);m.className="msg err";m.textContent="เปิดรูปนี้ไม่ได้ ลองรูป JPG หรือ PNG"};
  im.src=url});
$("avBg").onchange=function(){if(avImg)avProcess()};
function buildPicker(){
  var box=$("avPick");box.textContent="";
  SPR.forEach(function(d,i){var b=document.createElement("button");b.type="button";b.className="avb";b.setAttribute("aria-pressed",(S.gAv|0)===i);b.setAttribute("aria-label",d.n);
    b.appendChild(spriteCanvas(i,44));var t=document.createElement("span");t.textContent=d.n;b.appendChild(t);
    b.onclick=function(){pickAv(i)};box.appendChild(b)});
  var cc=S.gCu&&cuDecode(S.gCu);
  if(cc){var b2=document.createElement("button");b2.type="button";b2.className="avb";b2.setAttribute("aria-pressed",(S.gAv|0)===CUI);b2.setAttribute("aria-label","รูปของฉัน");
    b2.appendChild(spriteCanvas(cc,44));var t2=document.createElement("span");t2.textContent="รูปของฉัน";b2.appendChild(t2);b2.onclick=function(){pickAv(CUI)};box.appendChild(b2)}
  var pv=$("avPrev");pv.textContent="";pv.appendChild(spriteCanvas(myAv(),56));
  var n=document.createElement("b");n.textContent=$("gName").value.trim()||"ชื่อของคุณ";pv.appendChild(n)}
$("gName").addEventListener("input",function(){var b=$("avPrev").lastChild;if(b)b.textContent=$("gName").value.trim()||"ชื่อของคุณ"});
$("gShare").onchange=function(e){S.gShare=e.target.checked;save();if(grp.on)gStatus()};
$("fbUrl").addEventListener("change",function(){S.fbUrl=$("fbUrl").value.trim();save();renderGroup()});
function copyText(txt,btn,label){
  var done=function(ok){btn.textContent=ok?"คัดลอกแล้ว":"คัดลอกไม่ได้ ลองกดค้างที่ข้อความ";setTimeout(function(){btn.textContent=label},2000)};
  try{navigator.clipboard.writeText(txt).then(function(){done(true)},function(){done(false)})}catch(e){done(false)}
}
$("gCopy").onclick=function(){var room=($("gRoom").value||grp.room||"").trim().toUpperCase().replace(/[^A-Z0-9]/g,"");
  if(!roomOk(room)){$("gMsg").className="msg err";$("gMsg").textContent="สร้างหรือใส่รหัสกลุ่มก่อน";return}
  copyText(location.href.split("#")[0]+"#g="+room,$("gCopy"),"คัดลอกลิงก์เชิญ")};
$("fbRules").value=GRULES;
$("fbCopy").onclick=function(){copyText(GRULES,$("fbCopy"),"คัดลอกกฎ (rules)")};
setInterval(function(){if(grp.on&&!$("p-grp").hidden)renderGroup()},1000);

/* ================= แผนการวิ่ง (Race plan) ================= */
var PL={sel:-1,calc:null,wxStn:0};
function pEl(t,c,x){var e=document.createElement(t);if(c)e.className=c;if(x!=null)e.textContent=x;return e}
function pg(k,d){return S[k]==null||S[k]===""?d:S[k]}
function fmtHM(min){min=Math.round(min);var neg=min<0;min=Math.abs(min);return (neg?"−":"")+Math.floor(min/60)+":"+pad(min%60)}
function parseHM(s){var m=/^\s*(\d{1,3})[:.](\d{1,2})\s*$/.exec(s||"");return m?(+m[1])*60+(+m[2]):null}
function clkOf(min){var t=toMin(planStart)+Math.round(min),d=Math.floor(t/1440),h=((t%1440)+1440)%1440;return {s:pad(Math.floor(h/60))+":"+pad(h%60),d:d,h:Math.floor(h/60)}}
function clkTxt(min){var c=clkOf(min);return c.s+(c.d>0?" +"+c.d:"")}
function shortName(n){var m=/^([A-Za-z]+\d*(?:_[A-Za-z]*\d+)?)\b/.exec(n||"");return m?m[1]:String(n||"").slice(0,8)}
function gainCol(v){return v>=900?"var(--bad)":v>=600?"#e8761a":v>=300?"var(--warn)":""}
function planCalc(){
  if(!route)return null;resolveCps();
  var tot=route.total/1000,P=[],prev=0,i;
  cps.slice().sort(function(a,b){return a.km-b.km}).forEach(function(c){var k=clamp(c.km,0,tot);if(k<0.05)return;P.push({name:c.name,km:k,cut:offsetMs(c)/60000,cp:c})});
  P.forEach(function(p){while(p.cut<prev)p.cut+=1440;prev=p.cut});
  (S.xst||[]).forEach(function(x,xi){var k=clamp(x.km,0,tot);if(k>=0.05)P.push({name:x.name,km:k,cut:null,xi:xi})});
  P.sort(function(a,b){return a.km-b.km});
  var L=[{name:"Start",km:0,cut:null,start:true}].concat(P);
  if(L[L.length-1].km<tot-0.2)L.push({name:"Finish",km:tot,cut:null,fin:true});
  else L[L.length-1].fin=true;
  var man=S.pman||{},sec=[],sumW=0,stops=S.pstops||{};
  L.forEach(function(p){p.key=p.name+"@"+p.km.toFixed(1)});
  var stopDef=+pg("pstop",3),stopOf=function(p){var v=stops[p.key];return v!=null&&v!==""&&isFinite(+v)?Math.max(0,+v):stopDef};
  for(i=1;i<L.length;i++){var a=L[i-1].km,b=L[i].km,r=rangeStats(a,b);
    if(!r)r={a:a,b:b,dist:Math.max(10,(b-a)*1000),gain:0,loss:0,net:0,netG:0,upL:0,upG:0,dnL:0,dnG:0,mu:0,md:0,t:Math.max(1000,(b-a)*dPace()*60000),e0:0,e1:0};
    var key=L[i].key;
    var kmS=r.dist/1000,gpk0=kmS>0?r.gain/kmS:0,dpk0=kmS>0?(r.loss-r.gain)/kmS:0,za0=2;if(gpk0>=70)za0++;if(gpk0>=140)za0++;if(dpk0>=70)za0--;za0=clamp(za0,1,5);
    var zsv=(S.pzs||{})[key],zz=zsv?clamp(+zsv,1,5):za0,zf=clamp(1-0.07*(zz-za0),0.6,1.4);
    sec.push({i:i,from:L[i-1],to:L[i],r:r,w:Math.max(r.t*zf,1),key:key,manual:man[key]!=null,mt:+man[key],stopAfter:i<L.length-1?stopOf(L[i]):0,zauto:za0,zone:zz,zman:!!zsv})}
  var stop=stopDef,totStop=0,wsum=0;sec.forEach(function(s){wsum+=s.w;totStop+=s.stopAfter});
  var tgt=parseHM(S.ptarget),auto=tgt==null;if(auto)tgt=wsum/60000+totStop;
  var fixed=0,fw=0;sec.forEach(function(s){if(s.manual)fixed+=s.mt;else fw+=s.w});
  var rem=tgt-totStop-fixed,acc=0,cumStop=0,wt=+pg("pw",60)+(+pg("pbag",5)),kh=+pg("pkcal",250),mh=+pg("pml",500);
  var fl=S.pfl===""||S.pfl==null?null:+S.pfl,wf=fl==null||!isFinite(fl)?1:clamp(1+0.04*(fl-25),0.8,1.6),cap=+pg("pcap",0),carbSet=S.pcarb!==""&&S.pcarb!=null&&isFinite(+S.pcarb)&&+S.pcarb>0,carbH=carbSet?+S.pcarb:Math.round(kh*0.85/4),naH=+pg("pna",500),gel=+pg("pgel",100);
  var restK=Math.round(1.5*wt),cumDef=0,rep=+pg("prep",0)||0;
  sec.forEach(function(s){s.min=s.manual?s.mt:(fw?Math.max(0,rem)*s.w/fw:0);acc+=s.min;s.race=acc+cumStop;cumStop+=s.stopAfter;
    s.margin=s.to.cut!=null?s.to.cut-s.race:null;var km=s.r.dist/1000;s.keff=km+s.r.gain/100;
    var hrs=(s.min+s.stopAfter)/60;s.hrs=hrs;s.eat=Math.round((carbSet?carbH*4/0.85:kh)*hrs);s.water=Math.round(mh*hrs*wf/50)*50;
    s.burn=Math.round(zoneK(s.zone,wt)*s.min/60+restK*s.stopAfter/60);
    s.aKcal=Math.round(s.burn*((rep>0?rep:40))/100);s.aWater=Math.round(500*clamp(1+0.08*(s.zone-2),0.8,1.4)*wf*hrs/50)*50;s.aNa=Math.round(500*wf*clamp(1+0.05*(s.zone-2),0.85,1.2)*hrs/50)*50;
    if(rep>0)s.eat=Math.round(s.burn*rep/100);
    cumDef+=s.burn-s.eat;s.def=cumDef;s.carb=Math.round(carbH*hrs);s.na=Math.round(naH*hrs/50)*50;s.gels=gel>0?Math.ceil(s.eat/gel):0;s.capWarn=cap>0&&s.water>cap;
    s.pace=km>0?s.min/km:0});
  return {carbH:carbH,L:L,sec:sec,target:tgt,auto:auto,stop:stop,over:rem<0,tot:tot,wf:wf,wt:wt}}
var ZMET=[5,7,9,11,13],ZPCT=[0,81,90,94,100];
function zoneRange(z){var m=S.phr&&S.phr[z-1];if(m)return m;var lt=+pg("plthr",0);if(!(lt>0))return "";
  var lo=Math.round(lt*ZPCT[z-1]/100),hi=z<5?Math.round(lt*ZPCT[z]/100)-1:null;return z===1?"<"+Math.round(lt*ZPCT[1]/100):(hi==null?"≥"+lo:lo+"-"+hi)}
function zoneK(z,wt){var k=S.pzk||[],v=k[z-1];if(v!=null&&v!==""&&isFinite(+v))return +v;
  var s=0,n=0;for(var q=0;q<5;q++){var x=k[q];if(x!=null&&x!==""&&isFinite(+x)&&+x>0){s+=+x/ZMET[q];n++}}
  if(n)return Math.round(s/n*ZMET[z-1]); // เติมโซนที่ว่างตามสัดส่วน METs จากโซนที่กรอกเอง
  return Math.round(ZMET[z-1]*(wt||(+pg("pw",60)+(+pg("pbag",5)))))}
function pTimeStr(min){var m=Math.floor(min),s=Math.round((min-m)*60);return Math.floor(m/60)+":"+pad(m%60)}
function paceStr(p){if(!p)return "-";var m=Math.floor(p),s=Math.round((p-m)*60);if(s===60){m++;s=0}return m+":"+pad(s)}
function renderPlan(){
  var box=$("planBody");if(!box)return;box.textContent="";
  if(!route){box.appendChild(pEl("p","note","โหลดเส้นทาง GPX ก่อน (แท็บตั้งค่า) แล้วค่อยวางแผน"));PL.calc=null;return}
  var C=planCalc();PL.calc=C;
  var ta=fmtHM(C.target).split(":");$("plTH").placeholder=ta[0];$("plTM").placeholder=ta[1];
  if(document.activeElement!==$("plTH")&&document.activeElement!==$("plTM")){var tp=parseHM(S.ptarget);$("plTH").value=tp==null?"":Math.floor(tp/60);$("plTM").value=tp==null?"":tp%60}
  var sum=$("plSum");sum.textContent="";
  var tot=C.sec.reduce(function(a,s){return {d:a.d+s.r.dist,g:a.g+s.r.gain,l:a.l+s.r.loss,k:a.k+s.keff,b:a.b+s.burn,e:a.e+s.eat,w:a.w+s.water}},{d:0,g:0,l:0,k:0,b:0,e:0,w:0});
  [["เวลารวมเป้า",fmtHM(C.target)+(C.auto?" (ประมาณ)":"")],["เพซเฉลี่ย",paceStr(C.target/(C.tot||1))+" /กม."],["ระยะ / ไต่",C.tot.toFixed(1)+" กม. / +"+Math.round(tot.g)+" ม."],["Km-effort",tot.k.toFixed(0)],
   ["ออกตัว → เข้าเส้นชัย",clkOf(0).s+" → "+clkTxt(C.target)],["พลังงานที่เผา (ตามโซน HR)",Math.round(tot.b).toLocaleString()+" kcal"],["กินตามแผน",Math.round(tot.e).toLocaleString()+" kcal"],["ขาดสะสม",Math.round(tot.b-tot.e).toLocaleString()+" kcal"]]
   .forEach(function(x){var c=pEl("div","dcell");c.appendChild(pEl("div","dl",x[0]));c.appendChild(pEl("div","dv mono",x[1]));sum.appendChild(c)});
  if(C.over)box.appendChild(pEl("p","msg err","เวลาที่แก้เองรวมกันเกินเวลาเป้า ช่วงอื่นจึงถูกบีบเหลือ 0 ลองลดเวลาที่แก้เอง หรือเพิ่มเวลาเป้า"));
  // chart
  drawPlanChart();if(PL.full)drawPlanChart($("planChart2"));
  // table
  var wrap=pEl("div","tbl plt"),tb=pEl("table"),hd=pEl("tr");
  ["จุด","กม.","สะสม","KmE","ปิดจุด","ไต่","ลง","เพซ","เวลา","เวลารวม","นาฬิกา","เผื่อ","กิน kcal","น้ำ ml","แก้เอง",""].forEach(function(h){hd.appendChild(pEl("th",null,h))});
  var th=pEl("thead");th.appendChild(hd);tb.appendChild(th);var bd=pEl("tbody");
  var r0=pEl("tr","pl-start");[C.L[0].name,"0","0","","","","","","","0:00",clkOf(0).s,"","","","",""].forEach(function(x,j){r0.appendChild(pEl("td",j?"mono":"pl-name",x))});bd.appendChild(r0);
  C.sec.forEach(function(s,ix){
    var tr=pEl("tr",ix===PL.sel?"sel":""),to=s.to,mg=s.margin;
    var cells=[to.name,(s.r.dist/1000).toFixed(1),to.km.toFixed(1),s.keff.toFixed(0),to.cut!=null?fmtHM(to.cut):"",Math.round(s.r.gain),Math.round(s.r.loss),paceStr(s.pace),null,fmtHM(s.race),clkTxt(s.race),mg!=null?(mg<0?"−":"+")+fmtHM(Math.abs(mg)):"",s.eat,s.water,null,null];
    cells.forEach(function(x,j){var td=pEl("td",j?"mono":"pl-name",x==null?"":x);
      if(j===5&&gainCol(s.r.gain))td.style.color=gainCol(s.r.gain);if(j===6&&gainCol(s.r.loss))td.style.color=gainCol(s.r.loss);
      if(j===11&&mg!=null){td.className+=mg<0?" bad":mg<30?" warn":" ok"}
      if(j===8){if(s.manual){var inp=pEl("input","pin");inp.type="text";inp.inputMode="numeric";inp.value=fmtHM(s.mt);inp.onchange=function(){var v=parseHM(inp.value);if(v==null)return;S.pman=S.pman||{};S.pman[s.key]=v;save();renderPlan()};inp.onclick=function(e){e.stopPropagation()};td.appendChild(inp)}else td.textContent=fmtHM(s.min)}
      if(j===14){var cb=pEl("input");cb.type="checkbox";cb.checked=s.manual;cb.setAttribute("aria-label","แก้เวลาเอง");cb.onclick=function(e){e.stopPropagation()};cb.onchange=function(){S.pman=S.pman||{};if(cb.checked)S.pman[s.key]=Math.round(s.min);else delete S.pman[s.key];save();renderPlan()};td.appendChild(cb)}
      if(j===15&&to.xi!=null){var b1=pEl("button","btn mini","ปิดจุด");b1.onclick=function(e){e.stopPropagation();planSetCut(to.xi)};td.appendChild(b1);var b2=pEl("button","btn mini","✕");b2.setAttribute("aria-label","ลบจุด");b2.onclick=function(e){e.stopPropagation();S.xst.splice(to.xi,1);save();renderPlan()};td.appendChild(b2)}
      tr.appendChild(td)});
    tr.onclick=function(){PL.sel=PL.sel===ix?-1:ix;renderPlan()};bd.appendChild(tr)});
  tb.appendChild(bd);wrap.appendChild(tb);box.appendChild(wrap);
  box.appendChild(pEl("p","note","เวลาแต่ละช่วงแบ่งตามความยาก (ระยะ ความชัน ความล้า) ให้รวมเท่าเวลาเป้า · แตะแถวเพื่อดูรายละเอียดช่วงนั้น · ติ๊ก “แก้เอง” เพื่อกำหนดเวลาช่วงนั้นเอง ช่วงอื่นจะปรับตาม · KmE = กม. + ไต่ ÷ 100 · พลังงาน/น้ำเป็นค่าที่ควรกินตามอัตราต่อชั่วโมงที่ตั้ง"));
  // terrain card
  var tc=$("plTerr");tc.textContent="";
  if(PL.sel>=0&&C.sec[PL.sel]){var s=C.sec[PL.sel],r=s.r,c0=clkOf(s.race-s.min),c1=clkOf(s.race),night=function(h){return h<6||h>=18};
    tc.appendChild(pEl("h3","dh",s.from.name+" ➡ "+s.to.name+" · "+(r.dist/1000).toFixed(2)+" กม."));
    var g=pEl("div","dgrid");
    [["ไต่ / ลง","+"+Math.round(r.gain)+" / −"+Math.round(r.loss)+" ม."],["ชันสุทธิ",sgn(r.netG,1)+"%"],["ทางขึ้น",(r.upL/1000).toFixed(1)+" กม. เฉลี่ย "+r.upG.toFixed(1)+"%"],["ทางลง",(r.dnL/1000).toFixed(1)+" กม. เฉลี่ย −"+r.dnG.toFixed(1)+"%"],
     ["ชันสุดขึ้น / ลง",(r.mu<0.5?"0":sgn(r.mu,0))+"% / "+(r.md>-0.5?"0":sgn(r.md,0))+"%"],["Km-effort",s.keff.toFixed(1)],
     ["ช่วงเวลา",c0.s+" → "+c1.s+(night(c0.h)||night(c1.h)?" 🌙":" ☀️")],["เวลา / เพซ",fmtHM(s.min)+" ชม. · "+paceStr(s.pace)+" /กม."],
     ["กินช่วงนี้",s.eat+" kcal · น้ำ "+s.water+" มล."],["เผาช่วงนี้ (โซน Z"+s.zone+")",s.burn+" kcal"],["คาร์บ / เกลือแร่",s.carb+" ก. / "+s.na+" มก."]]
     .forEach(function(x){var c=pEl("div","dcell");c.appendChild(pEl("div","dl",x[0]));c.appendChild(pEl("div","dv mono",x[1]));g.appendChild(c)});
    tc.appendChild(g)}
  // weather station list
  var ws=$("plWxSel");if(ws){var cur=ws.value;ws.textContent="";C.L.forEach(function(p,i){var o=pEl("option",null,p.name+" ("+p.km.toFixed(1)+" กม.)");o.value=i;ws.appendChild(o)});ws.value=cur&&C.L[cur]?cur:0}
  var ce=$("plCarb");if(ce)ce.placeholder=String(C.carbH);
  renderNut(C);planLive();renderXs();
  planWeather()}
function renderNut(C){
  var box=$("plNut");if(!box)return;box.textContent="";
  var wrap=pEl("div","tbl plt"),tb=pEl("table"),hd=pEl("tr");
  ["ช่วง (ถึงจุด)","โซน","เผา kcal","กิน kcal","ขาด","ขาดสะสม","คาร์บ ก.","เจล","โซเดียม มก.","น้ำ มล.","พัก (นาที)","แนะนำ kcal","ต่าง","แนะนำ น้ำ","ต่าง","แนะนำ Na","ต่าง","บันทึก / Drop bag"].forEach(function(h){hd.appendChild(pEl("th",null,h))});
  var th=pEl("thead");th.appendChild(hd);tb.appendChild(th);var bd=pEl("tbody"),T={b:0,e:0,c:0,g:0,n:0,w:0};
  C.sec.forEach(function(s){var tr=pEl("tr"),d=s.burn-s.eat;T.b+=s.burn;T.e+=s.eat;T.c+=s.carb;T.g+=s.gels;T.n+=s.na;T.w+=s.water;
    tr.appendChild(pEl("td","pl-name",s.to.name));
    var td=pEl("td"),sel=pEl("select","pin");var o0=pEl("option",null,"อัตโนมัติ (Z"+s.zauto+(zoneRange(s.zauto)?" "+zoneRange(s.zauto):"")+")");o0.value="";sel.appendChild(o0);
    for(var z=1;z<=5;z++){var o=pEl("option",null,"Z"+z+(zoneRange(z)?" ("+zoneRange(z)+")":""));o.value=z;sel.appendChild(o)}sel.value=s.zman?String(s.zone):"";sel.setAttribute("aria-label","โซนหัวใจ");
    sel.onchange=function(){S.pzs=S.pzs||{};if(sel.value==="")delete S.pzs[s.key];else S.pzs[s.key]=+sel.value;save();renderPlan()};td.appendChild(sel);tr.appendChild(td);
    [s.burn,s.eat,(d>0?"+":"")+d,Math.round(s.def),s.carb,s.gels,s.na,s.water].forEach(function(x,j){var c=pEl("td","mono",typeof x==="number"?x.toLocaleString("en-US"):x);
      if(j===2&&d>0)c.style.color="var(--bad)";if(j===3&&s.def>4000)c.style.color="var(--bad)";else if(j===3&&s.def>2500)c.style.color="var(--warn)";
      if(j===7&&s.capWarn){c.style.color="var(--bad)";c.style.fontWeight="700";c.title="มากกว่าความจุที่แบกได้"}tr.appendChild(c)});
    var ts=pEl("td"),si=pEl("input","pin");si.type="number";si.min=0;si.max=240;si.placeholder=String(s.to.fin?"":C.stop);si.value=(S.pstops&&S.pstops[s.key]!=null)?S.pstops[s.key]:"";si.disabled=!!s.to.fin;si.setAttribute("aria-label","เวลาพักที่จุดนี้");
    si.onchange=function(){S.pstops=S.pstops||{};if(si.value==="")delete S.pstops[s.key];else S.pstops[s.key]=Math.max(0,+si.value);save();renderPlan()};ts.appendChild(si);tr.appendChild(ts);
    [[s.aKcal,s.eat],[s.aWater,s.water],[s.aNa,s.na]].forEach(function(pr){var df=pr[1]-pr[0];tr.appendChild(pEl("td","mono",pr[0].toLocaleString("en-US")));
      var dc=pEl("td","mono",(df>0?"+":"")+df.toLocaleString("en-US"));if(pr[0]>0&&df<-0.15*pr[0])dc.style.color="var(--bad)";else if(pr[0]>0&&df>0.15*pr[0])dc.style.color="var(--warn)";else dc.style.color="var(--ok)";tr.appendChild(dc)});
    var tn=pEl("td"),ni=pEl("input","pin");ni.type="text";ni.style.width="150px";ni.placeholder="เช่น เสื้อแห้ง ถุงเท้า เจล";ni.value=(S.pnote&&S.pnote[s.key])||"";ni.setAttribute("aria-label","บันทึกที่จุด");
    ni.onchange=function(){S.pnote=S.pnote||{};if(ni.value.trim())S.pnote[s.key]=ni.value.trim().slice(0,120);else delete S.pnote[s.key];save()};tn.appendChild(ni);tr.appendChild(tn);bd.appendChild(tr)});
  var tr=pEl("tr","pl-start");tr.appendChild(pEl("td","pl-name","รวม"));tr.appendChild(pEl("td"));
  [T.b,T.e,T.b-T.e,"",T.c,T.g,T.n,T.w].forEach(function(x){tr.appendChild(pEl("td","mono",typeof x==="number"?Math.round(x).toLocaleString("en-US"):x))});for(var ee=0;ee<8;ee++)tr.appendChild(pEl("td"));bd.appendChild(tr);
  tb.appendChild(bd);wrap.appendChild(tb);box.appendChild(wrap);
  var warn=C.sec.filter(function(s){return s.capWarn});
  if(warn.length)box.appendChild(pEl("p","msg err","น้ำช่วง "+warn.map(function(s){return s.to.name}).join(", ")+" มากกว่าความจุที่แบกได้ ("+pg("pcap",0)+" มล.) ต้องเติมเพิ่มก่อนช่วงนั้น หรือแบกเพิ่ม"));
  var big=C.sec.filter(function(s){return s.def>4000}).length;
  if(big)box.appendChild(pEl("p","msg err","ขาดพลังงานสะสมเกิน ~4,000 kcal ตั้งแต่ช่วง "+C.sec.filter(function(s){return s.def>4000})[0].to.name+" เป็นต้นไป เสี่ยงหมดแรง/ชน ลองเพิ่ม kcal/ชม. ที่กิน หรือลดโซนของช่วงนั้น"));
  box.appendChild(pEl("p","note","ค่าทั้งหมดเป็นการประมาณ: เผา = kcal/ชม. ของโซนที่ตั้ง × เวลาในช่วงนั้น (ตอนพักใช้ ~1.5 METs) · โซนอัตโนมัติ = Z2 +1 เมื่อชัน ≥70 ม./กม. +1 อีกเมื่อ ≥140 และ −1 เมื่อลงชัน · คาร์บ = ก./ชม. ที่ตั้ง × เวลา · เจล = kcal ที่กิน ÷ kcal ต่อซอง · “แนะนำ” = ค่า auto คิดจากที่เผาและโซน: kcal = เผา × 40% (หรือตาม % ที่ตั้ง), น้ำ = 500 มล./ชม. ปรับตามโซนและอุณหภูมิที่รู้สึก, โซเดียม = 500 มก./ชม. ปรับเช่นกัน · “ต่าง” = ค่าในแผน − แนะนำ (แดง = น้อยกว่าแนะนำเกิน 15%, เหลือง = มากกว่า, เขียว = ใกล้เคียง) · ถ้ากรอกคาร์บ ก./ชม. แคลที่กินจะคิดจากคาร์บ (ก. × 4 ÷ 0.85) แทนช่อง kcal/ชม. ส่วน “กิน = % ของที่เผา” ถ้าตั้งไว้จะมาก่อนทั้งสองช่อง · โซเดียมไม่กระทบเวลาแผน · ขาดสะสม = เผา − กิน (ร่างกายสำรองไกลโคเจนได้ราว 2,000 kcal ที่เหลือมาจากไขมัน)"))}
function renderZone(){
  var b=$("plZoneBody");if(!b)return;b.textContent="";var wt=+pg("pw",60)+(+pg("pbag",5));
  for(var z=1;z<=5;z++)(function(z){var tr=pEl("tr");tr.appendChild(pEl("th",null,"Z"+z));
    var t1=pEl("td"),hr=pEl("input","pin");hr.type="text";hr.placeholder=zoneRange(z)||"เช่น 120-135";hr.value=(S.phr&&S.phr[z-1])||"";hr.style.width="92px";hr.setAttribute("aria-label","ช่วงหัวใจ Z"+z);
    hr.onchange=function(){S.phr=S.phr||[];S.phr[z-1]=hr.value.trim().slice(0,12);save();renderPlan()};t1.appendChild(hr);tr.appendChild(t1);
    var t2=pEl("td"),k=pEl("input","pin");k.type="number";k.min=0;k.max=2000;k.step=10;k.placeholder=String(zoneK(z,wt));k.value=(S.pzk&&S.pzk[z-1]!=null&&S.pzk[z-1]!=="")?S.pzk[z-1]:"";k.setAttribute("aria-label","kcal ต่อชั่วโมง Z"+z);
    k.onchange=function(){S.pzk=S.pzk||[];S.pzk[z-1]=k.value===""?"":Math.max(0,+k.value);save();renderPlan()};t2.appendChild(k);tr.appendChild(t2);b.appendChild(tr)})(z)}
function planFeels(){var rd=raceDate(),best=null,key;for(key in WX.cache){var d=WX.cache[key].d;if(d&&d.hourly&&d.hourly.apparent_temperature){best=d;break}}
  if(!best){alert("ยังไม่มีพยากรณ์ในเครื่อง เปิดส่วนพยากรณ์อากาศด้านล่างขณะมีเน็ตก่อน แล้วกดอีกครั้ง");return}
  var h0=rd+"T"+pad(Math.floor(toMin(planStart)/60)),hrs=Math.max(1,Math.ceil((PL.calc?PL.calc.target:600)/60)),ix=-1,i,sum=0,n=0;
  for(i=0;i<best.hourly.time.length;i++){if(best.hourly.time[i].slice(0,13)===h0){ix=i;break}}
  if(ix<0){alert("พยากรณ์ยังไม่ครอบคลุมวันแข่ง");return}
  for(i=ix;i<Math.min(ix+hrs,best.hourly.time.length);i++){sum+=best.hourly.apparent_temperature[i];n++}
  if(!n)return;S.pfl=Math.round(sum/n*10)/10;$("plFl").value=S.pfl;save();renderPlan()}
function clkAbs(min){var ts=startTs+min*60000,d0=new Date(startTs),d1=new Date(ts),dd=Math.round((new Date(d1.getFullYear(),d1.getMonth(),d1.getDate())-new Date(d0.getFullYear(),d0.getMonth(),d0.getDate()))/86400000);return hhmm(ts)+(dd>0?" +"+dd:"")}
function planLive(){
  var box=$("plLive");if(!box)return;var C=PL.calc;box.textContent="";
  if(!C||!route){box.hidden=true;return}box.hidden=false;
  box.appendChild(pEl("h3","dh","สถานะตอนนี้ · ใช้พิกัด GPS ล่าสุดเท่านั้น"));
  if(!gpsFix||gpsFix.ni==null){box.appendChild(pEl("p","note","ยังไม่มีพิกัด GPS ล่าสุด เปิด GPS ที่แท็บแผนที่ สถานะจะคำนวณให้เอง (หน้านี้ไม่ใช้ตำแหน่งจำลอง และไม่ใช้ประวัติเส้นทางที่เดินมา)"));return}
  if(startTs==null){box.appendChild(pEl("p","note","พบ GPS แล้ว แต่ยังไม่ได้กดสตาร์ท ไปที่แท็บ Cutoff แล้วกดสตาร์ทตอนปล่อยตัว จะได้เทียบกับแผนได้"));return}
  var km=gpsFix.ni*route.step/1000,age=(Date.now()-gpsFix.t)/60000,el=(nowMs()-startTs)/60000,pt=0,i;
  for(i=0;i<C.sec.length;i++){var s=C.sec[i];if(km<=s.to.km+1e-6||i===C.sec.length-1){var t0=s.race-s.min,f=s.to.km>s.from.km?clamp((km-s.from.km)/(s.to.km-s.from.km),0,1):1;pt=t0+f*s.min;break}}
  var delta=el-pt,avgP=km>0.3?el/km:null,rest=[];
  C.L.forEach(function(p,ix){if(ix>0&&p.km>km+0.05)rest.push({p:p,race:C.sec[ix-1].race})});
  var etaA=function(r){return el+(r.race-pt)},etaB=function(r){return avgP==null?etaA(r):el+(r.p.km-km)*avgP};
  var g=pEl("div","dgrid"),cell=function(l,v,col){var c=pEl("div","dcell");c.appendChild(pEl("div","dl",l));var d=pEl("div","dv mono",v);if(col)d.style.color=col;c.appendChild(d);g.appendChild(c)};
  cell("ตำแหน่ง",km.toFixed(1)+" / "+C.tot.toFixed(1)+" กม.");cell("เวลาที่ใช้",fmtHM(el)+" ชม.");
  cell("เทียบแผน",(delta>0.5?"ช้ากว่า ":delta<-0.5?"เร็วกว่า ":"ตรงแผน ")+(Math.abs(delta)>0.5?fmtHM(Math.abs(delta)):""),delta>10?"var(--bad)":delta>0.5?"var(--warn)":"var(--ok)");
  cell("เพซเฉลี่ยจริง",avgP?paceStr(avgP)+" /กม.":"-");
  if(rest.length){var nx=rest[0],a=etaA(nx),b=etaB(nx);cell("จุดถัดไป",nx.p.name+" · อีก "+(nx.p.km-km).toFixed(1)+" กม.");
    if(nx.p.cut!=null){cell("เหลือก่อนปิด "+shortName(nx.p.name),fmtHM(nx.p.cut-el),nx.p.cut-el<0?"var(--bad)":"");cell("ต้องเพซ ≤",paceStr((nx.p.cut-el)/(nx.p.km-km))+" /กม.")}}
  box.appendChild(g);
  if(age>2)box.appendChild(pEl("p","note","พิกัดล่าสุดเมื่อ "+Math.round(age)+" นาทีที่แล้ว (สัญญาณอาจหาย)"));
  if(rest.length){
    var wrap=pEl("div","tbl plt"),tb=pEl("table"),hd=pEl("tr");["จุดที่เหลือ","กม.","ปิดจุด","ETA ตามเพซแผน","เผื่อ","ETA ตามความเร็วจริง","เผื่อ"].forEach(function(h){hd.appendChild(pEl("th",null,h))});
    var th=pEl("thead");th.appendChild(hd);tb.appendChild(th);var bd=pEl("tbody"),worst=null;
    rest.forEach(function(r){var tr=pEl("tr"),a=etaA(r),b=etaB(r),cut=r.p.cut,ma=cut!=null?cut-a:null,mb=cut!=null?cut-b:null;
      tr.appendChild(pEl("td","pl-name",r.p.name));tr.appendChild(pEl("td","mono",r.p.km.toFixed(1)));tr.appendChild(pEl("td","mono",cut!=null?clkAbs(cut):""));
      tr.appendChild(pEl("td","mono",clkAbs(a)));var m1=pEl("td","mono",ma!=null?(ma<0?"−":"+")+fmtHM(Math.abs(ma)):"");if(ma!=null)m1.className+=ma<0?" bad":ma<30?" warn":" ok";tr.appendChild(m1);
      tr.appendChild(pEl("td","mono",clkAbs(b)));var m2=pEl("td","mono",mb!=null?(mb<0?"−":"+")+fmtHM(Math.abs(mb)):"");if(mb!=null)m2.className+=mb<0?" bad":mb<30?" warn":" ok";tr.appendChild(m2);
      if(cut!=null){var need=(cut-el)/(r.p.km-km);if(!worst||need<worst.need)worst={need:need,r:r,mb:mb}}
      bd.appendChild(tr)});
    tb.appendChild(bd);wrap.appendChild(tb);box.appendChild(wrap);
    var fin=rest[rest.length-1];
    box.appendChild(pEl("p","note","เข้าเส้นชัย: ตามเพซแผน "+clkAbs(etaA(fin))+" · ตามความเร็วจริง "+clkAbs(etaB(fin))+(fin.p.cut!=null?" (ปิด "+clkAbs(fin.p.cut)+")":"")));
    if(worst&&avgP){var cur=avgP,need=worst.need;
      if(worst.mb<0)box.appendChild(pEl("p","msg err","แผนปรับต่อ: ด้วยความเร็วจริงจะ “ไม่ทัน” "+worst.r.p.name+" ต้องเฉลี่ย ≤ "+paceStr(need)+" /กม. จากตรงนี้ (เร็วขึ้น "+Math.max(0,Math.round((1-need/cur)*100))+"% จากเพซเฉลี่ยตอนนี้ "+paceStr(cur)+") ลดเวลาพักที่จุดและตัดช่วงที่ไม่จำเป็น"));
      else box.appendChild(pEl("p","msg","แผนปรับต่อ: ด้วยความเร็วจริงยังทัน "+worst.r.p.name+" · จุดที่ตึงที่สุดต้องเพซ ≤ "+paceStr(need)+" /กม. (ตอนนี้เฉลี่ย "+paceStr(cur)+") เผื่อไว้ "+fmtHM(worst.mb)))}}
  else box.appendChild(pEl("p","note","ผ่านทุกจุดแล้ว"));
  box.appendChild(pEl("p","note","ความเร็วจริง = เวลาที่ใช้ตั้งแต่ปล่อยตัว ÷ ระยะที่ถึง (ไม่แยกขึ้น/ลง จึงประมาณคร่าว ๆ) · ตามเพซแผน = สมมติว่าจากนี้ไปทำตามแผนเดิมทุกช่วง · อัปเดตทุก 5 วินาที"))}
setInterval(function(){var p=$("p-plan");if(p&&!p.hidden&&PL.calc)planLive()},5000);
/* ---- ลิงก์แผน (ดูอย่างเดียว) ---- */
function b64e(s){return btoa(unescape(encodeURIComponent(s))).replace(/\+/g,"-").replace(/\//g,"_").replace(/=+$/,"")}
function b64d(s){s=s.replace(/-/g,"+").replace(/_/g,"/");while(s.length%4)s+="=";return decodeURIComponent(escape(atob(s)))}
function planLink(){var C=PL.calc;if(!C)return null;
  var o={v:1,n:(route&&route.name||"").slice(0,40),ps:planStart,d:raceDate(),t:Math.round(C.target),tot:+C.tot.toFixed(1),
    st:C.sec.map(function(s){return [s.to.name.slice(0,26),+s.to.km.toFixed(1),Math.round(s.race),s.to.cut!=null?Math.round(s.to.cut):null,s.eat,s.water,s.burn,s.zone,(S.pnote&&S.pnote[s.key])||"",Math.round(s.stopAfter),s.carb,s.na]})};
  return location.href.split("#")[0]+"#p="+b64e(JSON.stringify(o))}
function showPlanView(o){
  var ov=pEl("div","viewplan"),inn=pEl("div","vpin");ov.appendChild(inn);
  inn.appendChild(pEl("h2",null,"แผนวิ่ง "+(o.n||"")));
  var rd=o.d,ps=toMin(o.ps||"00:00"),clk=function(m){var a=ps+m,d=Math.floor(a/1440),h=((a%1440)+1440)%1440,ds=dateAdd(rd,d);return pad(Math.floor(h/60))+":"+pad(h%60)+(d>0?" +"+d:"")+(ds?" ("+ds.slice(8,10)+"/"+ds.slice(5,7)+")":"")};
  inn.appendChild(pEl("p","note","ออกตัว "+o.ps+" น. วันที่ "+rd+" · เวลารวมตามแผน "+fmtHM(o.t)+" ชม. · "+o.tot+" กม. (ดูอย่างเดียว เวลาเป็นค่าประมาณ)"));
  var wrap=pEl("div","tbl"),tb=pEl("table"),hd=pEl("tr");["จุด","กม.","ถึง (แผน)","ปิดจุด","พัก","กิน kcal","น้ำ มล.","โน้ต / Drop bag"].forEach(function(h){hd.appendChild(pEl("th",null,h))});tb.appendChild(hd);
  o.st.forEach(function(x){var tr=pEl("tr");[x[0],x[1],clk(x[2]),x[3]!=null?clk(x[3]):"",x[9]?x[9]+" น.":"",x[4],x[5],x[8]||""].forEach(function(v,j){tr.appendChild(pEl("td",j&&j<7?"mono":null,String(v)))});tb.appendChild(tr)});
  wrap.appendChild(tb);inn.appendChild(wrap);
  var b=pEl("button","btn primary","เปิดแอป");b.onclick=function(){ov.remove();try{history.replaceState(null,"",location.href.split("#")[0])}catch(e){}};inn.appendChild(b);
  document.body.appendChild(ov)}
function planSetCut(xi){var x=S.xst[xi];if(!x)return;var v=prompt("เวลาปิดจุด "+x.name+" (เวลานาฬิกา เช่น 22:00)","");if(v==null)return;
  var m=/^\s*(\d{1,2})[:.](\d{2})\s*$/.exec(v);if(!m||+m[1]>23||+m[2]>59){alert("รูปแบบเวลาไม่ถูกต้อง เช่น 22:00");return}
  cps.push({name:x.name,km:Math.round(x.km*10)/10,time:pad(+m[1])+":"+m[2]});cps.sort(function(a,b){return a.km-b.km});S.xst.splice(xi,1);save();renderCps();renderPlan();drawAll();tick()}
function drawPlanChart(cv0){
  var cv=cv0||$("planChart"),C=PL.calc;if(!cv||!C||!route)return;var wrap=cv.parentNode,full=cv.id==="planChart2",W=Math.max(wrap.clientWidth,C.L.length*(full?84:58)+60);
  if(full)cv.style.height=Math.max(300,wrap.clientHeight-4)+"px";
  cv.style.width=W+"px";var s=setup(cv),c=s.c,H=s.h;W=s.w;c.clearRect(0,0,W,H);
  var Lm=44,Rm=16,T=24,B=126,pw=W-Lm-Rm,tot=route.total,mn=1e9,mx=-1e9,i;
  for(i=0;i<=route.n;i++){var e=route.se[i];if(e<mn)mn=e;if(e>mx)mx=e}
  mn=Math.floor(mn/100)*100;mx=Math.ceil(mx/100)*100;if(mx<=mn)mx=mn+100;
  var X=function(m){return Lm+m/tot*pw},Y=function(e){return T+(1-(e-mn)/(mx-mn))*(H-T-B)},ink=css("--ink"),mut=css("--muted"),acc=css("--accent"),bad=css("--bad"),ok=css("--ok");
  c.fillStyle="rgba(110,180,220,.10)";c.fillRect(Lm,T,pw,H-T-B);
  c.font="11px "+css("--mono");c.textAlign="right";c.fillStyle=mut;c.strokeStyle=css("--line");c.lineWidth=1;
  for(var k=0;k<=4;k++){var ev=mn+(mx-mn)*k/4,yy=Y(ev);c.beginPath();c.moveTo(Lm,yy+.5);c.lineTo(W-Rm,yy+.5);c.stroke();c.fillText(Math.round(ev),Lm-5,yy+4)}
  // selected band
  if(PL.sel>=0&&C.sec[PL.sel]){var sb=C.sec[PL.sel];c.fillStyle=acc;c.globalAlpha=.14;c.fillRect(X(sb.from.km*1000),T,X(sb.to.km*1000)-X(sb.from.km*1000),H-T-B);c.globalAlpha=1}
  // elevation area (สีตามความชัน)
  var cols=Math.floor(pw),bw=pw/cols;
  for(var x=0;x<cols;x++){var idx=clamp(Math.round(x/cols*route.n),0,route.n),top=Y(route.se[idx]);c.globalAlpha=.55;c.fillStyle=gc(route.grade[idx]);c.fillRect(Lm+x*bw,top,bw+.6,H-B-top)}
  c.globalAlpha=1;c.beginPath();for(i=0;i<=route.n;i+=2){var px=X(i*route.step),py=Y(route.se[i]);if(i===0)c.moveTo(px,py);else c.lineTo(px,py)}c.strokeStyle=ink;c.lineWidth=1.6;c.lineJoin="round";c.stroke();
  // stations
  var lastX=-99,row=0;
  C.L.forEach(function(p,ix){var x=X(p.km*1000);
    c.setLineDash([4,4]);c.strokeStyle=acc;c.lineWidth=1.3;c.beginPath();c.moveTo(x,T);c.lineTo(x,H-B);c.stroke();c.setLineDash([]);
    row=(x-lastX<50)?(row+1)%3:0;lastX=x;var y0=H-B+16+row*0;
    c.textAlign="center";c.fillStyle=ink;c.font="600 11px "+css("--font");c.fillText(shortName(p.name),x,H-B+15+row*0);
    c.fillStyle=mut;c.font="10px "+css("--mono");c.fillText(+p.km.toFixed(1)+"km",x,H-B+27);
    var sc=ix>0?C.sec[ix-1]:null,race=sc?sc.race:0;c.fillStyle=mut;c.fillText(clkOf(race).s,x,H-B+39);
    if(p.cut!=null){c.save();c.translate(x-4,H-B-6);c.rotate(-Math.PI/2);c.textAlign="left";c.fillStyle=bad;c.font="600 10px "+css("--mono");c.fillText("CUT "+clkTxt(p.cut),0,0);c.restore()}
  });
  // CAL / Water rows
  c.textAlign="right";c.font="600 10px "+css("--font");c.fillStyle=acc;c.fillText("กิน kcal",Lm-4,H-B+66);c.fillStyle=css("--gps");c.fillText("น้ำ ml",Lm-4,H-B+86);
  c.textAlign="center";c.font="11px "+css("--mono");
  C.sec.forEach(function(sc){var mid=X((sc.from.km+sc.to.km)/2*1000);c.fillStyle=acc;c.fillText(sc.eat,mid,H-B+66);c.fillStyle=css("--gps");c.fillText(sc.water,mid,H-B+86);c.fillStyle=sc.def>4000?css("--bad"):css("--muted");c.fillText(Math.round(sc.def),mid,H-B+106)});
  c.textAlign="right";c.font="600 10px "+css("--font");c.fillStyle=css("--muted");c.fillText("ขาดสะสม",Lm-4,H-B+106);
  // ตำแหน่งเรา
  var rk=runnerKm()*1000;if(rk>0&&rk<=tot){var rx=X(rk);c.strokeStyle=ink;c.lineWidth=2;c.beginPath();c.moveTo(rx,T);c.lineTo(rx,H-B);c.stroke()}
}
/* ---- พยากรณ์อากาศ (Open-Meteo) ---- */
var WX={cache:{}};
function wxIcon(c){return c===0?"☀️":c<=2?"🌤️":c===3?"☁️":c<=48?"🌫️":c<=57?"🌦️":c<=67?"🌧️":c<=77?"❄️":c<=82?"🌧️":c>=95?"⛈️":"🌦️"}
function wxCol(t){return t>=38?"#e5483a":t>=32?"#ee9a2e":t>=27?"#f2e24a":""}
function raceDate(){if(S.pdate)return S.pdate;var d=new Date(nowMs()),y=d.getFullYear(),m=d.getMonth()+1,dd=d.getDate();
  var nm=d.getHours()*60+d.getMinutes();if(toMin(planStart)<nm){var n=new Date(y,m-1,dd+1);y=n.getFullYear();m=n.getMonth()+1;dd=n.getDate()}
  return y+"-"+pad(m)+"-"+pad(dd)}
function planWeather(){
  var out=$("plWx");if(!out)return;var C=PL.calc;if(!C)return;var ix=clamp(+($("plWxSel").value||0),0,C.L.length-1),p=C.L[ix],q=Math.round(p.km*1000/route.step),lat=route.lat[clamp(q,0,route.n)],lon=route.lon[clamp(q,0,route.n)];
  var key=lat.toFixed(2)+","+lon.toFixed(2),ent=WX.cache[key];
  var show=function(d){out.textContent="";var rd=raceDate();
    var mk=function(h,cells){var tr=pEl("tr");tr.appendChild(pEl("th",null,h));cells.forEach(function(x){var td=pEl("td","mono");if(x&&x.t!=null){td.textContent=x.t;if(x.bg){td.style.background=x.bg;td.style.color="#222"}}else td.textContent=x;tr.appendChild(td)});return tr};
    var t1=pEl("table","wx"),days=[],i;var di=d.daily.time.indexOf(rd);if(di<0)di=0;
    for(i=di;i<Math.min(di+5,d.daily.time.length);i++)days.push(i);
    t1.appendChild(mk("วัน",days.map(function(i){var dt=new Date(d.daily.time[i]+"T00:00:00Z");return ["อา","จ","อ","พ","พฤ","ศ","ส"][dt.getUTCDay()]+" "+dt.getUTCDate()})));
    t1.appendChild(mk("",days.map(function(i){return wxIcon(d.daily.weather_code[i])})));
    t1.appendChild(mk("ต่ำสุด",days.map(function(i){return d.daily.temperature_2m_min[i].toFixed(1)+"°"})));
    t1.appendChild(mk("สูงสุด",days.map(function(i){return d.daily.temperature_2m_max[i].toFixed(1)+"°"})));
    t1.appendChild(mk("ฝน %",days.map(function(i){return (d.daily.precipitation_probability_max[i]||0)+"%"})));
    out.appendChild(t1);
    // รายชั่วโมง เริ่มที่เวลาที่คาดว่าจะถึงจุดนี้
    var race=ix>0?C.sec[ix-1].race:0,y=+rd.slice(0,4),mo=+rd.slice(5,7),dd=+rd.slice(8,10),base=Date.UTC(y,mo-1,dd,0,0)+(toMin(planStart)+Math.round(race))*60000;
    var hs=[],k0=-1;for(i=0;i<d.hourly.time.length;i++){if(d.hourly.time[i].slice(0,13)===new Date(base).toISOString().slice(0,13)){k0=i;break}}
    if(k0>=0){for(i=k0;i<Math.min(k0+8,d.hourly.time.length);i++)hs.push(i);
      out.appendChild(pEl("p","note","พยากรณ์รายชั่วโมง ณ "+p.name+" เริ่มเวลาที่คาดว่าจะถึง ("+clkTxt(race)+")"));
      var t2=pEl("table","wx");
      t2.appendChild(mk("เวลา",hs.map(function(i){return d.hourly.time[i].slice(11,16)})));
      t2.appendChild(mk("",hs.map(function(i){return wxIcon(d.hourly.weather_code[i])})));
      t2.appendChild(mk("อุณหภูมิ",hs.map(function(i){return d.hourly.temperature_2m[i].toFixed(1)+"°"})));
      t2.appendChild(mk("รู้สึกเหมือน",hs.map(function(i){var f=d.hourly.apparent_temperature[i];return {t:f.toFixed(1)+"°",bg:wxCol(f)}})));
      t2.appendChild(mk("ฝน %",hs.map(function(i){return (d.hourly.precipitation_probability[i]||0)+"%"})));
      out.appendChild(pEl("div","tbl")).appendChild(t2)}
    else out.appendChild(pEl("p","note","ยังไม่มีพยากรณ์รายชั่วโมงของ "+rd+" (พยากรณ์ล่วงหน้าได้ประมาณ 10 วัน)"));
    out.insertBefore(pEl("div","tbl"),out.firstChild).appendChild(t1)};
  if(ent&&Date.now()-ent.t<1800000){show(ent.d);return}
  out.textContent="กำลังโหลดพยากรณ์…";
  fetch("https://api.open-meteo.com/v1/forecast?latitude="+lat.toFixed(4)+"&longitude="+lon.toFixed(4)+"&hourly=temperature_2m,apparent_temperature,precipitation_probability,weather_code&daily=weather_code,temperature_2m_max,temperature_2m_min,precipitation_probability_max&timezone=auto&forecast_days=14")
   .then(function(r){if(!r.ok)throw 0;return r.json()}).then(function(d){WX.cache[key]={t:Date.now(),d:d};if(PL.calc===C||true)show(d)})
   .catch(function(){out.textContent="โหลดพยากรณ์ไม่ได้ (ต้องมีอินเทอร์เน็ต)"})}
/* ---- แชร์: ภาพ / พิมพ์ PDF / GPX ---- */
function planPng(){
  var C=PL.calc;if(!C)return Promise.resolve(null);var W=1080,rowH=44,cvc=$("planChart"),has=!!(cvc&&cvc.width),sc=has?(W-80)/cvc.width:1,dh=has?Math.round(cvc.height*sc):0,n=C.sec.length;
  var yT=130,yTab1=yT+dh+30,yTab2=yTab1+(n+1)*rowH+90,H=yTab2+(n+2)*rowH+110,cv=document.createElement("canvas");cv.width=W;cv.height=H;var c=cv.getContext("2d");
  var bg=css("--bg")||"#f6f3ec",ink=css("--ink"),mut=css("--muted"),bad=css("--bad"),ok=css("--ok"),fnt=css("--font"),mono=css("--mono");
  c.fillStyle=bg;c.fillRect(0,0,W,H);c.fillStyle=ink;c.font="700 40px "+fnt;c.textAlign="left";c.fillText(route.name||"แผนการวิ่ง",40,64);
  c.font="500 26px "+fnt;c.fillStyle=mut;c.fillText("เป้า "+fmtHM(C.target)+" · ออกตัว "+clkOf(0).s+" · "+C.tot.toFixed(1)+" กม. +"+Math.round(C.sec.reduce(function(a,s){return a+s.r.gain},0))+" ม.",40,104);
  if(has)c.drawImage(cvc,40,yT,W-80,dh);
  // ตารางเวลา
  var y=yTab1,cx=[40,330,440,560,690,820,940],hd=["จุด","กม.","ไต่","เวลา","นาฬิกา","ปิดจุด","เผื่อ"];
  c.font="700 22px "+fnt;c.fillStyle=mut;hd.forEach(function(h,k){c.fillText(h,cx[k],y)});y+=12;
  C.sec.forEach(function(s,ix){y+=rowH;if(ix%2===0){c.fillStyle="rgba(0,0,0,.05)";c.fillRect(30,y-30,W-60,rowH)}
    c.font="600 22px "+fnt;c.fillStyle=ink;c.fillText(s.to.name.slice(0,22),cx[0],y);c.font="22px "+mono;
    c.fillText(s.to.km.toFixed(1),cx[1],y);c.fillText("+"+Math.round(s.r.gain),cx[2],y);c.fillText(fmtHM(s.min),cx[3],y);c.fillText(clkTxt(s.race),cx[4],y);
    if(s.to.cut!=null){c.fillStyle=bad;c.fillText(fmtHM(s.to.cut),cx[5],y);c.fillStyle=s.margin<0?bad:s.margin<30?"#a8731a":ok;c.fillText((s.margin<0?"−":"+")+fmtHM(Math.abs(s.margin)),cx[6],y)}});
  // ตารางพลังงาน/น้ำ/เกลือแร่
  y=yTab2;c.font="700 28px "+fnt;c.fillStyle=ink;c.fillText("พลังงาน · น้ำ · เกลือแร่ รายช่วง",40,y);y+=44;
  var nx=[40,300,360,470,590,700,810,920],nh=["ถึงจุด","โซน","เผา kcal","กิน kcal","ขาดสะสม","คาร์บ ก.","โซเดียม","น้ำ มล."];
  c.font="700 20px "+fnt;c.fillStyle=mut;nh.forEach(function(h,k){c.fillText(h,nx[k],y)});y+=12;
  var T={b:0,e:0,c:0,n:0,w:0};
  C.sec.forEach(function(s,ix){y+=rowH;T.b+=s.burn;T.e+=s.eat;T.c+=s.carb;T.n+=s.na;T.w+=s.water;if(ix%2===0){c.fillStyle="rgba(0,0,0,.05)";c.fillRect(30,y-30,W-60,rowH)}
    c.font="600 21px "+fnt;c.fillStyle=ink;c.fillText(shortName(s.to.name)+" "+s.to.km.toFixed(1),nx[0],y);c.font="21px "+mono;
    var v=["Z"+s.zone,s.burn,s.eat,Math.round(s.def),s.carb,s.na,s.water];
    v.forEach(function(t,k){c.fillStyle=ink;if(k===3)c.fillStyle=s.def>4000?bad:s.def>2500?"#a8731a":ink;if(k===6&&s.capWarn)c.fillStyle=bad;c.fillText(typeof t==="number"?t.toLocaleString("en-US"):t,nx[k+1],y)})});
  y+=rowH+4;c.fillStyle="rgba(0,0,0,.09)";c.fillRect(30,y-30,W-60,rowH);c.font="700 21px "+fnt;c.fillStyle=ink;c.fillText("รวม",nx[0],y);c.font="700 21px "+mono;
  [T.b,T.e,T.b-T.e,T.c,T.n,T.w].forEach(function(t,k){c.fillText(Math.round(t).toLocaleString("en-US"),nx[k+2],y)});
  c.font="500 20px "+fnt;c.fillStyle=mut;c.fillText("Trail Cutoff Clock "+APP_VER+" · เวลาและพลังงานเป็นค่าประมาณ",40,H-28);
  return new Promise(function(res){cv.toBlob(res,"image/png")})}
function saveBlobAs(b,name){var a=document.createElement("a");a.href=URL.createObjectURL(b);a.download=name;document.body.appendChild(a);a.click();setTimeout(function(){URL.revokeObjectURL(a.href);a.remove()},4000)}
function planGpx(){
  var C=PL.calc;if(!C||!route)return null;var esc=function(t){return String(t).replace(/&/g,"&amp;").replace(/</g,"&lt;")},o=['<?xml version="1.0" encoding="UTF-8"?>\n<gpx version="1.1" creator="Trail Cutoff Clock" xmlns="http://www.topografix.com/GPX/1/1">\n'];
  C.L.forEach(function(p,ix){var q=clamp(Math.round(p.km*1000/route.step),0,route.n),race=ix>0?C.sec[ix-1].race:0;
    o.push('<wpt lat="'+route.lat[q].toFixed(6)+'" lon="'+route.lon[q].toFixed(6)+'"><ele>'+Math.round(route.se[q])+'</ele><name>'+esc(p.name)+'</name><desc>กม. '+p.km.toFixed(1)+' · ถึง '+clkTxt(race)+(p.cut!=null?' · ปิด '+clkTxt(p.cut):'')+'</desc></wpt>\n')});
  o.push('<trk><name>'+esc(route.name||"route")+'</name><trkseg>\n');
  for(var i=0;i<=route.n;i+=Math.max(1,Math.round(route.n/3000)))o.push('<trkpt lat="'+route.lat[i].toFixed(6)+'" lon="'+route.lon[i].toFixed(6)+'"><ele>'+Math.round(route.se[i])+'</ele></trkpt>\n');
  o.push('</trkseg></trk></gpx>');return new Blob(o,{type:"application/gpx+xml"})}
var TNT_PRESET={name:"TNT100",start:"09:00",total:102,st:[["A1_R1 Bor Wee",6,null],["A2 Huay Kok Moo",16,null],["A1_R2 Bor Wee",26,"14:30"],["CP1 Bor Wee Peak",32,null],["A1_R3 Bor Wee",37,null],["A3 Natural Science Park",43,"20:00"],["A4 Monastery",54,"22:00"],["A5 Khao Kra Jom",66,null],["A6 Phapok Temple",76,"03:30"],["A7 Baan Huay Nam Khao",89,"08:30"],["CP2 Khao Laem Peak",92,null],["CP3 Phueng tree (COT)",96,"12:30"],["Finish Natural Science Park",102,"14:00"]]};
function planPreset(){
  if(!route){alert("โหลดเส้นทาง GPX ของงานก่อน");return}
  if(!confirm("ใส่จุดบริการและเวลาปิดจุดของ TNT100 (จากตารางที่คุณส่งมา) แทนที่ CP เดิม?\nระยะของแต่ละจุดในตารางปัดเป็นกม. จะปรับสัดส่วนให้พอดีความยาว GPX ถ้า GPX มี waypoint ชื่อตรงกัน แนะนำให้ใช้ปุ่ม waypoint แทน"))return;
  var rw=route.wpts&&route.wpts.length?wptCps():null;
  if(rw&&rw.tnt){cps=rw.cps;S.xst=rw.xs;S.pman={};planStart=TNT_PRESET.start;$("planStart").value=planStart;rw=wptCps();cps=rw.cps;S.xst=rw.xs;save();renderCps();renderPlan();drawAll();tick();return}
  var tot=route.total/1000,f=tot/TNT_PRESET.total,nc=[],ns=[];
  TNT_PRESET.st.forEach(function(x){var km=Math.round(Math.min(tot,x[1]*f)*10)/10;if(x[2])nc.push({name:x[0],km:km,time:x[2]});else ns.push({name:x[0],km:km})});
  cps=nc;S.xst=ns;S.pman={};planStart=TNT_PRESET.start;$("planStart").value=planStart;save();renderCps();renderPlan();drawAll();tick()}
function on0(id,ev,f){var e=$(id);if(e)e["on"+ev]=f}
function planInit(){
  on0("plFull","click",function(){var o=$("plFullBox");o.hidden=false;PL.full=true;drawPlanChart($("planChart2"))});
  on0("plFullClose","click",function(){$("plFullBox").hidden=true;PL.full=false});
  var on=function(id,ev,f){var e=$(id);if(e)e["on"+ev]=f};
  var num=function(id,key,lo,hi){on(id,"input",function(){var v=parseFloat($(id).value);if($(id).value===""){S[key]="";save();renderZone();renderPlan()}else if(isFinite(v)&&v>=lo&&v<=hi){S[key]=v;save();if(key==="plthr")renderZone();renderPlan()}})};
  var tgtSet=function(){var hv=$("plTH").value.trim(),mv=$("plTM").value.trim();if(hv===""&&mv===""){delete S.ptarget}else{var hh=Math.max(0,Math.min(99,parseInt(hv||"0",10)||0)),mm=Math.max(0,Math.min(59,parseInt(mv||"0",10)||0));S.ptarget=hh+":"+pad(mm)}save();renderPlan()};
  on("plTH","change",tgtSet);on("plTM","change",tgtSet);on("plTClr","click",function(){$("plTH").value="";$("plTM").value="";tgtSet()});
  num("plStop","pstop",0,60);num("plW","pw",30,200);num("plBag","pbag",0,30);num("plKcal","pkcal",0,800);num("plMl","pml",0,1500);
  on("plDate","change",function(){S.pdate=$("plDate").value;if($("cutDate"))$("cutDate").value=S.pdate;save();planWeather();tick()});
  on("plWxSel","change",planWeather);
  on("plAdd","click",function(){var n=$("plAddName").value.trim(),k=parseFloat($("plAddKm").value);if(!n||!isFinite(k)||!route)return;S.xst=S.xst||[];S.xst.push({name:n,km:Math.round(k*10)/10});$("plAddName").value="";$("plAddKm").value="";save();renderPlan()});
  on("plPreset","click",planPreset);
  [["plLthr","plthr",0,230],["plRep","prep",0,150],["plCarb","pcarb",0,200],["plNa","pna",0,2000],["plGel","pgel",0,400],["plCap","pcap",0,5000]].forEach(function(x){num(x[0],x[1],x[2],x[3]);var e=$(x[0]);if(e)e.value=pg(x[1],{pcarb:"",pna:500,pgel:100,pcap:1000,plthr:"",prep:""}[x[1]])});
  on("plFl","input",function(){var v=$("plFl").value;if(v===""){S.pfl="";save();renderPlan()}else{var q=parseFloat(v);if(isFinite(q)&&q>=-10&&q<=55){S.pfl=q;save();renderPlan()}}});if($("plFl"))$("plFl").value=pg("pfl","");
  on("plFlBtn","click",planFeels);
  on("plLink","click",function(){var u=planLink();if(!u)return;copyText(u,$("plLink"),"🔗 คัดลอกลิงก์แผน (ดูอย่างเดียว)")});
  renderZone();
  on("plPng","click",function(){planPng().then(function(b){if(!b)return;var f=new File([b],"race-plan.png",{type:"image/png"});
    if(navigator.canShare&&navigator.canShare({files:[f]}))navigator.share({files:[f],title:"แผนการวิ่ง"}).catch(function(){});else saveBlobAs(b,"race-plan.png")})});
  on("plPrint","click",function(){document.body.classList.add("printplan");setTimeout(function(){window.print();setTimeout(function(){document.body.classList.remove("printplan")},500)},50)});
  on("plGpx","click",function(){var b=planGpx();if(b)saveBlobAs(b,"race-plan.gpx")});
  var m=$("plStop");if(m)m.value=pg("pstop",3);if($("plW"))$("plW").value=pg("pw",60);if($("plBag"))$("plBag").value=pg("pbag",5);if($("plKcal"))$("plKcal").value=pg("pkcal",250);if($("plMl"))$("plMl").value=pg("pml",500);if($("plDate"))$("plDate").value=raceDate()}

/* ================= tabs ================= */
var tabs=["map","hill","plan","cut","grp","set"];
function showTab(t){tabs.forEach(function(k){var on=k===t;$("t-"+k).setAttribute("aria-selected",on);$("p-"+k).hidden=!on});
  if(t==="plan"){renderPlan()}
  if(t==="hill"){renderHills();drawCharts()}if(t==="map"){drawAll()}if(t==="set"){countHave()}if(t==="grp"){renderGroup()}}
tabs.forEach(function(k){$("t-"+k).onclick=function(){showTab(k)}});
planInit();

/* ================= install + service worker ================= */
var deferred=null;
window.addEventListener("beforeinstallprompt",function(e){e.preventDefault();deferred=e;$("installBtn").hidden=false});
$("installBtn").onclick=function(){if(!deferred)return;deferred.prompt();deferred.userChoice.finally(function(){deferred=null;$("installBtn").hidden=true})};
function regSW(){
  var m=$("swMsg");
  if(!("serviceWorker" in navigator)){m.textContent="เบราว์เซอร์นี้ไม่รองรับการใช้ออฟไลน์";return}
  navigator.serviceWorker.register("sw.js").then(function(r){swReg=r;
    navigator.serviceWorker.ready.then(function(){m.className="msg";m.textContent="พร้อมใช้ออฟไลน์แล้ว"})
  }).catch(function(){m.className="msg";m.textContent="หน้านี้ยังไม่ได้เปิดผ่านโฮสต์ของตัวเอง จึงยังใช้ออฟไลน์ไม่ได้ (ตัวแอปยังทำงานปกติเมื่อมีเน็ต)"});
}

/* ================= boot ================= */
load();
$("planStart").value=planStart;
$("cutDate").value=raceDate();$("cutDate").onchange=function(){S.pdate=$("cutDate").value;if($("plDate"))$("plDate").value=S.pdate;save();tick();if(!$("p-plan").hidden)planWeather()};
$("simKm").value=simKm;$("simKmV").textContent=simKm.toFixed(1);
$("shift").value=shiftH;$("shiftV").textContent=shiftH.toFixed(1);
$("aOn").checked=S.alertOn;$("aVib").checked=S.vib;$("aSnd").checked=S.snd;$("aLead").value=S.lead;$("aGain").value=S.minGain;$("aSteep").value=S.steep;$("aOff").checked=S.offOn;$("aOffD").value=S.offDist;
$("tUrl").value=S.tileUrl||"";$("tAttr").value=S.tileAttr||"";$("sUrl").value=S.satUrl||"";$("sAttr").value=S.satAttr||"";$("dUrl").value=S.demUrl||"";
if(S.exv!==2){S.ex=1;S.exv=2;save()}
G.exI=Math.max(0,EXS.indexOf(S.ex));$("r3E").textContent="สูง×"+EXS[G.exI];$("mRoad").setAttribute("aria-pressed",S.base!=="sat");$("mSat").setAttribute("aria-pressed",S.base==="sat");
loadTrail();renderCps();renderLegend();filterBtns();
if(!route){$("gpxMsg").textContent="ยังไม่มีเส้นทาง เลือกไฟล์ GPX หรือโหลดจากกลุ่ม"}
else{$("gpxMsg").textContent=(route.name?route.name+" · ":"")+(route.total/1000).toFixed(1)+" กม. โหลดจากที่บันทึกไว้ในเครื่อง"}
var _r=route;route=null;setRoute(_r,false);
if(!route){var lp=null;try{lp=JSON.parse(LS.get("tcc.lastpos")||"null")}catch(e){}if(lp&&lp.length===2){MV.u=lp[0];MV.v=lp[1];MV.z=14}else{MV.u=(100.5+180)/360;MV.v=merc(13.75);MV.z=8}}
lastKm=runnerKm();
window.addEventListener("resize",function(){drawAll();if(PL.full)drawPlanChart($("planChart2"))});
try{window.matchMedia("(prefers-color-scheme: dark)").addEventListener("change",function(){drawAll()})}catch(e){}
$("gName").value=S.gName||"";$("gRoom").value=S.gRoom||"";if(S.gCu&&!cuDecode(S.gCu)){S.gCu="";if((S.gAv|0)===8||(S.gAv|0)===CUI)S.gAv=0}else if(S.gCu&&(S.gAv|0)===8)S.gAv=CUI;
buildPicker();$("gShare").checked=S.gShare!==false;$("gView").checked=!!S.gView;$("fbUrl").value=S.fbUrl||"";
var pm=/[#&]p=([A-Za-z0-9_-]+)/.exec(location.hash);if(pm){try{var po=JSON.parse(b64d(pm[1]));if(po&&po.v===1&&po.st)showPlanView(po)}catch(e){}}
var hm=/[#&]g=([A-Za-z0-9]{4,12})/.exec(location.hash);
if(hm){$("gRoom").value=hm[1].toUpperCase();showTab("grp");$("gMsg").className="msg";
  if(/[#&]v=1/.test(location.hash)){S.gView=true;$("gView").checked=true;save();if(fbBase())joinGroup();else gStatus()}
  else $("gMsg").textContent="ใส่ชื่อของคุณแล้วกด เข้าร่วมกลุ่ม"}
else if(S.gOn&&(S.gName||S.gView)&&roomOk(S.gRoom||"")&&fbBase()){grp.on=true;grp.name=S.gName||"ผู้ชม";grp.room=S.gRoom;gLoop()}
if(!hm)renderGroup();
setInterval(tick,1000);tick();
regSW();
})();
