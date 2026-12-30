import * as THREE from 'https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.module.js';

const canvas=document.querySelector('#scene');
const statusEl=document.querySelector('#status');
const welcome=document.querySelector('#welcome');
const music=document.querySelector('#music');
const words=[
 'I love you','Te amo','Je t’aime','Ti amo','愛してる','사랑해','Я тебя люблю','أحبك',
 'Seni seviyorum','Eu te amo','Ich liebe dich','我爱你','Ik hou van jou','Kocham cię',
 'Te iubesc','Σ’ αγαπώ','Mahal kita','Nakupenda','Volim te','אני אוהב אותך','ฉันรักคุณ',
 'Aš tave myliu','Jeg elsker dig','Mo ni fe','Ngiyakuthanda','Mon amour','Forever yours',
 'Te quiero','আমি তোমাকে ভালোবাসি','Я люблю тебя','愛してるよ','My heart is yours'
];
const rand=(a,b)=>a+Math.random()*(b-a);
const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
const ease=t=>{t=clamp(t,0,1);return t*t*(3-2*t)};
const phrase=i=>words[(i%words.length+words.length)%words.length];

let renderer,scene,camera,clock;
let petalGroups=[],leafGroups=[],stemGroup,particleSystem,halo,flowerRoot;
let playing=false,muted=false,startTime=0,raf=0,coreGroup;
let pointer=null,pinchStart=null,zoom=1,panX=0,panY=0;
let initialCameraZ=12.6, cameraZoom=1, audioDriven=false, particleBase=null, particleTargets=null, touchPoints=new Map(), lastPinch=0;

function makeWordCanvas(kind,index=0){
 const c=document.createElement('canvas');
 c.width=512;c.height=768;
 const g=c.getContext('2d');
 g.clearRect(0,0,c.width,c.height);
 if(kind==='petal'){
  const grad=g.createLinearGradient(0,0,512,768);
  grad.addColorStop(0,'rgba(90,0,16,.8)');grad.addColorStop(.25,'rgba(190,0,28,.48)');
  grad.addColorStop(.53,'rgba(255,45,70,.36)');grad.addColorStop(.8,'rgba(145,0,23,.55)');grad.addColorStop(1,'rgba(50,0,10,.8)');
  g.fillStyle=grad;g.fillRect(0,0,512,768);
  for(let r=0;r<34;r++){
   const v=(r+.5)/34,half=24+222*Math.sin(Math.PI*v*.91);
   const count=Math.max(2,Math.floor(half/29));
   for(let col=-count;col<=count;col++){
    const u=col/count,x=256+u*half,y=34+v*700;
    const light=48+Math.max(0,1-Math.abs(u))*30+Math.sin(r*.65+col)*3;
    g.save();g.translate(x,y);g.rotate(u*.055);
    g.font=`600 ${index%3===0?17:16}px Georgia,serif`;g.textAlign='center';g.textBaseline='middle';
    g.shadowColor='#ff5570';g.shadowBlur=7;g.fillStyle=`hsl(${index%2?354:2},100%,${light}%)`;
    g.fillText(phrase(index*41+r*19+col),0,0);g.restore();
   }
  }
  // Thin satin-like vein strokes are subtle, so lettering remains dominant.
  for(let k=-8;k<=8;k++){let u=k/9;g.beginPath();g.moveTo(256+u*15,45);g.bezierCurveTo(256+u*55,260,256+u*150,510,256+u*55,730);g.strokeStyle='rgba(255,190,195,.11)';g.lineWidth=1;g.stroke()}
 }else{
  const grad=g.createLinearGradient(0,0,512,768);grad.addColorStop(0,'rgba(8,40,7,.8)');grad.addColorStop(.5,'rgba(35,112,15,.5)');grad.addColorStop(1,'rgba(5,35,7,.8)');g.fillStyle=grad;g.fillRect(0,0,512,768);
  for(let r=0;r<35;r++)for(let col=-5;col<=5;col++){
   let u=col/5,v=(r+.5)/35,half=210*Math.sin(Math.PI*v);
   g.save();g.translate(256+u*half,30+v*700);g.rotate(u*.12);g.font='600 15px Georgia,serif';g.textAlign='center';g.textBaseline='middle';g.fillStyle=`hsl(${105+v*15},75%,${30+Math.abs(u)*18}%)`;g.shadowColor='#7cff3d';g.shadowBlur=4;g.fillText(phrase(500+index*31+r*11+col),0,0);g.restore();
  }
  g.beginPath();g.moveTo(256,20);g.quadraticCurveTo(300,390,256,748);g.strokeStyle='rgba(190,255,135,.5)';g.lineWidth=4;g.stroke();
 }
 return c;
}
function makePetalGeometry(width,height,cup=0.25){
 const verts=[],uv=[],indices=[];
 const nx=28,ny=42;
 for(let j=0;j<=ny;j++){
  const v=j/ny;
  const half=(.12+.88*Math.pow(Math.sin(Math.PI*v*.83),.72))*width*.5;
  for(let i=0;i<=nx;i++){
   const u=i/nx*2-1;
   const x=u*half;
   const y=v*height;
   const z=cup*(1-u*u)*Math.sin(Math.PI*v)+.10*Math.sin(v*Math.PI*1.2);
   verts.push(x,y,z);uv.push(i/nx,1-v);
  }
 }
 for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){
  const a=j*(nx+1)+i,b=a+nx+1;
  indices.push(a,b,a+1,b,b+1,a+1);
 }
 const geo=new THREE.BufferGeometry();
 geo.setAttribute('position',new THREE.Float32BufferAttribute(verts,3));
 geo.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2));
 geo.setIndex(indices);geo.computeVertexNormals();return geo;
}
function makeLeafGeometry(width,length){
 const verts=[],uv=[],indices=[],nx=20,ny=36;
 for(let j=0;j<=ny;j++){
  const v=j/ny,half=width*Math.pow(Math.sin(Math.PI*v),.8)*.5;
  for(let i=0;i<=nx;i++){
   const u=i/nx*2-1,x=u*half,y=v*length,z=.10*Math.sin(v*Math.PI)+.08*(1-u*u);
   verts.push(x,y,z);uv.push(i/nx,1-v);
  }
 }
 for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){let a=j*(nx+1)+i,b=a+nx+1;indices.push(a,b,a+1,b,b+1,a+1)}
 const geo=new THREE.BufferGeometry();geo.setAttribute('position',new THREE.Float32BufferAttribute(verts,3));geo.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2));geo.setIndex(indices);geo.computeVertexNormals();return geo;
}
function textureFromCanvas(c){const t=new THREE.CanvasTexture(c);t.colorSpace=THREE.SRGBColorSpace;t.anisotropy=8;return t}
function createFlower(){
 flowerRoot=new THREE.Group();scene.add(flowerRoot);
 const stemMat=new THREE.MeshStandardMaterial({color:0x3e8b20,roughness:.72,metalness:0});
 const stemGeo=new THREE.CylinderGeometry(.075,.12,4.6,24,1);
 stemGroup=new THREE.Group();stemGroup.position.y=.18;flowerRoot.add(stemGroup);
 const stem=new THREE.Mesh(stemGeo,stemMat);stem.position.y=2.3;stemGroup.add(stem);
 // Text ribbon texture on a slim transparent cylindrical overlay.
 const stemCanvas=document.createElement('canvas');stemCanvas.width=512;stemCanvas.height=1024;const sg=stemCanvas.getContext('2d');
 const stemGrad=sg.createLinearGradient(0,0,512,0);stemGrad.addColorStop(0,'#16440e');stemGrad.addColorStop(.5,'#7acb35');stemGrad.addColorStop(1,'#153e0d');sg.fillStyle=stemGrad;sg.fillRect(0,0,512,1024);
 for(let y=18;y<1024;y+=24){sg.font='600 19px Georgia';sg.fillStyle='rgba(190,255,130,.85)';sg.textAlign='center';sg.fillText(phrase(800+y),256,y)}
 const stemTexture=textureFromCanvas(stemCanvas);
 const stemSkin=new THREE.Mesh(new THREE.CylinderGeometry(.078,.123,4.62,32,1,true),new THREE.MeshStandardMaterial({map:stemTexture,transparent:true,roughness:.7,side:THREE.DoubleSide}));
 stemSkin.position.y=2.3;stemGroup.add(stemSkin);
 // Leaves rise from the lower stem and sweep outward.
 for(let i=0;i<2;i++){
  const group=new THREE.Group();group.position.set(0,.48+i*.16,0);group.rotation.z=i===0?-.48:.50;group.rotation.x=i===0?-.08:.08;flowerRoot.add(group);
  const geo=makeLeafGeometry(1.05,3.15);
  const tex=textureFromCanvas(makeWordCanvas('leaf',i));
  const mat=new THREE.MeshPhysicalMaterial({map:tex,color:0x9bd45b,roughness:.55,clearcoat:.28,side:THREE.DoubleSide});
  const mesh=new THREE.Mesh(geo,mat);mesh.position.y=0;group.add(mesh);
  group.scale.setScalar(.001);leafGroups.push({group,target:1,delay:i*.55});
 }
 // Layered tulip cup. Each petal is a curved, physically lit mesh carrying word texture.
 const layers=[
  {count:6,radius:.23,width:1.12,height:2.32,tilt:.10,y:4.60,delay:0},
  {count:5,radius:.13,width:1.25,height:2.12,tilt:.06,y:4.60,delay:.35},
  {count:4,radius:0,width:1.30,height:1.92,tilt:.02,y:4.60,delay:.7}
 ];
 let id=0;
 layers.forEach((layer,li)=>{
  for(let k=0;k<layer.count;k++){
   const group=new THREE.Group();
   const a=(k/layer.count)*Math.PI*2+(li===1?.30:li===2?.08);
   group.position.set(Math.sin(a)*layer.radius,layer.y,Math.cos(a)*layer.radius);
   group.rotation.y=a;
   const geo=makePetalGeometry(layer.width,layer.height,.30);
   const tex=textureFromCanvas(makeWordCanvas('petal',id));
   const mat=new THREE.MeshPhysicalMaterial({map:tex,color:li===0?0xffb0b9:0xff9aa8,roughness:.38,metalness:.02,clearcoat:.42,clearcoatRoughness:.25,side:THREE.DoubleSide});
   const mesh=new THREE.Mesh(geo,mat);mesh.position.y=0;group.add(mesh);
   // Fine edge piping follows the petal rim.
   const edgePts=[];for(let n=0;n<=40;n++){let v=n/40,half=(.12+.88*Math.pow(Math.sin(Math.PI*v*.83),.72))*layer.width*.5;edgePts.push(new THREE.Vector3(half,v*layer.height,.015))}
   const edgeGeo=new THREE.BufferGeometry().setFromPoints(edgePts);
   const edge=new THREE.Line(edgeGeo,new THREE.LineBasicMaterial({color:0xff8395,transparent:true,opacity:.34}));
   mesh.add(edge);
   group.userData={open:0,target:1,delay:layer.delay+k*.12,baseTilt:layer.tilt,front:li===2};
   group.rotation.x=0.02;group.scale.setScalar(.02);flowerRoot.add(group);petalGroups.push(group);id++;
  }
 }
 // Golden flower heart and delicate pollen filaments, revealed as the petals open.
 coreGroup=new THREE.Group();coreGroup.position.set(0,5.35,0);coreGroup.scale.setScalar(.001);flowerRoot.add(coreGroup);
 const heartMat=new THREE.MeshPhysicalMaterial({color:0x8b3b12,roughness:.42,metalness:.08,clearcoat:.35});
 const heart=new THREE.Mesh(new THREE.SphereGeometry(.22,24,18),heartMat);heart.position.set(0,.13,0);heart.scale.set(.9,.7,.9);coreGroup.add(heart);
 const pollenMat=new THREE.MeshStandardMaterial({color:0xf6c85e,roughness:.48,emissive:0x4a2300,emissiveIntensity:.22});
 for(let n=0;n<6;n++){
  const a=n/6*Math.PI*2,h=.48+(.08*Math.sin(n*3));
  const filament=new THREE.Mesh(new THREE.CylinderGeometry(.018,.025,h,8),new THREE.MeshStandardMaterial({color:0xb66a25,roughness:.55}));
  filament.position.set(Math.cos(a)*.20,.30+h*.32,Math.sin(a)*.20);filament.rotation.z=Math.cos(a)*-.28;filament.rotation.x=Math.sin(a)*.28;coreGroup.add(filament);
  const pollen=new THREE.Mesh(new THREE.SphereGeometry(.075,12,10),pollenMat);
  pollen.position.set(Math.cos(a)*.27,.30+h*.62,Math.sin(a)*.27);coreGroup.add(pollen);
 }
 // Sepal collar under the bloom.
 const collar=new THREE.Mesh(new THREE.ConeGeometry(.42,.48,32),new THREE.MeshStandardMaterial({color:0x387c1c,roughness:.7}));
 collar.position.y=4.52;collar.rotation.x=Math.PI;flowerRoot.add(collar);
}
function createParticles(){
 const count=1900,positions=new Float32Array(count*3),colors=new Float32Array(count*3);
 particleBase=new Float32Array(count*3);particleTargets=new Float32Array(count*3);
 for(let i=0;i<count;i++){
  const x=rand(-9,9),y=rand(-2,10),z=rand(-5,5);
  positions.set([x,y,z],i*3);particleBase.set([x,y,z],i*3);
  const angle=i*2.399963,rad=.22+Math.sqrt(i/count)*1.35;
  particleTargets.set([Math.cos(angle)*rad,4.9+rand(-.9,1.6),Math.sin(angle)*rad],i*3);
  const c=new THREE.Color().setHSL(rand(.95,1),rand(.5,.9),rand(.55,.8));colors.set([c.r,c.g,c.b],i*3);
 }
 const geo=new THREE.BufferGeometry();geo.setAttribute('position',new THREE.BufferAttribute(positions,3));geo.setAttribute('color',new THREE.BufferAttribute(colors,3));
 const mat=new THREE.PointsMaterial({size:.022,vertexColors:true,transparent:true,opacity:.8,blending:THREE.AdditiveBlending,depthWrite:false,sizeAttenuation:true});
 particleSystem=new THREE.Points(geo,mat);scene.add(particleSystem);
}
function createHalo(){
 const c=document.createElement('canvas');c.width=c.height=256;const g=c.getContext('2d');
 const gr=g.createRadialGradient(128,128,2,128,128,126);gr.addColorStop(0,'rgba(255,35,55,.48)');gr.addColorStop(.25,'rgba(220,12,42,.22)');gr.addColorStop(1,'rgba(130,0,30,0)');g.fillStyle=gr;g.fillRect(0,0,256,256);
 const tex=textureFromCanvas(c);const mat=new THREE.MeshBasicMaterial({map:tex,transparent:true,depthWrite:false,blending:THREE.AdditiveBlending});
 halo=new THREE.Mesh(new THREE.PlaneGeometry(7,7),mat);halo.position.set(0,5.2,-1.8);scene.add(halo);
}
function init(){
 renderer=new THREE.WebGLRenderer({canvas,antialias:true,alpha:false,powerPreference:'high-performance'});
 renderer.setPixelRatio(Math.min(devicePixelRatio||1,1.75));renderer.setSize(innerWidth,innerHeight,false);
 renderer.outputColorSpace=THREE.SRGBColorSpace;renderer.toneMapping=THREE.ACESFilmicToneMapping;renderer.toneMappingExposure=1.12;
 scene=new THREE.Scene();scene.background=new THREE.Color(0x030204);scene.fog=new THREE.FogExp2(0x080308,.025);
 camera=new THREE.PerspectiveCamera(36,innerWidth/innerHeight,.1,100);camera.position.set(0,3.5,initialCameraZ);camera.lookAt(0,3.3,0);
 scene.add(new THREE.AmbientLight(0x5d3340,1.25));
 const key=new THREE.DirectionalLight(0xffc2c8,3.0);key.position.set(-3,8,5);key.castShadow=true;key.shadow.mapSize.set(1024,1024);scene.add(key);
 const red=new THREE.PointLight(0xff173d,95,13,2);red.position.set(0,6.3,-2.4);scene.add(red);
 const rim=new THREE.PointLight(0xff5d70,42,9,2);rim.position.set(3,5,2);scene.add(rim);
 const green=new THREE.PointLight(0x65ff32,34,8,2);green.position.set(-2,2,-1);scene.add(green);
 const floor=new THREE.Mesh(new THREE.PlaneGeometry(200,200),new THREE.MeshStandardMaterial({color:0x070408,roughness:.9,metalness:.05}));floor.rotation.x=-Math.PI/2;floor.position.y=-.05;floor.receiveShadow=true;scene.add(floor);
 createFlower();createParticles();createHalo();clock=new THREE.Clock();
}
function update(t,dt){
 const stemProgress=ease((t-1.5)/5.2);\n coreGroup.scale.setScalar(Math.max(.001,ease((t-13.5)/4.5)));
 stemGroup.scale.y=Math.max(.001,stemProgress);
 stemGroup.rotation.z=.012*Math.sin(t*.7)*stemProgress;
 leafGroups.forEach((o,i)=>{
  const p=ease((t-4.4-o.delay)/4.2);
  o.group.scale.setScalar(Math.max(.001,p));
  o.group.rotation.z=(i===0?-.48:.50)*(1+.035*Math.sin(t*.8+i));
  o.group.rotation.x=(i===0?-.08:.08)+.025*Math.sin(t*.65+i);
 });
 petalGroups.forEach((p,i)=>{
  const delay=p.userData.delay,open=ease((t-(8.5+delay))/10.5),bud=ease((t-3.8-delay*.18)/4.4);
  p.scale.setScalar(Math.max(.001,bud));
  p.rotation.x=.02+open*(p.userData.front?.82:.63);
  p.rotation.z=.018*Math.sin(t*.65+i*.7)*open;
  p.position.y=4.60+Math.sin(t*.7+i)*.012*open;
 });
 const pos=particleSystem.geometry.attributes.position,gather=ease((t-.4)/7.2);
 for(let i=0;i<pos.count;i++){
  const k=i*3,bx=particleBase[k],by=particleBase[k+1],bz=particleBase[k+2],tx=particleTargets[k],ty=particleTargets[k+1],tz=particleTargets[k+2];
  const flutter=Math.sin(t*1.1+i*.37)*.035;
  pos.setXYZ(i,bx+(tx-bx)*gather+flutter*gather,by+(ty-by)*gather+Math.sin(t*.8+i*.21)*.045*gather,bz+(tz-bz)*gather);
 }
 pos.needsUpdate=true;particleSystem.material.opacity=t<8?.78:.16;
 halo.material.opacity=.55+.10*Math.sin(t*1.1);
 const push=t>20&&t<28?ease((t-20)/8):t>=28?1-ease((t-28)/5):0;
 camera.position.z=(initialCameraZ-3.0*push)/cameraZoom;
 camera.position.y=3.45-.52*push+panY;
 camera.lookAt(panX,3.28+panY*.35,0);
}
function render(){
 if(!playing)return;
 const t=clock.getElapsedTime();
 update(t,clock.getDelta());
 renderer.render(scene,camera);
 if(t<4.5)statusEl.textContent='تتجمع الكلمات من الظلام...';
 else if(t<9)statusEl.textContent='ينمو الساق وتتكون الأوراق...';
 else if(t<19)statusEl.textContent='تتفتح البتلات ثلاثية الأبعاد...';
 else if(t<29)statusEl.textContent='اقترب لقراءة كلمات الحب...';
 else statusEl.textContent='الزهرة مكتملة';
 if(audioDriven&&music.ended){playing=false;return}
 raf=requestAnimationFrame(render);
}
async function start(){
 welcome.classList.add('hidden');playing=true;clock.start();clock.elapsedTime=0;clock.oldTime=performance.now()/1000;
 music.currentTime=0;music.muted=muted;audioDriven=false;
 try{await music.play();audioDriven=true}catch(e){statusEl.textContent='تعذر تشغيل الموسيقى؛ تأكد من وجود audio.mp3 بجانب الملفات'}
 cancelAnimationFrame(raf);raf=requestAnimationFrame(render);
}
function resize(){
 if(!renderer)return;renderer.setPixelRatio(Math.min(devicePixelRatio||1,1.75));renderer.setSize(innerWidth,innerHeight,false);
 camera.aspect=innerWidth/innerHeight;camera.fov=innerHeight>innerWidth?38:34;camera.updateProjectionMatrix();
}
init();resize();addEventListener('resize',resize);
document.querySelector('#start').addEventListener('click',start);
document.querySelector('#replay').addEventListener('click',start);
document.querySelector('#sound').addEventListener('click',()=>{muted=!muted;music.muted=muted;document.querySelector('#sound').textContent=muted?'♫ كتم الصوت':'♫ الصوت'});
document.querySelector('#full').addEventListener('click',()=>{if(!document.fullscreenElement)document.documentElement.requestFullscreen?.();else document.exitFullscreen?.()});
canvas.addEventListener('pointerdown',e=>{
 canvas.setPointerCapture?.(e.pointerId);touchPoints.set(e.pointerId,{x:e.clientX,y:e.clientY});
 if(touchPoints.size===1)pointer={x:e.clientX,y:e.clientY};
 if(touchPoints.size===2){const a=[...touchPoints.values()];lastPinch=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);pointer=null}
});
canvas.addEventListener('pointermove',e=>{
 if(!touchPoints.has(e.pointerId))return;
 const old=touchPoints.get(e.pointerId);touchPoints.set(e.pointerId,{x:e.clientX,y:e.clientY});
 if(touchPoints.size===2){
  const a=[...touchPoints.values()],d=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);
  if(lastPinch>0)cameraZoom=clamp(cameraZoom*(d/lastPinch),.72,1.75);
  lastPinch=d;pointer=null;
 }else if(pointer){
  panX=clamp(panX+(e.clientX-old.x)*.0035,-1.1,1.1);panY=clamp(panY-(e.clientY-old.y)*.0035,-.65,.65);
  pointer={x:e.clientX,y:e.clientY};
 }
});
function releasePointer(e){touchPoints.delete(e.pointerId);if(touchPoints.size<2)lastPinch=0;pointer=touchPoints.size===1?[...touchPoints.values()][0]:null}
canvas.addEventListener('pointerup',releasePointer);canvas.addEventListener('pointercancel',releasePointer);
canvas.addEventListener('wheel',e=>{e.preventDefault();cameraZoom=clamp(cameraZoom*(e.deltaY<0?1.07:.93),.72,1.75)},{passive:false});
renderer.render(scene,camera);
