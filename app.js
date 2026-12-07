(function(){'use strict';
var $=function(id){return document.getElementById(id);};
var baseCount=10,maxCount=40;
var state={nx:baseCount,ny:baseCount,ax:0,ay:0,mode:'both',regionMode:'auto',anchorSet:false};
var src=document.createElement('canvas'), previewSrc=document.createElement('canvas'), result=document.createElement('canvas'), stage=$('stage'),wrap=$('canvaswrap'),view=$('view'),overlay=$('overlay');
var coreBounds=null,manualBounds=null,draft=null,drag=null;
var maxPreview=1100,maxExport=4096,maxPixels=12500000,maxBytes=5*1024*1024,pending=false,hasImage=false,busy=false,importSeq=0;
var originalW=0,originalH=0,opaqueHint=false,loading=false,usingDemo=false;
var mini=window.xhs&&window.xhs.miniTool;
var clamp=function(n,a,b){return Math.max(a,Math.min(b,n));};
function status(t){$('status').textContent=t;}
function context(c){return c.getContext('2d');}
function fitSize(w,h,cap){var k=Math.min(1,cap/Math.max(w,h));return [Math.max(1,Math.round(w*k)),Math.max(1,Math.round(h*k))];}
function exportSize(w,h){var k=Math.min(1,maxExport/Math.max(w,h),Math.sqrt(maxPixels/(w*h)));return [Math.max(1,Math.floor(w*k)),Math.max(1,Math.floor(h*k))];}
function loadSource(img,w,h,opaque,demoSource){var size=exportSize(w,h);originalW=w;originalH=h;opaqueHint=!!opaque;src.width=src.height=1;src.width=size[0];src.height=size[1];context(src).drawImage(img,0,0,src.width,src.height);var p=fitSize(src.width,src.height,maxPreview);previewSrc.width=p[0];previewSrc.height=p[1];context(previewSrc).drawImage(src,0,0,p[0],p[1]);coreBounds=detectCore(src);manualBounds=null;draft=drag=null;if(state.regionMode==='manual')state.regionMode='auto';hasImage=true;usingDemo=!!demoSource;state.ax=0;state.ay=0;state.anchorSet=false;if(usingDemo) applyDemoPreset();else resetSubdivisions();schedule();}
function applyDemoPreset() {
  var left = Math.round(src.width * 0.183);
  var right = Math.round(src.width * 0.887);
  var top = Math.round(src.height * 0.020);
  manualBounds = {x: left, y: top, w: right - left, h: src.height - top};
  state.regionMode = 'manual';
  state.mode = 'both';
  state.nx = 10;
  state.ny = 18;
  state.ax = 0.582;
  state.ay = 0.392;
  state.anchorSet = true;
}
function resetSubdivisions() {
  var bounds = state.regionMode === 'manual' ? manualBounds : state.regionMode === 'auto' ? coreBounds : null;
  var width = bounds ? bounds.w : originalW;
  var height = bounds ? bounds.h : originalH;
  var shortSide = Math.min(width, height);
  state.nx = shortSide > 0 ? Math.min(maxCount, Math.round(baseCount * width / shortSide)) : baseCount;
  state.ny = shortSide > 0 ? Math.min(maxCount, Math.round(baseCount * height / shortSide)) : baseCount;
}
// Estimate the central foreground bounding box without modifying any source pixels.
// Downsample for analysis only; use edge color clusters, boundary flood fill and connected components.
function detectCore(input){
 var W=input.width,H=input.height,full={x:0,y:0,w:W,h:H};
 try{
  var size=fitSize(W,H,384),w=size[0],h=size[1],n=w*h,small=document.createElement('canvas');
  if(w<4||h<4)return full;
  small.width=w;small.height=h;var c=context(small);c.drawImage(input,0,0,w,h);var data=c.getImageData(0,0,w,h).data;
  // Alpha-weighted color distance: fully transparent pixels ignore hidden RGB.
  var colors=new Uint8Array(n*4);
  for(var i=0;i<n*4;i+=4){var alpha=data[i+3];colors[i]=Math.round(data[i]*alpha/255);colors[i+1]=Math.round(data[i+1]*alpha/255);colors[i+2]=Math.round(data[i+2]*alpha/255);colors[i+3]=alpha;}
  var edge=[];for(var x=0;x<w;x++){edge.push(x,(h-1)*w+x);}for(var y=1;y<h-1;y++){edge.push(y*w,y*w+w-1);}
  function distance(i,p){var j=i*4,dr=colors[j]-p[0],dg=colors[j+1]-p[1],db=colors[j+2]-p[2],da=colors[j+3]-p[3];return dr*dr+dg*dg+db*db+da*da;}
  // Cluster perimeter colors, then keep only dominant background colors.
  var clusters=[],limit=36*36;
  edge.forEach(function(i){var best=-1,dist=limit+1;for(var k=0;k<clusters.length;k++){var dd=distance(i,clusters[k]);if(dd<dist){best=k;dist=dd;}}var j=i*4;if(best<0){clusters.push([colors[j],colors[j+1],colors[j+2],colors[j+3],1]);}else{var p=clusters[best],count=++p[4];for(var a=0;a<4;a++)p[a]+=(colors[j+a]-p[a])/count;}});
  clusters.sort(function(a,b){return b[4]-a[4];});
  var palette=[],covered=0;for(var k=0;k<Math.min(6,clusters.length);k++){palette.push(clusters[k]);covered+=clusters[k][4];if(covered>=edge.length*.88)break;}
  // No reliable border model: do not invent a crop for complex scenes.
  if(covered<edge.length*.80)return full;
  var visited=new Uint8Array(n),queue=new Int32Array(n),head=0,tail=0;
  function bg(i){if(colors[i*4+3]<20)return true;for(var k=0;k<palette.length;k++)if(distance(i,palette[k])<=limit)return true;return false;}
  function pushBg(i){if(!visited[i]&&bg(i)){visited[i]=1;queue[tail++]=i;}}
  edge.forEach(pushBg);
  while(head<tail){var i=queue[head++],x=i%w,y=(i/w)|0;if(x>0)pushBg(i-1);if(x<w-1)pushBg(i+1);if(y>0)pushBg(i-w);if(y<h-1)pushBg(i+w);}
  // Score foreground components with a center prior, not just non-black/white pixels.
  var components=[],minArea=Math.max(4,Math.round(n*.00015));
  function pushFg(i){if(!visited[i]){visited[i]=2;queue[tail++]=i;}}
  for(var i=0;i<n;i++){
   if(visited[i])continue;head=tail=0;pushFg(i);var l=w,r=0,t=h,b=0,sx=0,sy=0;
   while(head<tail){var q=queue[head++],x=q%w,y=(q/w)|0;l=Math.min(l,x);r=Math.max(r,x);t=Math.min(t,y);b=Math.max(b,y);sx+=x;sy+=y;
    for(var dy=-1;dy<=1;dy++)for(var dx=-1;dx<=1;dx++){if((dx||dy)&&x+dx>=0&&x+dx<w&&y+dy>=0&&y+dy<h)pushFg(q+dy*w+dx);}
   }
   if(tail<minArea)continue;
   var cx=sx/tail,cy=sy/tail,dist=Math.hypot((cx-(w-1)/2)/w,(cy-(h-1)/2)/h),compact=tail/((r-l+1)*(b-t+1));
   var score=tail*Math.exp(-5*dist*dist)*(.85+.15*compact);
   components.push({l:l,r:r,t:t,b:b,area:tail,score:score});
  }
  if(!components.length)return full;
  components.sort(function(a,b){return b.score-a.score;});var best=components[0];
  if(best.area<n*.001)return full;
  // Include nearby meaningful detached parts of the same subject, without padding the box.
  var box={l:best.l,r:best.r,t:best.t,b:best.b};
  for(var k=1;k<components.length;k++){var a=components[k];if(a.area<Math.max(minArea,best.area*.012))continue;var dx=Math.max(0,box.l-a.r,a.l-box.r),dy=Math.max(0,box.t-a.b,a.t-box.b);if(Math.hypot(dx/w,dy/h)<=.035){box.l=Math.min(box.l,a.l);box.r=Math.max(box.r,a.r);box.t=Math.min(box.t,a.t);box.b=Math.max(box.b,a.b);}}
  var L=Math.floor(box.l*W/w),T=Math.floor(box.t*H/h),R=Math.min(W,Math.ceil((box.r+1)*W/w)),B=Math.min(H,Math.ceil((box.b+1)*H/h));
  return {x:L,y:T,w:R-L,h:B-T};
 }catch(e){return full;}
}
function region(input){var w=input.width,h=input.height,q=state.regionMode==='manual'?manualBounds:state.regionMode==='auto'?coreBounds:null;if(!q)return {x:0,y:0,w:w,h:h};
 var l=clamp(Math.round(q.x*w/src.width),0,w-1),t=clamp(Math.round(q.y*h/src.height),0,h-1),r=clamp(Math.round((q.x+q.w)*w/src.width),l+1,w),b=clamp(Math.round((q.y+q.h)*h/src.height),t+1,h);return {x:l,y:t,w:r-l,h:b-t};}
function originFor(input,r){if(!state.anchorSet)return [0,0];return [clamp((state.ax*input.width-r.x)/r.w,0,1),clamp((state.ay*input.height-r.y)/r.h,0,1)];}
// Pixel-aligned grid boundaries: a click establishes an interior line, not a crop.
function boundaries(size,n,anchor){var step=size/n,phase=((anchor*size)%step+step)%step,eps=1e-7,arr=[0];if(phase<eps||step-phase<eps)phase=0;for(var j=phase;j<size-eps;j+=step){var b=Math.round(j);if(b>arr[arr.length-1]&&b<size)arr.push(b);}arr.push(size);return arr;}
// Separable mirroring uses O(nx+ny) draw operations rather than O(nx*ny*4).
function pass(input,output,axis,bounds,active){output.width=input.width;output.height=input.height;var ctx=context(output),w=input.width,h=input.height;ctx.imageSmoothingEnabled=true;if(!active){ctx.drawImage(input,0,0);return;}for(var i=0;i<bounds.length-1;i++){var a=bounds[i],b=bounds[i+1],d=b-a,mid=a+Math.ceil(d/2);for(var k=0;k<2;k++){var start=k===0?a:mid,len=k===0?mid-a:b-mid;if(!len)continue;var flip=k===1;ctx.save();if(axis==='x'){ctx.translate(start+(flip?len:0),0);ctx.scale(flip?-1:1,1);ctx.drawImage(input,a,0,d,h,0,0,len,h);}else{ctx.translate(0,start+(flip?len:0));ctx.scale(1,flip?-1:1);ctx.drawImage(input,0,a,w,d,0,0,w,len);}ctx.restore();}}}
function reconstruct(input,out){
 var r=region(input),w=input.width,h=input.height;out.width=w;out.height=h;var c=context(out);c.drawImage(input,0,0);
 if(state.mode==='none')return;
 var crop=document.createElement('canvas'),temp=document.createElement('canvas'),merged=document.createElement('canvas'),a=originFor(input,r);
 crop.width=r.w;crop.height=r.h;context(crop).drawImage(input,r.x,r.y,r.w,r.h,0,0,r.w,r.h);
 pass(crop,temp,'x',boundaries(r.w,state.nx,a[0]),state.mode==='x'||state.mode==='both');
 pass(temp,merged,'y',boundaries(r.h,state.ny,a[1]),state.mode==='y'||state.mode==='both');
 c.clearRect(r.x,r.y,r.w,r.h);c.drawImage(merged,r.x,r.y);
 crop.width=crop.height=temp.width=temp.height=merged.width=merged.height=1;
}
function layout(){var style=window.getComputedStyle(stage),aw=Math.max(1,stage.clientWidth-parseFloat(style.paddingLeft)-parseFloat(style.paddingRight)),ah=Math.max(1,stage.clientHeight-parseFloat(style.paddingTop)-parseFloat(style.paddingBottom)),scale=Math.min(aw/view.width,ah/view.height);wrap.style.width=Math.floor(view.width*scale)+'px';wrap.style.height=Math.floor(view.height*scale)+'px';}
function drawOverlay(){overlay.width=view.width;overlay.height=view.height;var c=context(overlay),w=view.width,h=view.height;if(draft){drawDraft(c,w,h);return;}if(state.mode!=='none'&&state.anchorSet){var r=region(view),a=originFor(view,r),x=clamp(r.x+a[0]*r.w,1,w-1),y=clamp(r.y+a[1]*r.h,1,h-1);c.strokeStyle='#d4fd69';c.lineWidth=2;c.beginPath();c.moveTo(x-13,y);c.lineTo(x+13,y);c.moveTo(x,y-13);c.lineTo(x,y+13);c.stroke();c.beginPath();c.arc(x,y,7,0,Math.PI*2);c.stroke();}}
function updateUI(){var r=region(src);var editing=!!draft;var mode=editing?'manual':state.regionMode;Array.prototype.forEach.call(document.querySelectorAll('[data-region]'),function(b){b.setAttribute('aria-pressed',String(b.getAttribute('data-region')===mode));b.disabled=editing;});$('regionActions').hidden=!editing;$('applyRegion').disabled=editing&&!validDraft();$('save').disabled=editing||busy||loading;$('trimInfo').textContent=editing?'拖动框选或调整四角，确定后生效':mode==='full'?'整张图片参与镜像':mode==='manual'?'仅框选区域参与镜像，框外保持原样':(r.w===src.width&&r.h===src.height?'未识别到独立前景，按整图重构':'已识别中心前景，外围保持原样');$('gestureHint').textContent=editing?'拖动框选 · 拖动四角调整范围':isTouch?'单指点选起点 · 双指右/下拖增加细分':'点击画布设定切割起点';document.documentElement.classList.toggle('editing',editing);['nx','ny'].forEach(function(k){$(k).value=state[k];$(k+'Val').textContent=state[k];});Array.prototype.forEach.call(document.querySelectorAll('[data-mode]'),function(b){b.setAttribute('aria-pressed',String(b.getAttribute('data-mode')===state.mode));});}
function render(){pending=false;if(!hasImage)return;updateUI();var image=previewSrc;if(!draft&&state.mode!=='none'){reconstruct(previewSrc,result);image=result;}if(view.width!==image.width||view.height!==image.height){view.width=image.width;view.height=image.height;}var c=context(view);c.clearRect(0,0,view.width,view.height);c.drawImage(image,0,0);layout();drawOverlay();}
function schedule(){if(!pending){pending=true;requestAnimationFrame(render);}}
function setCount(k,n){if(busy)return;state[k]=clamp(Math.round(n),1,maxCount);schedule();}
['nx','ny'].forEach(function(k){$(k).addEventListener('input',function(){setCount(k,Number(this.value));});});
Array.prototype.forEach.call(document.querySelectorAll('[data-mode]'),function(b){b.addEventListener('click',function(){if(busy)return;state.mode=b.getAttribute('data-mode');schedule();});});
$('reset').addEventListener('click',function(){if(busy)return;state.ax=state.ay=0;state.mode='both';state.regionMode='auto';manualBounds=null;draft=drag=null;state.anchorSet=false;if(usingDemo) applyDemoPreset();else resetSubdivisions();schedule();});
var isTouch='ontouchstart' in window||navigator.maxTouchPoints>0;
function normalized(q){return {l:q.x/src.width,t:q.y/src.height,r:(q.x+q.w)/src.width,b:(q.y+q.h)/src.height};}
function validDraft(){return draft&&(draft.r-draft.l)*src.width>=2&&(draft.b-draft.t)*src.height>=2;}
function point(x,y){var q=view.getBoundingClientRect();return [clamp((x-q.left)/q.width,0,1),clamp((y-q.top)/q.height,0,1)];}
function drawDraft(c,w,h){var l=draft.l*w,t=draft.t*h,r=draft.r*w,b=draft.b*h;var scale=w/Math.max(1,wrap.clientWidth);c.fillStyle='rgba(0,0,0,.58)';c.fillRect(0,0,w,t);c.fillRect(0,b,w,h-b);c.fillRect(0,t,l,b-t);c.fillRect(r,t,w-r,b-t);c.strokeStyle='#d4fd69';c.lineWidth=2*scale;c.strokeRect(l,t,r-l,b-t);c.fillStyle='#d4fd69';[[l,t],[r,t],[l,b],[r,b]].forEach(function(p){var z=8*scale;c.fillRect(p[0]-z/2,p[1]-z/2,z,z);});}
function beginDrag(x,y){if(!draft)return;var p=point(x,y),q=Object.assign({},draft),rect=view.getBoundingClientRect(),tol=20,corner=null,best=Infinity;[['l','t'],['r','t'],['l','b'],['r','b']].forEach(function(c){var dist=Math.hypot((p[0]-q[c[0]])*rect.width,(p[1]-q[c[1]])*rect.height);if(dist<=tol&&dist<best){corner=c;best=dist;}});var inside=p[0]>q.l&&p[0]<q.r&&p[1]>q.t&&p[1]<q.b;drag={p:p,q:q,corner:corner,move:false};}
function moveDrag(x,y){if(!drag||!draft)return;var p=point(x,y),q=drag.q,a=drag.p;if(drag.corner){var cx=drag.corner[0]==='l'?q.r:q.l,cy=drag.corner[1]==='t'?q.b:q.t;draft={l:Math.min(cx,p[0]),r:Math.max(cx,p[0]),t:Math.min(cy,p[1]),b:Math.max(cy,p[1])};}else if(drag.move){var dx=clamp(p[0]-a[0],-q.l,1-q.r),dy=clamp(p[1]-a[1],-q.t,1-q.b);draft={l:q.l+dx,r:q.r+dx,t:q.t+dy,b:q.b+dy};}else{draft={l:Math.min(a[0],p[0]),r:Math.max(a[0],p[0]),t:Math.min(a[1],p[1]),b:Math.max(a[1],p[1])};}schedule();}
function endDrag(){if(drag&&!validDraft())draft=drag.q;drag=null;schedule();}
Array.prototype.forEach.call(document.querySelectorAll('[data-region]'),function(b){b.addEventListener('click',function(){if(!hasImage||draft||busy)return;var m=b.getAttribute('data-region');if(m==='manual'){draft=normalized(manualBounds||coreBounds||region(src));}else if(m!==state.regionMode){state.regionMode=m;state.anchorSet=false;resetSubdivisions();}schedule();});});
$('applyRegion').addEventListener('click',function(){if(!validDraft())return;var l=Math.round(draft.l*src.width),t=Math.round(draft.t*src.height),r=Math.round(draft.r*src.width),b=Math.round(draft.b*src.height);manualBounds={x:l,y:t,w:r-l,h:b-t};state.regionMode='manual';resetSubdivisions();state.anchorSet=false;draft=drag=null;schedule();});
$('cancelRegion').addEventListener('click',function(){draft=drag=null;schedule();});
wrap.addEventListener('mousedown',function(e){if(draft&&Date.now()-lastTouch>700&&e.button===0){e.preventDefault();beginDrag(e.clientX,e.clientY);}});
window.addEventListener('mousemove',function(e){if(draft&&drag&&Date.now()-lastTouch>700)moveDrag(e.clientX,e.clientY);});window.addEventListener('mouseup',function(){if(draft&&drag&&Date.now()-lastTouch>700)endDrag();});
function anchor(x,y){if(busy)return;var rect=view.getBoundingClientRect();if(!rect.width||!rect.height||!hasImage)return;var r=region(view);state.ax=clamp((x-rect.left)/rect.width,r.x/view.width,(r.x+r.w)/view.width);state.ay=clamp((y-rect.top)/rect.height,r.y/view.height,(r.y+r.h)/view.height);state.anchorSet=true;schedule();}
var lastTouch=0,gesture=null,tap=null,hadMulti=false;
wrap.addEventListener('click',function(e){if(!draft&&Date.now()-lastTouch>700)anchor(e.clientX,e.clientY);});
function center(t){return [(t[0].clientX+t[1].clientX)/2,(t[0].clientY+t[1].clientY)/2];}
wrap.addEventListener('touchstart',function(e){if(e.cancelable)e.preventDefault();lastTouch=Date.now();if(draft){if(e.touches.length===1)beginDrag(e.touches[0].clientX,e.touches[0].clientY);else{if(drag)draft=drag.q;drag=null;schedule();}return;}if(e.touches.length===1&&!hadMulti){tap={x:e.touches[0].clientX,y:e.touches[0].clientY,moved:false};}if(e.touches.length===2){hadMulti=true;tap=null;var p=center(e.touches);gesture={x:p[0],y:p[1],nx:state.nx,ny:state.ny};}else if(e.touches.length>2){hadMulti=true;gesture=null;tap=null;}},{passive:false});
wrap.addEventListener('touchmove',function(e){if(e.cancelable)e.preventDefault();if(busy)return;lastTouch=Date.now();if(draft){if(e.touches.length===1&&drag)moveDrag(e.touches[0].clientX,e.touches[0].clientY);return;}if(e.touches.length===2&&gesture){var p=center(e.touches);state.nx=clamp(gesture.nx+Math.round((p[0]-gesture.x)/14),1,maxCount);state.ny=clamp(gesture.ny+Math.round((p[1]-gesture.y)/14),1,maxCount);schedule();}else if(e.touches.length===1&&tap){if(Math.abs(e.touches[0].clientX-tap.x)+Math.abs(e.touches[0].clientY-tap.y)>8)tap.moved=true;}},{passive:false});
wrap.addEventListener('touchend',function(e){if(e.cancelable)e.preventDefault();lastTouch=Date.now();if(draft){if(e.touches.length===0)endDrag();return;}if(e.touches.length<2)gesture=null;if(e.touches.length===0){if(tap&&!hadMulti&&!tap.moved)anchor(tap.x,tap.y);tap=null;hadMulti=false;}},{passive:false});wrap.addEventListener('touchcancel',function(){lastTouch=Date.now();if(draft&&drag){draft=drag.q;drag=null;schedule();}gesture=tap=null;hadMulti=false;});
if('ontouchstart' in window||navigator.maxTouchPoints>0){document.documentElement.className='touch';$('gestureHint').textContent='单指点选起点 · 双指右/下拖增加细分';}
$('photo').addEventListener('change',function(){var file=this.files&&this.files[0];this.value='';if(!file||busy)return;if(file.type&&file.type.indexOf('image/')!==0){status('请选择图片文件。');return;}var token=++importSeq;var img=new Image(),url=URL.createObjectURL(file);loading=true;$('save').disabled=true;status('正在读取图片…');img.onload=function(){try{if(token===importSeq){loadSource(img,img.naturalWidth,img.naturalHeight,/^image\/jpe?g$/i.test(file.type));status(src.width!==originalW||src.height!==originalH?'图片已导入 · 导出尺寸上限 '+src.width+' × '+src.height:'图片已导入');}}catch(err){status('图片处理失败，请尝试较小的图片。');}finally{URL.revokeObjectURL(url);if(token===importSeq){loading=false;$('save').disabled=!!draft;}}};img.onerror=function(){URL.revokeObjectURL(url);if(token===importSeq){loading=false;$('save').disabled=!!draft;status('无法读取此图片，请尝试 JPG 或 PNG。');}};img.src=url;});
function readBuild(o){var v=o&&o.miniToolEnv&&o.miniToolEnv.buildVersion;if((typeof v!=='number'&&typeof v!=='string')||!/^[1-9]\d{6,}$/.test(String(v)))return null;var n=Number(v);return Number.isSafeInteger(n)?Math.floor(n/1000):null;}
async function version(){var n=readBuild(window.xhs&&window.xhs.launchOptions);if(n!==null)return n;if(mini&&typeof mini.getLaunchOptions==='function'){try{return readBuild(await mini.getLaunchOptions());}catch(e){return null;}}return null;}
async function safeArea() {
  if (!mini || typeof mini.getWindowInfo !== 'function') return;
  var v = await version();
  if (v === null || v < 9490) return;
  try {
    var info = await mini.getWindowInfo();
    var buttons = info.menuButtons || {};
    var capsule = buttons.capsule;
    var hasCapsule = capsule && capsule.width > 0 && capsule.height > 0;
    var top = info.safeArea ? info.safeArea.top : 0;
    var rects = hasCapsule ? [capsule] : [buttons.back, buttons.me, buttons.share];
    rects.forEach(function (rect) {
      if (rect && rect.width > 0 && rect.height > 0) top = Math.max(top, rect.bottom);
    });

    var shell = document.querySelector('.shell');
    var left = parseFloat(window.getComputedStyle(shell).paddingLeft);
    var width = hasCapsule ? capsule.left - shell.getBoundingClientRect().left - left - 8 : 0;
    var placeBesideCapsule = width >= 136 && capsule.height >= 30;
    shell.classList.toggle('capsule-row', placeBesideCapsule);
    if (placeBesideCapsule) {
      shell.style.setProperty('--brand-left', left + 'px');
      shell.style.setProperty('--brand-width', width + 'px');
      shell.style.setProperty('--capsule-top', capsule.top + 'px');
      shell.style.setProperty('--capsule-height', capsule.height + 'px');
    }
    shell.style.paddingTop = (Math.max(0, top) + 8) + 'px';
    schedule();
  } catch (e) {
    // Keep the default layout when window information is unavailable.
  }
}
// Export directly from the source into a single output canvas. No full-size crop/temp/merged buffers.
function exportRender(input,out,w,h){
 out.width=w;out.height=h;var c=context(out);if(!c)throw new Error('无法创建导出画布');
 c.imageSmoothingEnabled=true;c.drawImage(input,0,0,w,h);if(state.mode==='none')return;
 var r=region(out),q=region(input),a=originFor(out,r),mx=state.mode==='x'||state.mode==='both',my=state.mode==='y'||state.mode==='both';
 function pieces(n,count,anchor,active){if(!active)return [{a:0,d:n,p:0,len:n,flip:false}];var b=boundaries(n,count,anchor),list=[];for(var i=0;i<b.length-1;i++){var v=b[i],d=b[i+1]-v,m=Math.ceil(d/2);list.push({a:v,d:d,p:v,len:m,flip:false});if(d-m)list.push({a:v,d:d,p:v+m,len:d-m,flip:true});}return list;}
 var xs=pieces(r.w,state.nx,a[0],mx),ys=pieces(r.h,state.ny,a[1],my);c.clearRect(r.x,r.y,r.w,r.h);
 for(var j=0;j<ys.length;j++)for(var i=0;i<xs.length;i++){var x=xs[i],y=ys[j];c.save();c.translate(r.x+x.p+(x.flip?x.len:0),r.y+y.p+(y.flip?y.len:0));c.scale(x.flip?-1:1,y.flip?-1:1);c.drawImage(input,q.x+x.a*q.w/r.w,q.y+y.a*q.h/r.h,x.d*q.w/r.w,y.d*q.h/r.h,0,0,x.len,y.len);c.restore();}
}
// Scan in small batches to preserve alpha without allocating a full-resolution ImageData.
function hasAlpha(input){if(opaqueHint)return false;var c=context(input);for(var y=0;y<input.height;y+=32){var data=c.getImageData(0,y,input.width,Math.min(32,input.height-y)).data;for(var i=3;i<data.length;i+=4)if(data[i]<255)return true;}return false;}
function encode(canvas,type,quality){return new Promise(function(resolve,reject){try{if(typeof canvas.toBlob==='function'){canvas.toBlob(function(blob){if(blob&&blob.size&&blob.type===type)resolve(blob);else reject(new Error('图片编码失败'));},type,quality);}else{var data=canvas.toDataURL(type,quality);if(data.indexOf('data:'+type+';base64,')!==0)throw new Error('图片编码失败');var raw=atob(data.split(',')[1]),bytes=new Uint8Array(raw.length);for(var i=0;i<raw.length;i++)bytes[i]=raw.charCodeAt(i);resolve(new Blob([bytes],{type:type}));}}catch(e){reject(e);}});}
function blobData(blob){return new Promise(function(resolve,reject){var reader=new FileReader();reader.onload=function(){resolve(reader.result);};reader.onerror=function(){reject(new Error('图片读取失败'));};reader.readAsDataURL(blob);});}
async function makeExport(out){
 var type=hasAlpha(src)?'image/png':'image/jpeg',w=src.width,h=src.height,lastError=null;
 for(var attempt=0;attempt<7;attempt++){
  try{exportRender(src,out,w,h);var qualities=type==='image/jpeg'?[.95,.88,.80,.72]:[undefined];
   for(var i=0;i<qualities.length;i++){var blob=await encode(out,type,qualities[i]);if(blob.size<=maxBytes)return {blob:blob,w:w,h:h,type:type};blob=null;}
   lastError=new Error('图片超过 5 MB');
  }catch(e){lastError=e;}
  out.width=out.height=1;var scale=.8,nw=Math.max(1,Math.floor(w*scale)),nh=Math.max(1,Math.floor(h*scale));if(nw===w&&nh===h)break;w=nw;h=nh;status('正在降低导出尺寸以控制内存和文件大小…');
 }
 throw lastError||new Error('无法生成符合大小限制的图片');
}
// The mini-tool saves through the native SDK; only standalone Web enables browser downloads.
async function save(){if(busy||!hasImage||draft||loading)return;busy=true;$('save').disabled=true;$('photo').disabled=true;status('正在生成图片…');var out=document.createElement('canvas');try{
 var v=null;if(mini){v=await version();if(v===null||v<9420||typeof mini.saveImageToPhotosAlbum!=='function')throw new Error('相册接口不可用，请更新小红书客户端。');}
 var exported=await makeExport(out);out.width=out.height=1;var detail=exported.w+' × '+exported.h+' · '+(exported.type==='image/png'?'PNG':'JPG')+' · '+(exported.blob.size/1048576).toFixed(2)+' MB'+(exported.w!==originalW||exported.h!==originalH?'（已等比例缩小）':'');
 if(mini){var data=await blobData(exported.blob),path=data;if(data.length>1500000){if(typeof mini.writeTempFile!=='function')throw new Error('大图保存需要更新小红书客户端。');var f=await mini.writeTempFile({data:data});if(!f||!f.filePath)throw new Error('临时文件生成失败。');path=f.filePath;}data=null;await mini.saveImageToPhotosAlbum({filePath:path});status('已保存到相册 · '+detail);}else{throw new Error('请在小红书客户端打开后保存。');}
 }catch(e){status('导出失败：'+(e.errMsg||e.message||'请检查相册权限后重试'));}finally{out.width=out.height=1;busy=false;$('save').disabled=false;$('photo').disabled=false;}}
$('save').addEventListener('click',save);window.addEventListener('resize',function(){schedule();safeArea();});safeArea();
// Bundled default photo; no remote requests.
function demo(){var img=new Image(),token=importSeq;img.onload=function(){if(token===importSeq)loadSource(img,img.naturalWidth,img.naturalHeight,true,true);};img.onerror=function(){if(token===importSeq)status('默认图片加载失败，请导入本地图片。');};img.src='./default.jpg';}
demo();
})();
