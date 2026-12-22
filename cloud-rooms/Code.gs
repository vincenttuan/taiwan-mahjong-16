const seats=['你','下家','對家','上家'], winds='東南西北', ranks='一二三四五六七八九', suits='萬筒條', flowers='春夏秋冬梅蘭菊竹'
const kind=id=>id>>2
const label=k=>k>=27?'東南西北中發白'[k-27]:ranks[k%9]+suits[Math.floor(k/9)]
const name=id=>id>=136?flowers[id-136]:label(kind(id))
const sorted=ids=>ids.slice().sort((a,b)=>a-b)
const allTypes=Array.from({length:34},(_,i)=>i)
function counts(ids){
 const c=new Uint8Array(34)
 for(const x of ids) c[kind(x)]++
 return c
}
function visible(v){
 const ids=v.hand.slice()
 for(const p of v.players){
   for(const d of p.river) if(d.to==null) ids.push(d.id)
   for(const m of p.melds) ids.push(...m.ids)
 }
 return counts(ids)
}
function shuffle(list,random){
 for(let i=list.length-1;i>0;i--){
   let j=Math.floor(random()*(i+1))
   ;[list[i],list[j]]=[list[j],list[i]]
 }
 return list
}

// Enumerate all valid closed decompositions. Negative codes encode triplets.
function splits(c,firstOnly=false){
 const result=[],groups=[]
 function walk(i,eye){
   if(firstOnly&&result.length)return
   while(i<34&&!c[i])i++
   if(i===34){
     if(eye!==-1)result.push({eye,groups:groups.slice()})
     return
   }
   if(eye===-1&&c[i]>=2){c[i]-=2;walk(i,i);c[i]+=2}
   if(c[i]>=3){c[i]-=3;groups.push(~i);walk(i,eye);groups.pop();c[i]+=3}
   if(i<27&&i%9<7&&c[i+1]&&c[i+2]){
     c[i]--;c[i+1]--;c[i+2]--;groups.push(i)
     walk(i,eye);groups.pop();c[i]++;c[i+1]++;c[i+2]++
   }
 }
 walk(0,-1)
 return result
}
function won(ids){
 return ids.length%3===2&&splits(counts(ids),true).length!==0
}

// Per-suit partial shapes. For equal meld/pair counts keep the most blocks.
// m * 32 + t * 2 + e, e is the reserved pair. No carry across 17 tiles.
const shapeCache=new Map()
function shapes(c,start,end){
 let i=start,key=start>=27?128:0
 for(;i<end;i++)key=key*5+c[i]
 if(shapeCache.has(key))return shapeCache.get(key)
 i=start
 while(i<end&&!c[i])i++
 if(i===end)return [0]
 const best=new Map()
 function branch(indices,delta){
   for(const j of indices)c[j]--
   for(const part of shapes(c,start,end)){
     if((part&delta&1)!==0)continue
     const code=part+delta,k=code&~30
     if(!best.has(k)||best.get(k)<code)best.set(k,code)
   }
   for(const j of indices)c[j]++
 }
 branch([i],0)
 if(c[i]>=2){branch([i,i],1);branch([i,i],2)}
 if(c[i]>=3)branch([i,i,i],32)
 if(start<27){
   if(i+1<end&&c[i+1])branch([i,i+1],2)
   if(i+2<end&&c[i+2]){
     branch([i,i+2],2)
     if(c[i+1])branch([i,i+1,i+2],32)
   }
 }
 const out=Array.from(best.values())
 if(shapeCache.size>60000)shapeCache.clear()
 shapeCache.set(key,out)
 return out
}
function distance(c,open=0){
 let best=10
 const sets=[shapes(c,0,9),shapes(c,9,18),shapes(c,18,27),shapes(c,27,34)]
 function mix(i,x){
   if(i===4){
     const m=(x>>5)+open,t=(x>>1)&15
     best=Math.min(best,10-2*m-Math.min(5-m,t)-(x&1))
     return
   }
   for(const s of sets[i])if(!(s&x&1))mix(i+1,x+s)
 }
 mix(0,0)
 return best
}
function effective(c,open,seen){
 const dist=distance(c,open),outs=[]
 let total=0
 for(const k of allTypes){
   if(seen[k]>=4)continue
   c[k]++
   if(distance(c,open)<dist){
     const left=4-seen[k]
     outs.push({k,left});total+=left
   }
   c[k]--
 }
 return {dist,outs,total}
}




function score(g,seat,from,tile,rob=false){
 const p=g.players[seat], self=from===seat, k=kind(tile)
 const hand=self?p.hand:p.hand.concat(tile), c=counts(hand)
 const full=counts(hand.concat(p.melds.flatMap(m=>m.ids)))
 const closed=p.melds.every(m=>m.type==='concealed')
 const door=(seat-g.dealer+4)%4,wind=Math.floor(g.round/4)
 const wait=[]
 c[k]--
 for(const i of allTypes)if(full[i]-(i===k?1:0)<4){
   c[i]++
   if(splits(c,true).length)wait.push(i)
   c[i]--
 }
 c[k]++
 let best
 for(const {eye,groups} of splits(c)){
   const tris=groups.filter(x=>x<0).map(x=>~x).concat(p.melds.filter(m=>m.type!=='chi').map(m=>kind(m.ids[0])))
   const lines=[]
   const add=(title,n)=>{if(n>0)lines.push({title,n})}
   if(self&&closed)add('門清一摸三',3)
   else if(self)add('自摸',1)
   else if(closed)add('門清',1)
   if(self&&g.kongDraw)add('槓上開花',1)
   if(rob)add('搶槓',1)
   if(g.wall.length===16)add(self?'海底撈月':'河底撈魚',1)
   for(const offset of [136,140]){
     const fs=p.flowers.filter(x=>x>=offset&&x<offset+4)
     if(fs.length===4)add('花槓',2)
     else if(fs.includes(offset+door))add('正花',1)
   }
   const windN=tris.filter(t=>t>=27&&t<31).length
   const dragonN=tris.filter(t=>t>=31).length
   if(windN===4)add('大四喜',16)
   else if(windN===3&&eye>=27&&eye<31)add('小四喜',8)
   else{
     if(tris.includes(27+wind))add('圈風 '+winds[wind],1)
     if(tris.includes(27+door))add('門風 '+winds[door],1)
   }
   if(dragonN===3)add('大三元',8)
   else if(dragonN===2&&eye>=31)add('小三元',4)
   else for(const t of tris)if(t>=31)add('三元牌 '+label(t),1)
   const colors=new Set(allTypes.filter(i=>full[i]&&i<27).map(i=>Math.floor(i/9)))
   const honors=full.slice(27).some(Boolean)
   if(!colors.size)add('字一色',8)
   else if(colors.size===1)add(honors?'混一色':'清一色',honors?4:8)
   if(tris.length===5)add('碰碰胡',4)
   const viaSequence=groups.some(x=>x>=0&&x<=k&&k<=x+2)
   const concealed=groups.filter(x=>x<0).length+p.melds.filter(m=>m.type==='concealed').length-
     Number(!self&&eye!==k&&!viaSequence&&groups.includes(~k))
   if(concealed>=3)add(['','','','三暗刻','四暗刻','五暗刻'][concealed],[0,0,0,2,5,8][concealed])
   if(!self&&p.melds.length===5&&p.melds.every(m=>m.type!=='concealed'))add('全求人',2)
   else if(wait.length===1)add('獨聽',1)
   if(!tris.length&&!self&&!honors&&!p.flowers.length&&wait.length>1)add('平胡',2)
   const tai=lines.reduce((n,x)=>n+x.n,0)
   if(!best||tai>best.tai)best={tai,lines,sets:[...p.melds.map(m=>m.ids.map(kind)),...groups.map(x=>x<0?[~x,~x,~x]:[x,x+1,x+2]),[eye,eye]]}
 }
 if(!best)throw Error('無法拆解胡牌')
 const delta=[0,0,0,0],payments=[]
 for(let i=0;i<4;i++)if(i!==seat&&(self||i===from)){
   const bonus=i===g.dealer||seat===g.dealer?1+2*g.streak:0
   const cost=(g.options?.base??30)+(g.options?.unit??10)*(best.tai+bonus)
   payments.push({i,bonus,cost})
   delta[i]-=cost;delta[seat]+=cost
 }
 return {...best,seat,from,tile,rob,delta,payments}
}




function evidence(v,i){
 const p=v.players[i],colors=[0,0,0],thrown=[0,0,0]
 for(const m of p.melds)if(m.ids.length&&kind(m.ids[0])<27)colors[Math.floor(kind(m.ids[0])/9)]++
 for(const d of p.river)if(kind(d.id)<27)thrown[Math.floor(kind(d.id)/9)]++
 const lead=colors.indexOf(Math.max(...colors))
 const bias=colors[lead]>0&&colors.every((x,j)=>j===lead||x===0)?lead:-1
 const late=p.river.slice(-3).filter(d=>d.fresh).length
 const heat=p.melds.length*0.55+late*0.23+(i===v.dealer?0.35:0)+p.river.length*0.046
 return {i,bias,colors,thrown,heat,late}
}
function readTable(v){
 return [3,2,1].map(offset=>{
   const i=(v.me+offset)%4,p=v.players[i],e=evidence(v,i)
   const {bias,colors,late,thrown}=e
   const top=thrown.indexOf(Math.max(...thrown))
   let fact=p.melds.length+' 組副露，已打 '+p.river.length+' 張'
   let tip=offset===1?'你打的數牌，只有下家能吃。':offset===2?'對家不能吃你的牌，仍能碰、槓或胡。':'留意他打的數牌，有機會吃進。'
   let focus=null
   if(bias>=0){
     focus=bias
     fact=colors[bias]+' 組'+suits[bias]+'子副露，打過 '+thrown[bias]+' 張'+suits[bias]+'子'
     tip=colors[bias]>=2?'可能在做'+suits[bias]+'子牌，先留意同花色中張。':'單憑一組還看不出是否做大牌。'+tip
   }else if(thrown[top]>=3){
     fact='已打 '+thrown[top]+' 張'+suits[top]+'子，'+p.melds.length+' 組副露'
     focus=top
     tip='可能在整理這門牌，不能當成安全牌。'
   }
   if(late===3||p.melds.length>=3){
     if(late===3)fact+='，連三張摸打'
     tip='可能已接近聽牌。'+(bias>=0?'小心'+suits[bias]+'子，仍需防其他花色。':'先檢查沒出現過的中張。')
   }
   return {...e,fact,tip,focus}
 })
}
function danger(v,k,seen,intel){
 let peak=0,who=null
 for(const e of intel){
   const suit=Math.floor(k/9),mid=k<27&&k%9>=2&&k%9<=6
   const tossed=v.players[e.i].river.some(d=>kind(d.id)===k)
   let x=(0.6+e.heat)*(mid?1.3:k>=27?0.8:1)
   if(e.bias===suit)x+=0.62*e.colors[suit]
   if(tossed)x*=0.72
   if(e.i===(v.me+1)%4&&k<27)x+=0.28
   x*=k>=27?[1,1,0.62,0.29,0][seen[k]]:1-0.08*(seen[k]-1)
   if(x>peak){peak=x;who=e.i}
 }
 return {risk:peak,who,level:peak>=3.6?'偏高':peak>=2?'中等':'較低'}
}
function shapeValue(c,k,role){
 const near=d=>k<27&&Math.floor(k/9)===Math.floor((k+d)/9)&&c[k+d]
 let retain=4*(c[k]-1)+(near(-1)?2:0)+(near(1)?2:0)+(near(-2)?1:0)+(near(2)?1:0)
 if(k>=31)retain+=0.35
 if(k<27&&k%9>0&&k%9<8)retain+=0.4
 if(role==='value'&&k<27){
   for(let i=k-k%9;i<k-k%9+9;i++)retain+=c[i]*0.28
 }
 return retain
}
function discardOptions(v,full,role='balanced'){
 const c=counts(v.hand),open=v.players[v.me].melds.length,seen=visible(v)
 const intel=[1,2,3].map(j=>evidence(v,(v.me+j)%4))
 const list=[]
 for(const k of allTypes)if(c[k]){
   const keep=shapeValue(c,k,role)
   c[k]--
   const info=full?effective(c,open,seen):{dist:distance(c,open),total:0}
   if(!full&&info.dist===0)Object.assign(info,effective(c,open,seen))
   c[k]++
   const risk=danger(v,k,seen,intel)
   const weight=full?(v.remaining<18?3:1.2):v.options.level==='medium'?(role==='balanced'?1.6:0.62):0.15
   // A structurally ready hand can still be dead when every out is accounted for.
   const dead=info.dist===0&&info.total===0
   const cost=info.dist*100+(dead?112:0)-info.total+keep*(full?0.12:1)+risk.risk*weight
   list.push({k,...info,...risk,cost})
 }
 return list.sort((a,b)=>a.cost-b.cost||b.total-a.total||a.k-b.k)
}
function afterCall(v,a){
 const hand=v.hand.filter(x=>!a.ids.includes(x))
 const players=v.players.map((p,i)=>({...p,river:p.river.map(d=>d.id===v.last.id?{...d,to:v.me}:d),
   melds:i===v.me?p.melds.concat({type:a.type,ids:a.ids.concat(v.last.id)}):p.melds}))
 return {...v,players,hand}
}
function calls(v,full,role){
 const n=v.players[v.me].melds.length,c=counts(v.hand)
 const base=full?effective(c,n,visible(v)):{dist:distance(c,n)}
 const options=[]
 for(const a of v.legal){
   if(a.type==='pass')options.push({a,...base,cost:base.dist*100-(base.total||0)})
   if(['chi','pong','kong'].includes(a.type)){
     const next=afterCall(v,a)
     const change=a.type==='kong'?effective(counts(next.hand),n+1,visible(next)):discardOptions(next,full,role)[0]
     const tax=role==='speed'?-1:role==='value'&&a.type==='chi'?18:4
     const bonus=kind(a.ids[0])>=31?6:a.type==='kong'?5:0
     options.push({a,...change,cost:change.dist*100-(change.total||0)+tax-bonus})
   }
 }
 return options.sort((a,b)=>a.cost-b.cost)
}
function bot(v,role){
 const win=v.legal.find(x=>x.type==='win')
 if(win)return win
 if(v.phase!=='turn')return calls(v,false,role)[0].a
 const kong=v.legal.find(x=>['added','concealed'].includes(x.type))
 if(kong&&v.remaining>1){
   const after=v.hand.filter(x=>!kong.ids.includes(x))
   const dist=distance(counts(after),v.players[v.me].melds.length+Number(kong.type==='concealed'))
   if(dist<=distance(counts(v.hand),v.players[v.me].melds.length))return kong
 }
 const best=discardOptions(v,false,role)[0]
 const moves=v.legal.filter(x=>x.type==='discard'&&kind(x.ids[0])===best.k)
 return moves.find(x=>x.ids[0]===v.drawn)||moves[0]
}
const steps=n=>n<0?'已胡牌':n===0?'聽牌':n+' 向聽'
function analyse(v){
 const intel=readTable(v),seen=visible(v)
 const win=v.legal.find(a=>a.type==='win')
 const own=v.phase==='turn'&&v.me===v.turn
 const list=own?discardOptions(v,true):v.phase==='end'?[]:calls(v,true,'balanced')
 const best=list[0]
 let title='',reason=''
 if(win){
   title=own?'可以自摸':'可以胡牌'
   reason=own?'現在自摸，三家各自支付。':'胡牌機會已出現。若放棄，過水期間無法胡別人。'
 }else if(own&&best){
   title='建議打'+label(best.k)
   const alt=list.find(x=>x.dist===best.dist&&x.total<best.total)
   const safer=list.filter(x=>x.dist<=best.dist+1&&x.total>0).sort((a,b)=>a.risk-b.risk)[0]
   const k=best.k
   const c=counts(v.hand)
   const lone=c[k]===1&&(k>=27||!allTypes.some(t=>c[t]&&t!==k&&Math.floor(t/9)===Math.floor(k/9)&&Math.abs(t-k)<=2))
   if(!best.total)reason='這個牌形的有效進張都已看見，考慮換搭。'
   else if(best.dist===0)reason='聽'+best.outs.map(o=>label(o.k)+'（未見 '+o.left+' 張）').join('、')+'。'
   else if(list.some(x=>x.dist===0&&!x.total))reason='原本的胡張已全部看見，建議換聽。'
   else if(lone)reason=label(k)+(k>=27?'是單張字牌，不能接順子。':'前後兩格內沒有同門牌，較難接成順子。')
   else reason='保留能湊順子或對子的搭子。'
   if(alt&&best.dist>0)reason+='同樣是'+steps(best.dist)+'，比打'+label(alt.k)+'多 '+(best.total-alt.total)+' 張有效進張。'
   if(best.level==='偏高'&&safer&&safer.risk+0.5<best.risk)reason+='想防'+seats[best.who]+'，可改打'+label(safer.k)+'（'+steps(safer.dist)+'）。'
   else if(best.k>=27&&seen[best.k]>=3)reason+='這張字牌已知至少三張，較難被碰。'
   const kong=v.legal.find(x=>['added','concealed'].includes(x.type))
   if(kong){
     const n=v.players[v.me].melds.length+Number(kong.type==='concealed')
     const d=distance(counts(v.hand.filter(id=>!kong.ids.includes(id))),n)
     reason+=' '+(kong.type==='added'?'加槓可能被搶胡。':'暗槓保留門清。')+'補牌前為'+steps(d)+'。'
   }
 }else if(best){
   title='建議'+({pass:'過',chi:'吃',pong:'碰',kong:'明槓'})[best.a.type]+(best.a.type==='chi'?'（用'+best.a.ids.map(id=>label(kind(id))).join('、')+'）':'')
   const pass=list.find(x=>x.a.type==='pass')
   reason=best===pass?'保留牌形，這次叫牌的速度收益有限。':'原本'+steps(pass.dist)+'，'+(best.k==null?'槓後補牌前':'叫牌後打'+label(best.k))+'可到'+steps(best.dist)+'。'
 }
 return {seen,intel,list,best,title,reason}
}





const player=()=>({hand:[],melds:[],flowers:[],river:[],water:false})
function event(g,i,text,id=null){
 g.events.push({i,text,id})
}
function deal(options={},rng=Math.random,prev=null){
 const g={options,players:Array.from({length:4},player),events:[],wall:shuffle(Array.from({length:144},(_,i)=>i),rng),
   roles:['balanced',...shuffle(['speed','value','balanced'],rng)],scores:prev?.scores.slice()||[0,0,0,0],
   round:prev?.result.next.round??0,streak:prev?.result.next.streak??0,dealer:prev?.result.next.dealer??Math.floor(rng()*4),
   phase:'turn',last:null,drawn:null,kongDraw:false,result:null,number:(prev?.number||0)+1}
 g.turn=g.dealer
 for(let j=0;j<64;j++)g.players[(g.dealer+j)%4].hand.push(g.wall.shift())
 const first=g.wall.shift()
 g.players[g.dealer].hand.push(first)
 for(let n=0;n<4;n++){
   const i=(g.dealer+n)%4,p=g.players[i]
   for(let j=0;j<p.hand.length;j++){
     while(p.hand[j]>=136){
       p.flowers.push(p.hand[j]);p.hand[j]=g.wall.pop()
     }
   }
 }
 g.drawn=g.players[g.dealer].hand.slice(-1)[0]
 event(g,g.dealer,'做莊，先出牌')
 return g
}
function finish(g,result){
 const stay=result.draw||result.seat===g.dealer
 const next={round:g.round+Number(!stay),streak:stay?g.streak+1:0,dealer:(g.dealer+Number(!stay))%4}
 result.next=next
 result.complete=g.options.length!=='match'||next.round>=16
 g.result=result;g.phase='end'
 g.scores=g.scores.map((x,i)=>x+result.delta[i])
 event(g,result.draw?-1:result.seat,result.draw?'流局':result.seat===result.from?'自摸':result.rob?'搶槓胡':'胡牌',result.tile)
}
function draw(g,i,kong=false){
 const p=g.players[i]
 g.turn=i;g.kongDraw=kong;g.drawn=null;g.phase='turn'
 let tail=kong
 while(g.wall.length>16){
   const id=tail?g.wall.pop():g.wall.shift()
   if(id>=136){p.flowers.push(id);event(g,i,'補花',id);tail=true;continue}
   p.hand.push(id);g.drawn=id
   return
 }
 finish(g,{draw:true,delta:[0,0,0,0]})
}
function take(p,id){
 const j=p.hand.indexOf(id)
 if(j<0)throw Error('缺牌')
 p.hand.splice(j,1)
}
const actions={chi:'吃',pong:'碰',kong:'明槓',added:'加槓',concealed:'暗槓',win:'胡',pass:'過',discard:'打出',next:'下一手'}
function choices(g,i){
 const p=g.players[i],h=p.hand,out=[],matching=k=>h.filter(x=>kind(x)===k)
 const add=(type,ids=[])=>out.push({type,ids,choiceId:type+'-'+ids.join('.')})
 if(g.phase==='end'){
   if(i===0&&!g.result.complete)add('next')
 }else if(g.phase==='turn'){
   if(i!==g.turn)return []
   if(g.drawn!=null){
     if(won(h))add('win')
     if(g.wall.length>16){
       for(const k of new Set(h.map(kind))){
         const ids=matching(k)
         if(ids.length===4)add('concealed',ids)
         if(p.melds.some(m=>m.type==='pong'&&kind(m.ids[0])===k))add('added',[ids[0]])
       }
     }
   }
   for(const id of sorted(h))add('discard',[id])
 }else if(i!==g.last.i){
   const {id,i:source}=g.last,k=kind(id)
   if(!p.water&&won(h.concat(id)))add('win')
   if(g.phase==='claim'&&g.wall.length>16){
     const same=matching(k)
     if(same.length===3)add('kong',same)
     if(same.length>=2)add('pong',same.slice(0,2))
     if((source+1)%4===i&&k<27)for(let a=k-2;a<=k;a++){
       if(a<0||a%9>6)continue
       const ids=[a,a+1,a+2].filter(t=>t!==k).map(t=>matching(t)[0])
       if(ids.every(x=>x!=null))add('chi',ids)
     }
   }
   if(out.length)add('pass')
 }
 return out
}
// Only this projection can be read by a player, a bot or the coach.
function view(g,i=0,legal=choices(g,i)){
 return {me:i,hand:g.players[i].hand.slice(),water:g.players[i].water,
   drawn:i===g.turn?g.drawn:null,turn:g.turn,phase:g.phase,remaining:g.wall.length-16,
   number:g.number,options:{length:g.options.length,level:g.options.level},round:g.round,streak:g.streak,dealer:g.dealer,
   scores:g.scores.slice(),last:g.last&&{...g.last},result:g.result,legal,events:g.events.slice(),
   players:g.players.map(p=>({size:p.hand.length,flowers:p.flowers.slice(),
    river:p.river.map(d=>({...d})),melds:p.melds.map(m=>({type:m.type,from:m.from,ids:m.type==='concealed'&&p!==g.players[i]?[]:m.ids.slice()}))}))}
}
function play(g,a){
 const i=g.turn,p=g.players[i],id=a.ids[0]
 if(a.type==='win')return finish(g,score(g,i,i,g.drawn))
 if(a.type==='discard'){
   take(p,id)
   const fresh=g.drawn===id
   if(g.drawn!=null)p.water=false
   p.river.push({id,fresh})
   g.last={i,id};g.phase='claim';g.drawn=null
   event(g,i,fresh?'摸打':'打出',id)
 }else if(a.type==='concealed'){
   for(const x of a.ids)take(p,x)
   p.melds.push({type:'concealed',from:i,ids:a.ids})
   event(g,i,'暗槓')
   draw(g,i,true)
 }else if(a.type==='added'){
   g.phase='rob';g.last={i,id};g.drawn=null
   event(g,i,'加槓',id)
 }else throw Error('錯誤操作')
}
const priority={win:3,kong:2,pong:2,chi:1,pass:0}
function settle(g,human,picks=null){
 const {i:source,id}=g.last
 let winner=null,seat=-1
 for(let j=1;j<=3;j++){
   const i=(source+j)%4,opts=choices(g,i)
   if(!opts.length)continue
   const pick=picks?picks[i]:i===0?human:bot(view(g,i,opts),g.roles[i])
   if(!pick)throw Error('等待選擇')
   if(pick.type!=='win'&&opts.some(x=>x.type==='win'))g.players[i].water=true
   if(priority[pick.type]>(winner?priority[winner.type]:0)){winner=pick;seat=i}
 }
 if(winner?.type==='win')return finish(g,score(g,seat,source,id,g.phase==='rob'))
 if(g.phase==='rob'){
   const p=g.players[source]
   take(p,id)
   const meld=p.melds.find(m=>m.type==='pong'&&kind(m.ids[0])===kind(id))
   meld.type='added';meld.ids.push(id)
   return draw(g,source,true)
 }
 if(!winner)return draw(g,(source+1)%4)
 const p=g.players[seat]
 for(const x of winner.ids)take(p,x)
 g.players[source].river.slice(-1)[0].to=seat
 p.melds.push({type:winner.type,ids:sorted(winner.ids.concat(id)),from:source})
 event(g,seat,actions[winner.type]+seats[source]+'的',id)
 g.phase='turn';g.turn=seat;g.drawn=null;g.kongDraw=false
 if(winner.type==='kong')draw(g,seat,true)
}
// Drive all forced transitions, stopping before *any* human decision.
function advance(g,input=null,onFrame=null){
 for(let guard=0;guard<400;guard++){
   if(g.phase==='end')return g
   const legal=choices(g,0)
   if(legal.length&&!input)return g
   const a=input&&legal.find(x=>x.choiceId===input.choiceId&&x.type===input.type)
   if(input&&!a)throw Error('無效選項')
   input=null
   const before=g.events.length
   if(g.phase==='turn')play(g,g.turn===0?a:bot(view(g,g.turn),g.roles[g.turn]))
   else settle(g,a)
   if(onFrame)onFrame(g,g.events.length>before)
 }
 throw Error('回合超出上限')
}






const twDay=ms=>new Date(ms+28800000).toISOString().slice(0,10)
function stamp(user,now){
 if(user.day===twDay(now))return 0
 user.day=twDay(now);user.coins+=150
 return 150
}
function seatUser(user){
 return {uid:user.uid,nick:String(user.nick||'牌友').replace(/[^a-zA-Z0-9\u3400-\u9fff _-]/g,'').trim().slice(0,10)||'牌友',coins:user.coins}
}
function newRoom(code,owner,x){
 const high=x.base===300
 return {code,people:[seatUser(owner),null,null,null],owner:owner.uid,seq:0,rev:1,
  opt:{base:high?300:50,unit:high?100:20,limit:[1,4,8].includes(x.limit)?x.limit:4,seconds:[25,45,90].includes(x.seconds)?x.seconds:45,coach:x.coach!==false,level:'medium',length:'single'}}
}
const indexOfSeat=(r,uid)=>r.people.findIndex(p=>p&&p.uid===uid&&!p.left)
function capCosts(r){
 const g=r.g,t=g.result
 for(const pay of t.payments||[]){
   const p=r.people[pay.i]
   if(!p)continue
   const cut=Math.max(0,pay.cost-p.start)
   pay.cost-=cut
   t.delta[pay.i]+=cut;t.delta[t.seat]-=cut
   g.scores[pay.i]+=cut;g.scores[t.seat]-=cut
 }
 r.people.forEach((p,i)=>{if(p)p.coins+=t.delta[i]})
 t.complete=g.number>=r.opt.limit
}
function pump(r,now,expired=false){
 const g=r.g
 for(let j=0;j<500;j++){
   if(g.result){capCosts(r);r.deadline=0;return}
   const lists=g.players.map((_,i)=>choices(g,i))
   const human=i=>r.people[i]&&!r.people[i].left
   if(!expired&&lists.some((a,i)=>a.length&&human(i)&&!r.picks[i])){
     if(!r.deadline)r.deadline=now+(g.phase==='turn'?r.opt.seconds:15)*1000
     return
   }
   const picks=lists.map((a,i)=>a.length?r.picks[i]||bot(view(g,i,a),g.roles[i]):null)
   if(g.phase==='turn')play(g,picks[g.turn])
   else settle(g,null,picks)
   r.picks={};r.seq++;r.deadline=0;expired=false
 }
 throw Error('回合超出上限')
}
function moveRoom(r,user,x,now=Date.now(),rng=Math.random){
 const i=indexOfSeat(r,user?.uid),g=r.g,playing=g&&!g.result
 if(x.op==='tick'){
   if(!playing||!r.deadline||now<r.deadline)return false
   pump(r,now,true)
 }else if(x.op==='join'){
   if(i>=0)return false
   if(!r.owner||playing||g?.result?.complete)throw Error('本手已開打，請等牌主開下一手或新桌')
   const idx=r.people.findIndex(p=>!p||p.left)
   if(idx<0)throw Error('本桌已滿')
   if(user.coins<r.opt.base)throw Error('雀幣不足一底，可回單機練習')
   r.people[idx]=seatUser(user)
   if(g){g.scores[idx]=0;r.people[idx].joinedAfter=g.number}
 }else{
   if(i<0)throw Error('尚未入座')
   if(x.op==='leave'){
     if(playing)r.people[i].left=true
     else r.people[i]=null
     if(user.uid===r.owner)r.owner=r.people.find(p=>p&&!p.left)?.uid||null
     if(playing)pump(r,now)
   }else if(x.op==='start'){
     if(user.uid!==r.owner||playing||g?.result.complete||x.seq!==r.seq)throw Error('請由牌主開始')
     for(const p of r.people)if(p&&!p.left&&p.coins<r.opt.base)throw Error('有牌友不足一底，請先離桌')
     r.people=r.people.map(p=>!p||p.left?null:{...p,start:p.coins})
     r.g=deal(r.opt,rng,g);r.seq++;r.picks={};r.deadline=0
     pump(r,now)
   }else if(x.op==='act'){
     if(!playing||x.seq!==r.seq||r.picks[i]||now>=r.deadline)throw Error('本次選擇已結束')
     const a=choices(g,i).find(a=>a.choiceId===x.choiceId)
     if(!a)throw Error('無效操作')
     r.picks[i]=a;pump(r,now)
   }else throw Error('未知操作')
 }
 r.rev++
 return true
}
function roomView(r,uid,now=Date.now()){
 const i=indexOfSeat(r,uid),g=r.g
 const out={code:r.code,opt:{...r.opt},rev:r.rev,seq:r.seq,host:uid===r.owner,member:i>=0,number:g?.number||0,
  playing:!!g&&!g.result,done:!!g?.result?.complete,count:r.people.filter(p=>p&&!p.left).length,
  owner:r.people.find(p=>p&&p.uid===r.owner)?.nick||'牌友',wait:Math.max(0,(r.deadline||0)-now)}
 if(i<0)return out
 out.coins=r.people[i].coins
 const rotate=a=>a.slice(i).concat(a.slice(0,i))
 const rel=n=>n==null||n<0?n:(n+4-i)%4
 out.names=rotate(r.people.map(p=>p&&!p.left?p.nick:null))
 if(!g||r.people[i].joinedAfter===g.number)return out
 const v=view(g,i,g.result||r.picks[i]?[]:choices(g,i))
 v.me=0;v.players=rotate(v.players);v.scores=rotate(v.scores);v.dealer=rel(v.dealer);v.turn=rel(v.turn)
 if(v.last)v.last.i=rel(v.last.i)
 v.events=v.events.map(e=>({...e,i:rel(e.i),text:e.text.replace(/你|上家|對家|下家/g,s=>seats[rel(seats.indexOf(s))])}))
 for(const p of v.players){
   for(const m of p.melds)m.from=rel(m.from)
   for(const d of p.river)if(d.to!=null)d.to=rel(d.to)
 }
 if(g.result){
   const t=g.result
   v.result={...t,seat:rel(t.seat),from:rel(t.from),delta:rotate(t.delta),payments:t.payments?.map(p=>({...p,i:rel(p.i)})),next:{...t.next,dealer:rel(t.next.dealer)}}
 }
 out.v=v
 return out
}

// Dedicated Apps Script web app (V8). Never combine with the standalone Code.gs.
const jsonResponse=data=>ContentService.createTextOutput(JSON.stringify(data)).setMimeType(ContentService.MimeType.JSON)
const authStore=()=>CacheService.getScriptCache()
const uniqueId=()=>Utilities.getUuid().replace(/-/g,'')
const userKey=uid=>'account.'+uid
function verifyLine(idToken,channel,now){
 if(!/^\d{6,14}$/.test(channel||'')||typeof idToken!=='string'||idToken.length>5000)throw Error('LINE 登入尚未設定')
 const response=UrlFetchApp.fetch('https://api.line.me/oauth2/v2.1/verify',{
   method:'post',payload:{id_token:idToken,client_id:channel},muteHttpExceptions:true,followRedirects:false
 })
 if(response.getResponseCode()!==200)throw Error('LINE 驗證失敗')
 const data=JSON.parse(response.getContentText())
 if(data.iss!=='https://access.line.me'||String(data.aud)!==channel||!(data.exp>now/1000)||!/^U[a-f0-9]{32}$/i.test(data.sub))throw Error('LINE 憑證無效')
 return {uid:data.sub,nick:data.name||'牌友'}
}
function gasRandom(){
 let values=[]
 return ()=>{
   if(!values.length)values=uniqueId().match(/.{8}/g).map(x=>parseInt(x,16)/4294967296)
   return values.pop()
 }
}
function packedRoom(r){
 const data=Utilities.base64Encode(Utilities.gzip(Utilities.newBlob(JSON.stringify(r))).getBytes())
 if(data.length>9000)throw Error('牌桌資料超量')
 return data
}
function unpackRoom(s){
 return JSON.parse(Utilities.ungzip(Utilities.newBlob(Utilities.base64Decode(s),'application/x-gzip')).getDataAsString('UTF-8'))
}
function accountView(u,now){
 return {nick:u.nick,day:u.day,coins:u.coins,today:twDay(now),room:u.room||''}
}
function handleCloud(x,store,cache,verified,now){
 const op=x.op,account=id=>JSON.parse(store.getProperty(userKey(id))||'null')
 if(op==='login'){
   if(!verified)throw Error('登入失敗')
   const uid=verified.uid
   const u=account(uid)||{uid,coins:2000,day:''}
   u.nick=seatUser(verified).nick
   store.setProperty(userKey(uid),JSON.stringify(u))
   const token=uniqueId()+uniqueId()
   cache.put('session.'+token,uid,14400)
   return {token,...accountView(u,now)}
 }
 const uid=/^[a-f0-9]{64}$/.test(x.token||'')?cache.get('session.'+x.token):null
 const u=uid?account(uid):null
 if(!u&&op!=='read')throw Error('登入已失效，請重新登入')
 if(op==='me')return accountView(u,now)
 const readRoom=code=>{
   if(!/^Z[2-9A-HJ-NP-Z]{11}$/.test(code))throw Error('桌號無效')
   const value=store.getProperty('room.'+code)
   return value?unpackRoom(value):null
 }
 if(u?.room&&['create','join','stamp'].includes(op)){
   const old=readRoom(u.room)
   if(old&&old.until>now&&old.owner&&!old.g?.result?.complete){
     if(op==='join'&&u.room===x.code)return roomView(old,uid,now)
     throw Error('請先回到原桌或離桌')
   }
   u.room=null
 }
 if(op==='stamp'){
   stamp(u,now);store.setProperty(userKey(uid),JSON.stringify(u));return accountView(u,now)
 }
 let r,changed=false,wasSettled=false
 if(op==='create'){
   if(u.coins<(x.base===300?300:50))throw Error('雀幣不足')
   const rng=gasRandom()
   let code
   do{code='Z'+Array.from({length:11},()=>'23456789ABCDEFGHJKLMNPQRSTUVWXYZ'[Math.floor(rng()*32)]).join('')}while(readRoom(code))
   r=newRoom(code,u,x);changed=true
 }else{
   r=readRoom(x.code)
   if(!r||r.until<now||!r.owner)throw Error('邀請已失效')
   wasSettled=!!r.g?.result
   changed=moveRoom(r,u,{op:'tick'},now)
   if(!changed&&op!=='read'){
     if(!['start','join','leave','act'].includes(op))throw Error('操作無效')
     changed=moveRoom(r,u,x,now,gasRandom())
   }
 }
 if(changed){
   const updates={}
   r.until=now+4*3600000
   const settled=!!r.g?.result
   for(const p of r.people)if(p){
     const a=account(p.uid)
     if(!a||a.room!==r.code&&!(p.uid===uid&&['create','join'].includes(op)))continue
     if(!p.left||!p.paid){
       if(settled&&!wasSettled)a.coins=p.coins
       a.room=r.g?.result?.complete||p.left&&settled?null:r.code
       if(p.left&&settled)p.paid=true
       updates[userKey(p.uid)]=JSON.stringify(a)
     }
   }
   if(op==='leave'&&u.room===r.code&&!r.people.some(p=>p?.uid===uid)){
     u.room=null;updates[userKey(uid)]=JSON.stringify(u)
   }
   updates['room.'+r.code]=packedRoom(r)
   store.setProperties(updates)
 }
 return roomView(r,uid,now)
}
function doPost(e){
 try{
   if(!e?.postData?.contents||e.postData.contents.length>7000)throw Error('無效請求')
   const x=JSON.parse(e.postData.contents),store=PropertiesService.getScriptProperties()
   const verified=x.op==='login'?verifyLine(x.idToken,store.getProperty('LINE_CHANNEL_ID'),Date.now()):null
   const lock=LockService.getScriptLock()
   if(!lock.tryLock(4000))throw Error('連線忙碌，請再試')
   try{return jsonResponse(handleCloud(x,store,authStore(),verified,Date.now()))}
   finally{lock.releaseLock()}
 }catch(e){
   return jsonResponse({error:/^[\u3400-\u9fffLINE， ]+$/.test(e.message)?e.message:'無法處理，請稍後再試'})
 }
}
function purgeExpiredRooms(){
 const lock=LockService.getScriptLock()
 if(!lock.tryLock(3000))return
 try{
   const store=PropertiesService.getScriptProperties()
   for(const k of store.getKeys())if(k.startsWith('room.')&&unpackRoom(store.getProperty(k)).until<Date.now())store.deleteProperty(k)
 }finally{lock.releaseLock()}
}
