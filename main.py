import json,os,urllib.request as u
E=os.environ["MAKEFUN_ENV_URL"]
A=0x0101010101010101;M=(1<<64)-1;F=A<<7;NH=M^F;NA=M^A;GH=M^(F|(F>>1));CB=M^(A|(A<<1))
PM=[0]*64;PK=[0]*64
for s in range(64):
 r=s//8;f=s%8;v=[0,0,2,4,7,11,16,0][r]
 if 2<=r<=5 and 2<=f<=5:v+=3
 if f==0 or f==7:v-=1
 if r==0:v+=8 if f in(2,6)else 4 if f==4 else 0
 PM[s]=v;PK[s]=3*(min(f,7-f)+min(r,7-r))-6
CR=(255<<56,255);TT={};ND=[0];CP=16000;AB=999999;H=[0]*8192
class X(Exception):pass
def jp(a,s,g,o,t,k,m,d):
 n=0;r=s//8;f=s%8
 for dr,df in((1,1),(1,-1),(-1,1),(-1,-1)):
  if not g and dr!=1-2*d:continue
  x,y=r+dr,f+df
  if 0<=x<8 and 0<=y<8:
   h=x*8+y;x2,y2=r+2*dr,f+2*df
   if 0<=x2<8 and 0<=y2<8:
    l=x2*8+y2
    if not(o>>l)&1 and(t>>h)&1:
     n=1
     if not g and(CR[d]>>l)&1:m.append((a,l,k|(1<<h),1))
     else:jp(a,l,g,o&~(1<<h),t&~(1<<h),k|(1<<h),m,d)
 if not n and k:m.append((a,s,k,0))
def gn(b,w,k,d):
 u=b if d==0 else w;t=w if d==0 else b;o=b|w;e=u&k;n=u&~k;p=M&~o;m=[]
 K=e&(t>>9)&(p>>18)&GH|e&(t>>7)&(p>>14)&CB|e&(t<<7)&(p<<14)&GH|e&(t<<9)&(p<<18)&CB
 c=K|(n&(t>>9)&(p>>18)&GH|n&(t>>7)&(p>>14)&CB)if d==0 else K|(n&(t<<7)&(p<<14)&GH|n&(t<<9)&(p<<18)&CB)
 x=c
 while x:
  l=x&-x;s=l.bit_length()-1;x^=l;jp(s,s,1 if(k>>s)&1 else 0,o&~l,t,0,m,d)
 if m:return m
 L=[(n,9,NH),(n,7,NA)]if d==0 else[(n,-7,NH),(n,-9,NA)]
 for u2,s2,f2 in L+[(e,9,NH),(e,7,NA),(e,-7,NH),(e,-9,NA)]:
  y=(((u2&f2)<<s2 if s2>0 else(u2&f2)>>-s2)&p)
  while y:
   l=y&-y;q=l.bit_length()-1;y^=l;f=q-s2
   m.append((f,q,0,(CR[d]>>q)&1 and not(k>>f)&1))
 return m
def mk(b,w,k,d,m):
 f,t,p,n=m
 if d==0:b^=(1<<f)|(1<<t);w&=~p
 else:w^=(1<<f)|(1<<t);b&=~p
 g=(k>>f)&1;k=k&~p&~(1<<f)
 if g or n:k|=1<<t
 return b,w,k
def ev(b,w,k,d):
 a=0;p=0;n=0;x=b
 while x:
  l=x&-x;q=l.bit_length()-1;x^=l;n+=1
  if(k>>q)&1:a+=130;p+=PK[q]
  else:a+=100;p+=PM[q]
 x=w
 while x:
  l=x&-x;q=l.bit_length()-1;x^=l;n+=1
  if(k>>q)&1:a-=130;p-=PK[63-q]
  else:a-=100;p-=PM[63-q]
 s=a+p+a*(24-n)//96
 return s if d==0 else -s
def sr(b,w,k,d,e,al,be,pl,q,qd):
 if q>=40:return 0
 ND[0]+=1
 if ND[0]>CP:raise X
 y=(b,w,k,d,q);t=TT.get(y)
 if t and t[0]>=e and(t[1]==0 or(t[1]==1 and t[2]>=be)or(t[1]==2 and t[2]<=al)):return t[2]
 mv=gn(b,w,k,d)
 if not mv:return -100000+pl
 if e<=0:
  cp=[m for m in mv if m[2]]
  if not cp or qd<=0:return ev(b,w,k,d)
  bs=-AB
  for m in sorted(cp,key=lambda m:(-m[2].bit_count(),-m[3])):
   nb,nw,nk=mk(b,w,k,d,m)
   s=-sr(nb,nw,nk,1-d,0,-be,-al,pl+1,0,qd-1)
   if s>bs:bs=s
   if bs>=be:return bs
   if bs>al:al=bs
  return bs
 ao=al;bs=-AB;bm=None
 for m in sorted(mv,key=lambda m:-(999999*(t is not None and m==t[3])+m[2].bit_count()*64+m[3]*32+min(H[d*4096+m[0]*64+m[1]],512))):
  nb,nw,nk=mk(b,w,k,d,m)
  s=-sr(nb,nw,nk,1-d,e-1,-be,-al,pl+1,0 if m[2] else q+1,qd)
  if s>bs:bs=s;bm=m
  if bs>=be:
   H[d*4096+m[0]*64+m[1]]+=e*e
   break
  if bs>al:al=bs
 TT[y]=(e,0 if bs>ao and bs<be else 1 if bs>=be else 2,bs,bm)
 return bs
def ch(b,w,k,d,lg,q,pl):
 ms=[]
 for s in lg:
  sq=[(ord(s[i+1])-49)*8+ord(s[i])-97 for i in range(0,len(s),2)]
  cp=0
  for a,bb in zip(sq,sq[1:]):
   if abs(bb//8-a//8)==2:cp|=1<<((a//8+bb//8)//2*8+(a%8+bb%8)//2)
  ms.append((sq[0],sq[-1],cp,(CR[d]>>sq[-1])&1 and not(k>>sq[0])&1))
 if len(ms)==1:return lg[0]
 if len(TT)>300000:TT.clear()
 bi=0;bd=1;ND[0]=0
 while bd<=12:
  try:
   al=-AB;bs=-AB;bj=0
   for i,m in enumerate(ms):
    nb,nw,nk=mk(b,w,k,d,m)
    s=-sr(nb,nw,nk,1-d,bd-1,-AB,-al,pl+1,0 if m[2] else q+1,8)
    if s>bs:bs=s;bj=i
    if s>al:al=s
   bi=bj
  except X:break
  bd+=1
 return lg[bi]
def ps(p,o):
 with u.urlopen(E+p,json.dumps(o).encode())as s:return json.load(s)
def pr(po):
 a,sd,q=po.split();b=w=k=0
 for i,h in enumerate(a):
  r=i//4;f=(i%4)*2+(r&1);s=r*8+f
  if h=="b":b|=1<<s
  elif h=="B":b|=1<<s;k|=1<<s
  elif h=="w":w|=1<<s
  elif h=="W":w|=1<<s;k|=1<<s
 return b,w,k,0 if sd=="b" else 1,int(q)
while True:
 g=ps("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  b,w,k,d,q=pr(g["position"])
  g=ps("/move",{"game":g["game"],"move":ch(b,w,k,d,g["legal_moves"],q,g["plies"])})
