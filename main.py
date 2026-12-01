import os,json,http.client as H
S,J=[],[]
for i in range(32):
 r,p=i>>2,i&3;c=2*p+(r&1);st,jp=[],[]
 for dr in(1,-1):
  for dc in(1,-1):
   r2,c2=r+dr,c+dc
   if 0<=r2<8 and 0<=c2<8 and(r2+c2)%2==0:
    j=r2*4+(c2-(r2&1))//2;st.append((dr,j));r3,c3=r+2*dr,c+2*dc
    if 0<=r3<8 and 0<=c3<8 and(r3+c3)%2==0:jp.append((dr,j,r3*4+(c3-(r3&1))//2))
 S.append(st);J.append(jp)
def pb(p):
 s,sd,n=p.split();b=[0,0,0,0]
 for i,x in enumerate(s):b['bBwW'.find(x)]|=1<<i if x>'.' else 0
 return*b,sd,int(n)
def ju(oc,fo,i,K_,fw,P,cs,O):
 ex=0
 for dr,mid,to in J[i]:
  if(K_ or dr==fw)and(fo>>mid)&1 and not(oc>>to)&1:
   if not K_ and((fw==1 and to>=28)or(fw==-1 and to<4)):O.append((P+[to],cs|(1<<mid)));ex=1;continue
   if not ju((oc&~(1<<i)&~(1<<mid))|(1<<to),fo&~(1<<mid),to,K_,fw,P+[to],cs|(1<<mid),O):O.append((P+[to],cs|(1<<mid)))
   ex=1
 return ex
def g(b,k,w,W,sd):
 me,ki,fo,fw=(b,k,w|W,1) if sd=='b' else (w,W,b|k,-1);oc=me|ki|fo;O=[]
 for i in range(32):
  if(me>>i)&1:ju(oc,fo,i,0,fw,[i],0,O)
  elif(ki>>i)&1:ju(oc,fo,i,1,fw,[i],0,O)
 if O:return O,1
 return[([i,j],0) for i in range(32) if(me>>i)&1 or(ki>>i)&1 for dr,j in S[i] if((ki>>i)&1 or dr==fw)and not(oc>>j)&1],0
R=[0]*8;K=[0]*32;N=[]
for i in range(32):
 r,p=i>>2,i&3;R[r]|=1<<i;f=2*p+(r&1);K[i]=3*(min(f,7-f)+min(r,7-r))-4;N.append(chr(97+f)+str(r+1))
def e(b,k,w,W):
 m=b.bit_count()-w.bit_count();z=k.bit_count()-W.bit_count();s=M2=100*m+175*z
 for r in range(1,7):s+=[3,6,10,15,21,28][r-1]*((b&R[r]).bit_count()-(w&R[7-r]).bit_count())
 return s+8*((b&R[0]).bit_count()-(w&R[7]).bit_count())+3*(((b|k)&X).bit_count()-((w|W)&X).bit_count())+M2*(24-(b|k|w|W).bit_count())//96+sum(K[i] for i in range(32) if(k>>i)&1)-sum(K[31-i] for i in range(32) if(W>>i)&1)
T={};M={};D=0;CP=20000;I=1e9;X=0x06666660
def fl(s):return 'w' if s=='b' else 'b'
def a(b,k,w,W,sd,P,cs):
 fr,to=P[0],P[-1]
 if sd=='b':
  if(b>>fr)&1:b&=~(1<<fr);b|=1<<to if to<28 else 0;k|=1<<to if to>=28 else 0
  else:k&=~(1<<fr);k|=1<<to
  w&=~cs;W&=~cs
 else:
  if(w>>fr)&1:w&=~(1<<fr);w|=1<<to if to>=4 else 0;W|=1<<to if to<4 else 0
  else:W&=~(1<<fr);W|=1<<to
  b&=~cs;k&=~cs
 return b,k,w,W
def s(b,k,w,W,sd,d,L,u,N_):
 global D;D+=1
 if D>=CP:raise TimeoutError
 if N_>=40:return 0
 key=(b,k,w,W,sd);t=T.get(key)
 if t and t[0]>=d and(t[3]==0 or(t[3]==1 and t[1]>=u)or(t[3]==2 and t[1]<=L)):return t[1]
 ms,cp=g(b,k,w,W,sd)
 if not ms:return-500000-d
 if d<=0:
  if not cp:return e(b,k,w,W)if sd=='b' else -e(b,k,w,W)
  d=1
 def ok(m_):
  if t and m_[0]==t[2]:return-I
  if m_[1]:return-1e8-m_[1].bit_count()
  if m_[0] in M.get(d,()):return-1e7
  return 0
 ms=sorted(ms,key=ok);BE=-I;bp=ms[0][0];FI=1;AO=L
 for P,cs in ms:
  nb=a(b,k,w,W,sd,P,cs)
  if FI:v=-s(*nb,fl(sd),d-1,-u,-L,0 if cs else N_+1);FI=0
  else:
   v=-s(*nb,fl(sd),d-1,-L-1,-L,0 if cs else N_+1)
   if L<v<u:v=-s(*nb,fl(sd),d-1,-u,-L,0 if cs else N_+1)
  if v>BE:BE=v;bp=P
  if BE>L:L=BE
  if L>=u:
   if not cs:M[d]=(P,M.get(d,(0,))[0])
   break
 T[key]=(d,BE,bp,1 if BE>=u else 0 if BE>AO else 2)
 return BE
def c(pos):
 global D
 if len(T)>150000:T.clear()
 b,k,w,W,sd,N_ = pb(pos)
 ms,cp=g(b,k,w,W,sd)
 if len(ms)==1:return ms[0][0]
 BE=ms[0][0];D=0
 for d in range(1,30):
  try:
   L=-I;cb=ms[0][0];ms2=sorted(ms,key=lambda m_:m_[0]!=BE)
   for P,cs in ms2:
    nb=a(b,k,w,W,sd,P,cs)
    v=-s(*nb,fl(sd),d-1,-I,-L,0 if cs else N_+1)
    if v>L:L=v;cb=P
   BE=cb
  except TimeoutError:break
 return BE
def main():
 h,_,pt=os.getenv("MAKEFUN_ENV_URL","localhost:9999").split("//")[-1].split("/")[0].partition(":")
 C=H.HTTPConnection(h,int(pt or 9999),30)
 def po(p,d):
  try:
   C.request("POST",p,json.dumps(d),{"content-type":"application/json"});r=C.getresponse()
   return r.status==200 and json.loads(r.read())
  except:return 0
 while 1:
  g_=po("/game",{})
  if not g_ or g_["status"][0]=="d":break
  while g_["status"]>"o":
   mv="".join(N[i] for i in c(g_["position"]))
   r=po("/move",{"game":g_["game"],"move":mv})
   if not r:
    lm=g_.get("legal_moves")
    if lm:r=po("/move",{"game":g_["game"],"move":lm[0]})
    if not r:break
   g_=r
if __name__=="__main__":main()
