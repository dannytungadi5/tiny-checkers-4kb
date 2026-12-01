import os,json,http.client as hc
ST=[];JP=[]
for i in range(32):
 r=i>>2;p=i&3;c=2*p+(r&1);st=[];jp=[]
 for dr in(1,-1):
  for dc in(1,-1):
   r2=r+dr;c2=c+dc
   if 0<=r2<8 and 0<=c2<8 and(r2+c2)%2==0:
    j=r2*4+(c2-(r2&1))//2;st.append((dr,j));r3=r+2*dr;c3=c+2*dc
    if 0<=r3<8 and 0<=c3<8 and(r3+c3)%2==0:jp.append((dr,j,r3*4+(c3-(r3&1))//2))
 ST.append(st);JP.append(jp)
def p2b(pos):
 s,sd,ncp=pos.split();b=[0,0,0,0]
 for i,ch in enumerate(s):b['bBwW'.find(ch)]|=1<<i if ch>'.' else 0
 return*b,sd,int(ncp)
def ju(oc,fo,i,K,fw,P,cs,O):
 ex=0
 for dr,mid,to in JP[i]:
  if not K and dr!=fw:continue
  if(fo>>mid)&1 and not(oc>>to)&1:
   if not K and((fw==1 and to>=28)or(fw==-1 and to<4)):O.append((P+[to],cs|(1<<mid)));ex=1;continue
   o2=(oc&~(1<<i)&~(1<<mid))|(1<<to)
   if not ju(o2,fo&~(1<<mid),to,K,fw,P+[to],cs|(1<<mid),O):O.append((P+[to],cs|(1<<mid)))
   ex=1
 return ex
def gn(bm,bk,wm,wk,sd):
 me,ki,fo,fw=(bm,bk,wm|wk,1) if sd=='b' else (wm,wk,bm|bk,-1)
 oc=me|ki|fo;O=[]
 for i in range(32):
  if(me>>i)&1:ju(oc,fo,i,0,fw,[i],0,O)
  elif(ki>>i)&1:ju(oc,fo,i,1,fw,[i],0,O)
 if O:return O,1
 R=[]
 for i in range(32):
  K=(ki>>i)&1
  if K or(me>>i)&1:
   for dr,j in ST[i]:
    if(K or dr==fw)and not(oc>>j)&1:R.append(([i,j],0))
 return R,0
RM=[0]*8;KP=[0]*32;NM=[]
for i in range(32):
 r=i>>2;p=i&3;RM[r]|=1<<i;f=2*p+(r&1);KP[i]=3*(min(f,7-f)+min(r,7-r))-4;NM.append(chr(97+f)+str(r+1))
def ev(bm,bk,wm,wk):
 m=bm.bit_count()-wm.bit_count();k=bk.bit_count()-wk.bit_count()
 s=M=100*m+175*k
 for r in range(1,7):s+=[3,6,10,15,21,28][r-1]*((bm&RM[r]).bit_count()-(wm&RM[7-r]).bit_count())
 s+=8*((bm&RM[0]).bit_count()-(wm&RM[7]).bit_count())
 s+=3*(((bm|bk)&X).bit_count()-((wm|wk)&X).bit_count())
 s+=M*(24-(bm|bk|wm|wk).bit_count())//96
 for i in range(32):
  if(bk>>i)&1:s+=KP[i]
  if(wk>>i)&1:s-=KP[31-i]
 return s
TT={};KM={};ND=0;CAP=20000;INF=1e9;X=0x06666660
def fl(s):return 'w' if s=='b' else 'b'
def ap(bm,bk,wm,wk,sd,P,cs):
 fr=P[0];to=P[-1]
 if sd=='b':
  if(bm>>fr)&1:
   bm&=~(1<<fr)
   if to>=28:bk|=1<<to
   else:bm|=1<<to
  else:bk&=~(1<<fr);bk|=1<<to
  wm&=~cs;wk&=~cs
 else:
  if(wm>>fr)&1:
   wm&=~(1<<fr)
   if to<4:wk|=1<<to
   else:wm|=1<<to
  else:wk&=~(1<<fr);wk|=1<<to
  bm&=~cs;bk&=~cs
 return bm,bk,wm,wk
def se(bm,bk,wm,wk,sd,d,a,b,N):
 global ND
 ND+=1
 if ND>=CAP:raise TimeoutError
 if N>=40:return 0
 key=(bm,bk,wm,wk,sd);t=TT.get(key)
 if t and t[0]>=d and(t[3]==0 or(t[3]==1 and t[1]>=b)or(t[3]==2 and t[1]<=a)):return t[1]
 ms,cap=gn(bm,bk,wm,wk,sd)
 if not ms:return-500000-d
 if d<=0:
  if not cap:
   v=ev(bm,bk,wm,wk)
   return v if sd=='b' else -v
  d=1
 def ok(m):
  if t and m[0]==t[2]:return-INF
  if m[1]:return-1e8-m[1].bit_count()
  if m[0] in KM.get(d,()):return-1e7
  return 0
 ms=sorted(ms,key=ok);BE=-INF;bp=ms[0][0];FI=1;AO=a
 for P,cs in ms:
  nb=ap(bm,bk,wm,wk,sd,P,cs)
  if FI:v=-se(*nb,fl(sd),d-1,-b,-a,0 if cs else N+1);FI=0
  else:
   v=-se(*nb,fl(sd),d-1,-a-1,-a,0 if cs else N+1)
   if a<v<b:v=-se(*nb,fl(sd),d-1,-b,-a,0 if cs else N+1)
  if v>BE:BE=v;bp=P
  if BE>a:a=BE
  if a>=b:
   if not cs:KM[d]=(P,KM.get(d,(0,))[0])
   break
 TT[key]=(d,BE,bp,1 if BE>=b else 0 if BE>AO else 2)
 return BE
def ch(pos):
 global ND
 if len(TT)>150000:TT.clear()
 bm,bk,wm,wk,sd,N=p2b(pos)
 ms,cap=gn(bm,bk,wm,wk,sd)
 if len(ms)==1:return ms[0][0]
 BE=ms[0][0];ND=0
 for d in range(1,30):
  try:
   a=-INF;cb=ms[0][0];ms2=sorted(ms,key=lambda m:m[0]!=BE)
   for P,cs in ms2:
    nb=ap(bm,bk,wm,wk,sd,P,cs)
    v=-se(*nb,fl(sd),d-1,-INF,-a,0 if cs else N+1)
    if v>a:a=v;cb=P
   BE=cb
  except TimeoutError:break
 return BE
def po(p,d):
 h,_,pt=os.environ["MAKEFUN_ENV_URL"].split("/")[2].partition(":");C=hc.HTTPConnection(h,int(pt),30)
 C.request("POST",p,json.dumps(d),{"content-type":"application/json"});r=C.getresponse()
 return r.status==200 and json.loads(r.read())
def main():
 while 1:
  g=po("/game",{})
  if not g or g["status"][0]=="d":break
  while g["status"]>"o":
   mv="".join(NM[i]for i in ch(g["position"]));r=po("/move",{"game":g["game"],"move":mv})
   if not r:break
   g=r
if __name__=="__main__":main()
