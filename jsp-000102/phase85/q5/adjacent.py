import local
from ledger import *
def compile(d):local.build(d,'adjacent')

def run(d,j):
 a,b=((0,0),(0,1),(0,2),(1,1))[j]
 cap,L,book,eligible=build(d,False)
 ask=set()
 for *args,z,eps,C in eligible:
    for s,t in ((0,1),(2,3),(0,2),(1,3)):
       if eps[s]>eps[t]:s,t=t,s
       if (eps[s],eps[t])!=(a,b):continue
       x,y=args[s],args[t];n=cap(x,y)
       ask.add((*x,*y,n))
 with open(d/f'a{j}','wb')as f:sp.run([d/'adjacent',str(a),str(b)],input=''.join(' '.join(map(str,r))+'\n'for r in sorted(ask)).encode(),stdout=f,check=True)
if __name__=='__main__':
 d=Path(sys.argv[1])
 if sys.argv[2]=='prep':compile(d)
 else:run(d,int(sys.argv[2]))
