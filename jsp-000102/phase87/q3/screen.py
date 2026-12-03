from double import *
import numpy as np
def pairs(d,m):
 raw=(d/'both3').read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='4274d1054f18f9beefefe9c040cab78f7019f23feee678ec1fb41543e9e59e3f'
 b=np.fromstring(raw,dtype=np.int32,sep=' ').reshape((-1,2))
 idx={r[:4]:i for i,r in enumerate(m)}
 rev=np.array([idx[(b,a,d,c)]for a,b,c,d,*_ in m],np.int32)
 return np.concatenate([b,rev[b]],axis=0).T.copy()
def choose(d,m,b,cs,L,G,P):
 i=G*2
 costs=[np.asarray([[r[k][x[k]]for k in range(4)]for x in m],np.int16)for r in L[i:i+2]]
 s=[c[:,0]+c[:,2]for c in costs]
 t=[c[:,1]+c[:,3]for c in costs]
 a,b_=P
 good=np.maximum(s[0][a],s[1][b_])+np.maximum(t[0][a],t[1][b_])<=43
 z=[a[good],b_[good]]
 # Each eligible pair must agree on the common columns of its two prisms.
 # Choose the cheaper view for the whole group to avoid bank duplication.
 w=[np.power(5.,43-s[k]-t[k])for k in (0,1)]
 volumes=[int(w[k][np.unique(z[k])].sum())for k in (0,1)]
 side=int(volumes[1]<volumes[0])
 c,l=cs[i+side]
 head=[len(b),*itertools.chain.from_iterable(b),-1]
 head+=[*itertools.chain.from_iterable(c),*l]*5
 idx={u:j for j,u in enumerate(b)}
 q=np.array([r[0][0]+r[2][0]for r in m])
 small=np.full(len(m),100)
 large=np.full(len(m),0)
 found=set()
 np.minimum.at(small,z[side],q[z[side^1]])
 np.maximum.at(large,z[side],q[z[side^1]])
 rows={}
 for j in np.flatnonzero(large):
    C=m[j][6]
    assert C[2]>=large[j]>=small[j]>=40-C[3]
    rows[int(j)]=[1,int(j),*(idx[x]for x in m[j][:4]),*map(int,costs[side][j]),*C[:2],int(large[j]),40-int(small[j])]
 return (dict(group=G,side=side,pairs=int(good.sum()),arrays=len(rows),weight=volumes[side],slack=max(43-sum(v[6:10])for v in rows.values())),head,rows)
if __name__=='__main__':
 st=prep.cpu();d=Path(sys.argv[1])
 m,b,c,L=load(d);P=pairs(d,m)
 stats=[]
 for i in range(33):
    v,_,_=choose(d,m,b,c,L,i,P);print(v,flush=True);stats.append(v)
 if '--record' in sys.argv:(HERE/'stats.json').write_text(json.dumps(stats,indent=2))
 else:assert json.loads((HERE/'stats.json').read_text())==stats
 print('cpu',prep.cpu()-st)
