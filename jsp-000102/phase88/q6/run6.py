from plan6 import *
import argparse
def sh(s):return hashlib.sha256(s).hexdigest()
def main(args,d):
 st=prep.cpu()
 P=plans(d);m=P[0]
 sys.path.insert(0,str(J/'phase87/q3'))
 import turbo,pay,bands
 source=turbo.source() if args.turbo else pay.source() if args.pay else bands.source()
 registry={sh(f()):f() for f in (turbo.source,pay.source,bands.source)}
 current=None
 def binary(z):
    nonlocal current
    if current!=z:
        cache=d/('bin-'+z)
        if not cache.is_file():
            old.compile(d,registry[z]);(d/'scan').rename(cache)
        import shutil
        shutil.copy2(cache,d/'scan')
        current=z
 if args.record:binary(sh(source))
 for i in args.groups:
    v,h,r=choose(P,i);assert v==json.loads((HERE/'stats.json').read_text())[i]
    pending=set(r)
    for file in sorted(HERE.glob('g%03d-*.json.gz'%i)):
        z=json.load(gzip.open(file))
        assert z['info']==v
        digest=z['checked']['source_sha256']
        assert digest in registry
        y=focus.check(z,h,r,digest)
        assert set(y)<=pending
        if not (args.summary or args.record):
            binary(digest)
            x=old.measure(d,h,r,z['ids'],z['checked']['limit'],900,file.name)
            x['checked']['source_sha256']=digest
            assert z['checked']==x['checked']
        pending-=set(k for k,l in y.items()if not l)
    if args.record:
        seq=len(list(HERE.glob('g%03d-*.json.gz'%i)))
        def shard(ix):
            nonlocal seq
            budget=int(args.cpu+st-prep.cpu()-2)
            if not ix or budget<6:return
            z=old.measure(d,h,r,ix,args.limit,budget,(i,seq))
            if z['checked']['rc']:
                print('interrupted',flush=True)
                if not any('alloc'in s for s in z['checked']['bank']):return
                assert len(ix)>1
                ix=sorted(ix,key=lambda u:(max(m[u][5]),m[u][5],r[u][2+m[u][5].index(max(m[u][5]))],u))
                return shard(ix[:len(ix)//2]),shard(ix[len(ix)//2:])
            z['checked']['source_sha256']=sh(source)
            z.update(info=v,ids=ix)
            y=focus.check(z,h,r,sh(source))
            file=HERE/('g%03d-%03d.json.gz'%(i,seq))
            assert not file.exists()
            seq+=1
            file.write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
            pending.difference_update(k for k,l in y.items()if not l)
        if args.split:
            groups={}
            for j in sorted(pending):
                eps=m[j][5];g=0 if max(eps)==1 else 1+eps.index(2)
                groups.setdefault(g,[]).append(j)
            for k in sorted(groups):
                if args.k is None or args.k==k:shard(groups[k])
        else:shard(sorted(pending))
    print('group',i,v['n'],'open',len(pending),'CPU',prep.cpu()-st,flush=True)
    if not args.record:assert not pending
if __name__=='__main__':
 p=argparse.ArgumentParser()
 if not __debug__:raise ValueError()
 p.add_argument('groups',type=int,nargs='+')
 p.add_argument('--k',type=int)
 p.add_argument('--split',action='store_true')
 p.add_argument('--record',action='store_true')
 p.add_argument('--summary',action='store_true')
 p.add_argument('--limit',type=int,default=80000000)
 p.add_argument('--cpu',type=int,default=100)
 p.add_argument('--turbo',action='store_true')
 p.add_argument('--pay',action='store_true')
 with tempfile.TemporaryDirectory()as tmp:main(p.parse_args(),Path(tmp))
