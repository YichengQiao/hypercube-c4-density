from front import *
def batch(ids,save,cached):
    cost0=cost()
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);rex=wd/'canonical';front=wd/'front';origin=wd/'all'
        sp.run(['g++','-O3','-std=c++20','-march=native',D/'representatives.cpp','-o',rex],check=True)
        if cached:origin=Path('/tmp/q8-affine65-output')
        else:
            sp.run(['g++','-O3','-std=c++20','-march=native',E/'hyperplane.cpp','-o',front],check=True)
            stats=sp.check_output([front,'-1',origin,'0'],input=inp()).splitlines()
            assert list(map(int,stats[0].split()[1:]))==[30,26,471435600,36268672,11283552]
        expected=json.loads((E/'hyperplane.json').read_bytes())['checked']['root_coset_rows']
        checked=[]
        for i in ids:
            t=cost();maps=red.stabilizer(roots[i]);stdin=(str(len(maps))+'\n'+'\n'.join(' '.join(map(str,im)) for im in maps)+'\n').encode()
            buf=sp.check_output([rex,str(i),origin],input=stdin);dist=collections.Counter();num=0
            for l in buf.splitlines():
                _,n,q=l.split();dist[int(q)]+=1;num+=int(n)
            assert num==sum(row[3] for row in expected if row[0]==i)
            f=D/f'root{i}.gz'
            if save:f.write_bytes(gzip.compress(buf,compresslevel=5,mtime=0))
            else:assert gzip.decompress(f.read_bytes())==buf
            v=dict(root=i,group=len(maps),labels=num,orbits=sum(dist.values()),gap_hist=dict(dist),index_sha256=hashlib.sha256(buf).hexdigest())
            print(i,len(maps),num,v['orbits'],meter(t),flush=True);checked.append(v)
    commit('canonical'+'-'.join(map(str,ids)),checked,meter(cost0),save)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('roots',nargs='+',type=int);p.add_argument('--record',action='store_true');p.add_argument('--cached',action='store_true');a=p.parse_args();batch(a.roots,a.record,a.cached)
