"""Role and field screening of a stream of 15-edge words."""
from alone import *
def go(t,base,bank,offset,limit):
    start=cpu()
    obj=json.loads((D/(base+'.json')).read_text())['checked']
    raw=(t/bank).read_bytes()
    assert g.sha(raw)==obj[1]
    words=raw.splitlines()
    assert len(words)==obj[0][-1] and words
    cc(t,'m15',(B/'connected/mark.cpp').read_text())
    cc(t,'fld15',replace(field.src,'defects==53','defects==55'))
    inf=[]
    for x in range(offset,min(offset+limit,len(words)),4000):
        w=words[x:min(x+4000,offset+limit)]
        data=b'\n'.join(w)+b'\n'
        p=sp.run([t/'m15'],check=True,capture_output=True,input=data)
        N,K=map(int,p.stderr.split());assert N==len(w)
        info=[x,len(w),K,g.sha(p.stdout)]
        b=p.stdout
        for depth in (24,40):
            out=sp.check_output([t/'fld15','1',str(depth)],input=b)
            nodes=0;left=[]
            for row,v in zip(b.splitlines(),out.splitlines(),strict=True):
                a=row.split();r=v.split()
                assert a[:2]==r[:2] and w[int(a[0])].split()==a[2:17]
                nodes+=int(r[2])
                if len(r)>3:
                    assert set(r[3:])<=set(a[17:])
                    left.append(b' '.join([a[0],str(len(r)-3).encode(),*a[2:17],*r[3:]])+b'\n')
            info.append([depth,nodes,g.sha(out),len(left)])
            b=b''.join(left)
            if not b:break
        info.append([line.decode().strip()for line in left])
        inf.append(info)
        print(x,len(w),K,info[4][1],len(left),cpu()-start,flush=True)
        (t/f'{base}-{x}.json').write_text(json.dumps([info,cpu()-start]))
    return inf
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve()
    base=sys.argv[2];offset,limit=map(int,sys.argv[3:5])
    st=cpu()
    info=go(t,base,base+'.txt',offset,limit)
    receipt(D/f'{base}-{offset}.json',dict(checked=info,cpu=cpu()-st))
