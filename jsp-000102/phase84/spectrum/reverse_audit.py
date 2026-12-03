"""Raw physical check, quotient mass and distance to the odd class."""
from cross import label,here,cores,Counter,gzip,hashlib,json,resource,sys,time
import itertools,math,struct
def main():
    cpu=cores.cpu(); wall=time.monotonic()
    sides=[(x,x+(1<<i))for i in range(7)for x in range(128)if not x>>i&1]
    side={e:j for j,e in enumerate(sides)}
    faces=[]
    star=[0]*448
    for a,b in itertools.combinations([1<<i for i in range(7)],2):
        for x in range(128):
            if x&(a|b): continue
            v=tuple(side[e] for e in [(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)])
            for e in v:star[e]|=1<<len(faces)
            faces.append(v)
    assert len(faces)==672 and all(f.bit_count()==6 for f in star)
    masks=[sum(1<<i for i in f)for f in faces]
    def repair(D,b):
        if not D:return []
        if D.bit_count()>6*b:return
        for i in faces[D.bit_length()-1]:
            tail=repair(D^star[i],b-1)
            if tail is not None:return [i]+tail
    out={};repairs={}
    for k,data in json.load(gzip.open(here/'exact.json.gz')).items():
        info=label(int(k));q=info['q']
        group=128*math.prod(math.factorial(e)for e in Counter(q).values())
        mass=2*sum(a*b for u,v,a,b in info['far'])
        assert q[0]==38
        lock=json.loads((here/f'reverse{k}.json').read_text())['checked']
        pair=sum(r[1]*r[2]for r in lock['stat'])
        assert pair*group==mass
        assert len(data)==sum(r[4]for r in lock['stat'])
        counts=Counter();dig=hashlib.sha256();repairs[k]=[]
        for raw,marked in data:
            dig.update(struct.pack('<12I',*raw))
            x=[a|b<<32 for a,b in zip(raw[:6],raw[6:])]
            assert [a.bit_count()+b for a,b in zip(x,q)]==[85]*6
            assert marked==sorted(set(marked))
            for m in marked:
                assert 0<m<1<<64 and m.bit_count()==37
                g=sum(w<<64*i for i,w in enumerate(x+[m]))
                counts_f=[(g&f).bit_count()for f in masks]
                assert g.bit_count()==301 and max(counts_f)==3
                D=sum(1<<j for j,v in enumerate(counts_f)if not v%2)
                radius=next(i for i in range(13)if (steps:=repair(D,i))is not None)
                assert len(set(steps))==radius
                repaired=g^sum(1<<j for j in steps)
                assert all((f&repaired).bit_count()%2 for f in masks)
                repairs[k].append(steps)
                counts[D.bit_count(),radius]+=1
        assert dig.hexdigest()==lock['sha']
        out[k]=dict(q=q,group=group,labelled_pairs=mass,pairs=pair,accepted_pairs=len(data),classes=sum(counts.values()),even_distance=[[x,y,v]for (x,y),v in counts.items()])
        print(k,out[k])
    source=here/'repairs.json.gz'
    if '--record'in sys.argv:source.write_bytes(gzip.compress(json.dumps(repairs).encode(),mtime=0))
    else:assert json.load(gzip.open(source))==repairs
    res=dict(checked=out,cpu_s=cores.cpu()-cpu,wall_s=time.monotonic()-wall)
    path=here/'reverse-audit.json'
    if '--record'in sys.argv:path.write_text(json.dumps(res,indent=2)+'\n')
    else:assert json.loads(path.read_bytes())['checked']==out
if __name__=='__main__':main()
