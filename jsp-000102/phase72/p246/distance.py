"""Independent C refutations for the 400-trit pilot and the seven nontrivial distances."""
from color import *
from trits import verify,checker,wire
from pysat.card import CardEnc,EncType
def refute(p,n,c):
    raw=wire(n,c)
    with Solver(name='cadical195',bootstrap_with=c,with_proof=True)as s:
        s.conf_budget(50000)
        assert s.solve_limited()is False
        pf=('\n'.join(s.get_proof())+'\n').encode()
    verify(p,raw,pf)
    return digest(raw),digest(pf),len(pf)
def run():
    begin=cpu();answers=read('color.json.gz');assert answers['unknown']==0
    yes={s['idx']:s for s in answers['records']};outputs=[];dist=Counter()
    with tempfile.TemporaryDirectory()as t:
        p=Path(t);checker(p)
        for h,sub in itertools.groupby(sample(answers['sample_size']),key=lambda row:row[3]):
            n,c=board(h)
            for idx,i,j,h,q,v,words in sub:
                if idx not in yes:
                    proof=refute(p,n,c+[[a]for a in assumptions(v)])
                    outputs.append([idx,'extendible',*proof])
                    continue
                src=yes[idx];assert [i,j]==[src['i'],src['d']]
                w,z=int(src['w'],16),int(src['upper'],16)
                test(h,q,w,z)
                assert ternary(w)==v and z.bit_count()==247
                diff=(w^z).bit_count();assert diff==src['changes'] and diff>=3
                dist[diff]+=1
                if diff==3:continue
                k=(diff-3)//2
                ceilings=[]
                for d in range(6):
                    a=32
                    for x in range(64):
                        if x>>d&1:continue
                        if (h>>x|h>>(x+(1<<d)))&1:a+=1
                    ceilings.append(a)
                choices=[s for s in expand_goal(q)if all(a<=b for a,b in zip(s,ceilings))]
                total,cs,_=formula(h,choices,247)
                negative=[-1-x for x in range(384)if w>>x&1]
                budget=CardEnc.atmost(negative,k,top_id=total,encoding=EncType.seqcounter)
                outputs.append([idx,'distance',*refute(p,budget.nv,cs+budget.clauses)])
    assert sorted(map(list,dist.items()))==answers['dist']
    ck=dict(inputs={name:digest((D/name).read_bytes())for name in ['sources.json','color.py','color.json.gz','distance.py']},
       negative=sum(x[1]=='extendible'for x in outputs),distances=answers['dist'],records=outputs)
    file=D/'distance.json.gz'
    if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-begin),separators=(',',':')).encode(),mtime=0))
    else:assert ck==read(file.name)
    print(ck['negative'],dist,len(outputs),cpu()-begin)
if __name__=='__main__':run()
