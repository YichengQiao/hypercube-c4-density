"""Intersect the 2-site domination lists with completed base decisions."""
from transfer import *
def count(k,selected):
 labels=list(rows(k))
 bases=products(k)
 assert len(set(selected))==len(selected)
 assert set(selected)<=set(range(len(bases)))
 excluded=set()
 for s in gzip.open(P/f'links{k}.gz'):
    b,a,perm,t,u,v=map(int,s.split())
    if b in selected:excluded.add(a)
 earlier={2:[48608,47978,4171],7:[32660,26693,3471]}[k]
 cnt=Counter(r[2]for r in labels)
 assert [cnt[0],cnt[2]+741*len(bases),cnt[4]]==earlier
 extra=Counter(labels[i][2]for i in excluded)
 partial=[extra[key] for key in [0,2,4]]
 left=[a-b for a,b in zip(earlier,partial)];left[1]-=741*len(selected)
 return dict(completed=sorted(selected),product=741*len(selected),extra=partial,remaining=left,
            remaining_sum=sum(left),additional_ids=sorted(excluded))
def results():
 s=json.loads((P/'summary.json').read_text())
 two=count(2,s['solved_here']+s['restored_earlier'])
 if '--two'in sys.argv:return {'2':two}
 v=json.loads((P.parent/'base7/summary.json').read_text())['bases']
 assert all(g['arrays']==g['excluded']for g in v.values())
 w=json.loads((P.parent/'rest7/report.json').read_text())['excluded_bases']
 t=json.loads((P.parent/'retry7/summary.json').read_text())['checked']
 assert not t['pending']and t['code']==6
 seven=count(7,list(map(int,v))+[6]+list(map(int,w)))
 return {'2':two,'7':seven}
if __name__=='__main__':
 if not __debug__:raise ValueError
 s=results();f=P/('total2.json'if '--two'in sys.argv else 'totals.json')
 if '--record'in sys.argv:
    assert not f.exists()
    f.write_text(json.dumps(s,indent=1)+'\n')
 else:assert json.loads(f.read_text())==s
 for k,h in s.items():print(k,{m:t for m,t in h.items()if m!='additional_ids'})
