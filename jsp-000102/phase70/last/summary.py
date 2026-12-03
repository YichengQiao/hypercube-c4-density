"""Totals, coverage checks and last four elementary contradictions."""
from check import J,D,near,read,sha
import json,itertools,argparse
def summarize():
    src=['phase69/near248/catalogue.json.gz','phase69/near248/classes.json.gz',
         'phase63/nextfaces/high-five.json','phase64/census/atlas132.json.gz','phase64/census/atlas131.json.gz']
    result={'sources':{s:sha((J/s).read_bytes())for s in src}}
    classes=read(J/src[1]);charts=read(J/src[0])['checked']['representatives']
    assert len(charts)==74 and all(set(classes[k][1])<=set([40,42,44])for k,_,_ in charts)
    def starts(c):return [i for i,row in enumerate(read(J/f'phase64/census/atlas{c+25}.json.gz')['graphs'])for x in row[:6]if x.bit_count()==25]
    for z,num in [(40,448),(42,288)]:
        panels=near(z,True)
        assert len(panels)==num
        for _,_,_,*v in panels:
            assert v[5].bit_count()==v[11].bit_count()==26
            assert v[12].bit_count()+v[13].bit_count()==z
            assert sum(x.bit_count()for x in v)==300
            if z==40:assert sum(x.bit_count()for x in v[:5])==sum(x.bit_count()for x in v[6:11])==104
    first=json.loads((D/'check.json').read_bytes())['checked']['lines']
    rows=[list(map(int,s.split())) for s in first]
    assert [r[0]for r in rows]==starts(107)
    assert all(r[2]+r[4]==43 and r[5]==1 and r[-1]==0 for r in rows)
    result['C107_D112']=[sum(r[j]for r in rows)for j in range(6,11)]
    assert max(x.bit_count() for r in read(J/src[3])['graphs']for x in r[:6])==25
    for c,file in [(107,'mixed448.json'),(106,'mix-106-448-0-9999.json')]:
        tab=json.loads((D/file).read_bytes());assert tab['count']==448
        rows=[list(map(int,s.split()))for s in tab['rows'] if not s.startswith('open ')]
        tail=[list(map(int,s.split()[1:]))for s in tab['rows'] if s.startswith('open ')]
        assert [r[0]for r in rows]==starts(c) and sum(r[4]for r in rows)==len(tail)
        assert all(r[7]==r[8]==0 for r in rows)
        assert all(t[5]==t[6] and 32-t[5]>25 for t in tail)
        result[f'C{c}_D{217-c}']=[sum(r[j]for r in rows)for j in range(1,9)]
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');args=p.parse_args()
    r=summarize();print(r);out=D/'summary.json'
    if args.record:out.write_text(json.dumps(r,indent=2)+'\n')
    else:assert json.loads(out.read_bytes())==r

