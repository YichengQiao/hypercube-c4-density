"""Physical and arithmetic replay, with an optional full native prefix census."""
import argparse, collections, hashlib, json, math, subprocess, tempfile
from board import *
from local import local_clauses
from prices import certify
from colors import calculate
from branch_price import verify as verify_tree

def physical():
    a,b,role=source();g=read('source.edges')
    crossing={v for v in range(128) if (v,v+128) in g}
    near=g.copy()
    extra=[x for x in range(128) if x not in crossing and
           sum(int(x in e and (e[0]^e[1]^x) in crossing) for e in a&b)==1]
    assert extra
    near.add((extra[0],extra[0]+128))
    full=describe(near,8)
    assert full['squares'][4]==1 and sorted(full['directions'])==[85]*7+[88]
    assert describe(a,7)['edges']==describe(b,7)['edges']==299
    assert describe(a,7)['squares'][4]==describe(b,7)['squares'][4]==0
    assert glue(a,b)[1]==44 and len(crossing)==84
    assert sorted(near)==sorted(read('one-square.edges'))
    squares=[q for q in SQUARES if sorted(role[i] for i in q)==[0,2,2,2]]
    clauses=sorted({tuple(sorted((e+1 if role[e]==2 else -(e+1)) for e in q)) for q in squares})
    assert len(clauses)==109 and local_clauses()==clauses
    critical=[e for e in sorted(a&b) if glue(a-{e},b)[1]<44]
    assert critical==[(37,39)] and all(idx[critical[0]] not in q for q in squares)
    degrees=collections.Counter(next(i for i in q if not role[i]) for q in squares)
    assert set(degrees)=={e for e in range(448) if not role[e]}
    return dict(source=describe(g,8),shores=[describe(a,7),describe(b,7)],matched=44,
        near=full,extra_cross_vertices=extra,critical_common_edges=critical,blockers_per_empty=dict(sorted(collections.Counter(degrees.values()).items())),
        source_sha256=hashlib.sha256((D/'source.edges').read_bytes()).hexdigest(),
        near_sha256=hashlib.sha256((D/'one-square.edges').read_bytes()).hexdigest())

def native(k):
    a,b,role=source()
    text=' '.join(map(str,role))+'\n'+str(len(SQUARES))+'\n'+''.join(' '.join(map(str,q))+'\n' for q in SQUARES)
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'block'
        subprocess.run(['g++','-O3','-std=c++20',D/'block.cpp','-o',exe],check=True)
        actual=subprocess.check_output([exe,str(k)],input=text.encode())
        complete=subprocess.check_output([exe,'5','--original','--no-match','--emit'],input=text.encode())
    saved=(D/'census.txt').read_bytes().splitlines()
    assert actual.splitlines()==saved[:(k+1)*7]
    assert complete.splitlines()==(D/'occupancy.txt').read_bytes().splitlines()

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--full',action='store_true')
    parser.add_argument('--record',action='store_true');args=parser.parse_args()
    record=json.loads(json.dumps(physical()))
    if args.record:(D/'physical.json').write_text(json.dumps(record,indent=2)+'\n')
    else:assert record==json.loads((D/'physical.json').read_text())
    rows=[list(map(int,r.split()[1:])) for r in (D/'census.txt').read_bytes().splitlines()]
    assert [(r[0],r[1]) for r in rows]==[(k,h) for k in range(8) for h in range(7)]
    assert all(r[2]==math.comb(42,r[0]) and r[-1]==0 for r in rows)
    prices=json.loads((D/'prices.json').read_text())
    assert [r['heavy'] for r in prices]==list(range(7))
    assert [r['heavy'] for r in prices if r['feasibility']]==[0,2,3,5,6]
    for r in prices:
        val=certify(r['heavy'],r['scale'],r['lambda_numerators'],r['mu_numerators'],r['feasibility'])
        assert str(val)==r['upper'] and val.__floor__()==r['upper_integer']
        if r['feasibility']:assert val<0
    for name,h,lo in [('branch-price.json',4,0),('branch-old-6.json',1,6)]:
        doc=json.loads((D/name).read_text())
        assert doc['h']==h and list(verify_tree(h,doc['tree'],{},lo))==doc['leaves_depth']
    native(7 if args.full else 3)
    colored=calculate()
    assert colored==json.loads((D/'colorings.json').read_text())
    assert [len(r['colorings_modulo_shore_swap']) for r in colored]==[1]+[0]*9
    assert colored[0]['colorings_modulo_shore_swap'][0]['original']
    print('Complete rigidity: seven heavy axes; 974,982 promotion sets; ten occupancy maps; one unordered pair; matching 44 / 84 cross edges.')

if __name__=='__main__':main()
