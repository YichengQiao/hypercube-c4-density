"""Physical reconstruction, rational-certificate coverage, and optional full shell re-enumeration."""
import argparse,hashlib,json,resource,subprocess,tempfile,time
from collections import Counter
from pathlib import Path
from color import D,ED,SQUARES,source,describe,inspect
from capacity import graph,verify as capacity
from exceptions import verify as verify_types,role
from pinned import verify as verify_slots

def data(name):return json.loads((D/name).read_text())
def bits(g):return ''.join(f'{x} {y}\n' for x,y in sorted(g)).encode()
def phys(write):
    g,a,b=graph('alternate.edges');z=data('matching-capacity.json');assert capacity(z)==(11,11)
    C=set(range(128))-set(z['cover']);miss=sorted(e for e in a&b if set(e)<=C)
    cross={(x,x+128) for x in C};up=lambda u:{(x+128,y+128) for x,y in u}
    near=a|up(b)|cross
    # Delete one physical horizontal copy per uncovered slot, alternating shores.
    pos=(a-set(miss[::2]))|up(b-set(miss[1::2]))|cross
    facts={}
    for key,G in [('alternate-683',near),('alternate-672',pos)]:
        raw=bits(G);p=D/(key+'.edges')
        if write:p.write_bytes(raw)
        else:assert raw==p.read_bytes()
        facts[key]=dict(**describe(G,8),sha256=hashlib.sha256(raw).hexdigest())
    assert sorted(facts['alternate-683']['directions'])==[85]*7+[88]
    assert facts['alternate-683']['squares'][4]==11 and facts['alternate-672']['squares'][4]==0
    assert len(a)==298 and len(b)==300 and len(C)==85 and len(miss)==11
    return facts
def complete_catalogue():
    exc=data('exception.json');groups=verify_types(exc);one=data('pinned.json');two=data('pinned2.json')
    assert two.get('lower')==5 and not one.get('lower',0)
    nc,n2=verify_slots(one),verify_slots(two)
    types={(s,h,d) for s in (-1,1) for h in range(7) for d in range(7)}
    remaining_types={(s,h,d) for s,h,d,_ in exc['open']}
    assert set(groups)|remaining_types==types and not(set(groups)&remaining_types)
    # Slots of role 2/1 can make a negative exception; roles 0/1 can make a positive one.
    allsites={(s,h,e) for s,h,d in types for e in range(64*d,64*d+64) if (role[e]<2 if s==1 else role[e]>0)}
    before={(h,e) for s,h,e in allsites if (s,h,e//64) in remaining_types}
    assert all(s==1 for s,h,d in remaining_types)
    first={(h,e) for h,e,*_ in one['closed']};second={(h,e) for h,e,*_ in two['closed']}
    p1=set(map(tuple,one['remaining']));p2=set(map(tuple,two['remaining']))
    assert before==first|p1 and not first&p1 and p1==second|p2 and not second&p2
    return dict(total=len(allsites),types_closed=len(groups),type_leaves=sum(groups.values()),stage1_sites=len(first),
                stage2_sites=len(second),stage1_leaves=nc,stage2_leaves=n2,remaining=len(p2),
                by_heavy=dict(sorted(Counter(h for h,e in p2).items())),remaining_sites=sorted(map(list,p2)))

def native(full):
    src_a,src_b,r=source();g,a,b=graph('alternate.edges')
    ra=[int(e in a)+int(e in b) for e in ED]
    fmt=lambda row:(' '.join(map(str,row))+'\n'+str(len(SQUARES))+'\n'+''.join(' '.join(map(str,q))+'\n' for q in SQUARES)).encode()
    with tempfile.TemporaryDirectory() as nd:
        exe=Path(nd)/'transport'
        subprocess.run(['g++','-O3','-std=c++20',D/'transport.cpp','-o',exe],check=True)
        for row,file,k,threshold in [(r,'census5.txt',5,44),(r,'all4.txt',4,65),(ra,'alternate6.txt',6,44)]:
            raw=(D/file).read_bytes().splitlines()
            actual=k if full else min(k,3)
            expected=[l for l in raw if int(l.split()[1])<=actual]
            calc=subprocess.check_output([exe,str(actual),str(threshold)],input=fmt(row))
            assert calc.splitlines()==expected
    records=inspect(D/'all4.txt')
    assert records==data('colored-all4.json') and len(records)==1 and records[0]['k']==0
    # Conventions checked again while reading all shells.
    f=[list(map(int,l.split()[1:])) for l in (D/'census5.txt').read_bytes().splitlines()]
    assert len(f)==6 and all(all(v==0 for v in row[4:]) for row in f)
    hist=[sum(l.startswith(f'W {i} '.encode()) for l in (D/'all4.txt').read_bytes().splitlines()) for i in range(5)]
    assert hist==[1,5,21,86,415]
    return dict(unrestricted_colors_before_matching=hist,maximum_crossing_of_sole_colored_board=84,
                radius_floor_for_85_crossings=6,alternate_common_losses_floor=11)
def cpu():return sum(sum(resource.getrusage(r)[:2]) for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');p.add_argument('--record',action='store_true');z=p.parse_args()
    t=cpu();clock=time.monotonic()
    ans=dict(graphs=phys(z.record),one_exception=complete_catalogue(),shell=native(z.full))
    cost=dict(cpu=round(cpu()-t,3),wall=round(time.monotonic()-clock,3),peak_kib=max(resource.getrusage(r).ru_maxrss for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    if z.record:(D/'replay.json').write_text(json.dumps(dict(checked=ans,cost=cost,full=z.full),indent=2)+'\n')
    else:
        # JSON stores axis and degree keys as strings.
        assert json.loads(json.dumps(ans))==data('replay.json')['checked']
    print('one exception',ans['one_exception']['remaining'],'of',ans['one_exception']['total'],'still possible;',cost)
