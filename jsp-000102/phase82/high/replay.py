"""Read-only Linux/WSL replay of the D55 high-distance small-crossing cases."""
from geometry import P,cpu
import argparse,gzip,json,os,resource,subprocess,sys,time
def read(key):
    return json.loads(gzip.decompress((P/(key+'.gz')).read_bytes()))['checked']
def audit():
    groups=read('words')['words']
    assert [len(groups[str(g)])for g in (30,28,26,24)]==[3,41,84,372]
    assert len(read('close')['words'])==39 and not read('close')['tail']
    assert len(read('dist')['words'])==7
    assert all(not read(f'tri-{T}')['tail'] for T in (15,17))
    assert len(read('flat')['words'])==4998
    left=[j for i in range(0,4998,500)for j in read(f'fast-{i}')['ids']]
    assert left==sorted(set(left)) and len(left)==774
    assert left==[j for i in range(0,774,100)for j in read(f'field-{i}')['ids']]
    for start,stop in ((0,500),(500,800)):
        ids={row[0] for i in range(start,stop,100)for row in read(f'field-{i}')['tail']}
        for _,_,_,out in read(f'rich{start}'):
            assert set(out)<=ids
            ids=set(out)
    assert [len(read(p+'verified'))for p in ('','f0-','f500-')]==[46,116,93]
    c=read('cross')
    assert c['high']==c['mid']==5009 and c['mid_only']==c['high_only']==[]
def main():
    if not __debug__:raise RuntimeError('Use with assertions enabled')
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true',help='Regenerate all geometry and density filters')
    p.add_argument('--cross',action='store_true',help='Require ../mid/three.gz and compare both catalogues')
    a=p.parse_args();audit()
    begin=cpu();wall=time.monotonic()
    steps=[]
    if a.full:steps+=['geometry','sweep','close','dist','triple','flat','fast','filter','rich']
    if a.cross:steps+=['cross']
    steps+=['tails','tails --flat 0','tails --flat 500']
    for arg in steps:
        name,*flags=arg.split()
        subprocess.run([sys.executable,'-B',P/f'{name}.py',*flags],cwd=P,check=True)
    print(dict(cpu=cpu()-begin,wall=time.monotonic()-wall,peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
               steps=steps,certificates=255))
if __name__=='__main__':main()

