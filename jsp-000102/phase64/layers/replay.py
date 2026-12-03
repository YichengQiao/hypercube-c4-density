"""Default: independently verify each physical witness. --full: reproduce the finite search."""
from physical import *
from itertools import islice
import json, subprocess, tempfile, sys, time

def winner(seed,axis,kind,row):
    a,b=shores(read(seed+'.edges'),axis)
    L,R=(b,a) if row['reversed'] else (a,b)
    assert len(row['switches'])==2
    L,R=(flip(g,*params) for g,params in zip((L,R),row['switches']))
    p=next(islice(permutations(range(7)),row['pi'],None))
    R=relocate(R,p,row['translation'])
    if row['reversed']:L,R=R,L
    assert len(L)==row['left_edges'] and len(L)+len(R)==598
    y=[x+y for x,y in zip(describe(L,7)['directions'],describe(R,7)['directions'])]
    assert y==[85+3*(i==row['heavy']) for i in range(7)]
    g,m=glue(L,R);assert m==row['matching']
    info=describe(g,8);assert not info['squares'][-1]
    return g,info

def search(record):
    import resource
    start=time.monotonic();c0=time.process_time()
    phases=[];observations={}
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for prog in ('gauge','defect','relative'):
            subprocess.run(['g++','-std=c++20','-O3','-march=native',P/(prog+'.cpp'),'-o',t/prog],check=True)
        for seed,axis,kind in [('control',7,'extended')]+[('mixed',i,'gauge') for i in range(8)]:
            ab=shores(read(seed+'.edges'),axis)
            source=''.join(' '.join(map(str,as_bank(a)))+'\n' for a in ab).encode()
            with (t/'table').open('wb') as f:
                command=[t/'defect','4','1','297','dump'] if kind=='extended' else [t/'gauge','4','scan','dump']
                subprocess.run(command,input=source,stdout=f,check=True)
            with (t/'table').open('rb') as f:
                pre=[];line=f.readline()
                while line and not line.startswith(b'X '):
                    pre.append(line.decode().strip());line=f.readline()
                f.seek(-len(line),1);offset=f.tell()
                if kind=='gauge' and int(pre[-1].split()[-1])==0:scan=[]
                else:
                    with (t/'table').open('rb',buffering=0) as native:
                        native.seek(offset)
                        scan=subprocess.run([t/'relative']+(['edit'] if kind=='extended' else []),stdin=native,
                                            check=True,capture_output=True).stdout.decode().splitlines()
                f.seek(offset); tables=[]
                for _ in range(2):
                    head,n=f.readline().split();assert head==b'X';n=int(n); tables.append([])
                    for i in range(n):
                        parts=f.readline().split(None,3)
                        tables[-1].append([int(parts[0]),int(parts[1]),int(parts[2]) if kind=='extended' else 448])
                post=[s.decode().strip() for s in f]
            rows=[];positions=0
            for line in scan:
                n,changes,count,m,attain,i,j,pi,tr,h,rev=map(int,line.split()[1:])
                params=[tables[rev][i],tables[1-rev][j]]
                assert sum(z!=448 for _,_,z in params)==changes
                r=dict(left_edges=n,changed_edges=changes,positions=count,matching=m,ties=attain,
                       switches=params,pi=pi,translation=tr,heavy=h,reversed=rev)
                g,info=winner(seed,axis,kind,r);r['physical']=info
                key=f'{seed}-{axis}-{n}-{changes}'
                observations[key]=(g,info);rows.append(r);positions+=count
            intended=(sum(int(s.split()[-1]) for s in pre if s.startswith('T ')) if kind=='extended'
                      else int(pre[-1].split()[-1]))
            assert positions==intended
            phases.append(dict(seed=seed,axis=axis,kind=kind,counts=pre+post,positions=positions,winners=rows))
    run=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_seconds=round(time.process_time()-c0+run.ru_utime+run.ru_stime,3),
              wall_seconds=round(time.monotonic()-start,3),
              peak_kib=max(run.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    keys=['control-7-299-0','control-7-298-2']
    ranked=sorted(((-len(g),key) for key,(g,info) in observations.items() if key.startswith('mixed')))
    if ranked:keys.append(ranked[0][1])
    graph_files={}
    for key in keys:
        g=observations[key][0];name=key+'.edges'
        if record:write(name,g)
        assert read(name)==g;graph_files[key]=digest(name)
    out=dict(inputs={s:digest(s+'.edges') for s in ('control','mixed')},phases=phases,edge_files=graph_files)
    fn=P/'results.json'
    if record:fn.write_text(json.dumps(dict(checked=out,cost=cost),indent=1)+'\n')
    else:assert json.loads(fn.read_bytes())['checked']==out
    print(cost, [(s['axis'],s['positions']) for s in phases])

def physical():
    data=json.loads((P/'results.json').read_bytes())['checked'];actual={}
    for seed,hashcode in data['inputs'].items():
        assert digest(seed+'.edges')==hashcode;test=describe(read(seed+'.edges'),8);assert test['edges']==682 and not test['squares'][4]
    for ph in data['phases']:
        for r in ph['winners']:
            g,info=winner(ph['seed'],ph['axis'],ph['kind'],r);assert info==r['physical']
            k=f"{ph['seed']}-{ph['axis']}-{r['left_edges']}-{r['changed_edges']}"
            if k in data['edge_files']:assert digest(k+'.edges')==data['edge_files'][k] and read(k+'.edges')==g
            actual[k]=len(g)
    g=read('control.edges');bad=set(g);x,y=next((x,y) for x in range(128) for y in (x+128,) if (x,y) not in g and describe(g|{(x,y)},8)['squares'][4]==1)
    bad.add((x,y));info=describe(bad,8);assert info['edges']==683 and sorted(info['directions'])==[85]*7+[88] and info['squares'][4]==1
    print('physical maxima',actual,'negative control added edge',x,y)

if __name__=='__main__':
    if '--record' in sys.argv or '--full' in sys.argv:search('--record' in sys.argv)
    physical()
