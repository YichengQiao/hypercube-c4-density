"""All stack reallocations in one chosen relative placement for each of the 24,414 seed pairs."""
from stacks import *
from pair import join,act,word
from find import raw_edges,square_hist,save,role
from collections import Counter
from pathlib import Path
import argparse,subprocess,tempfile,os,hashlib
def run(record):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    wall=time.monotonic();layers,prs=read();lines=[str(len(layers))]
    variants=[];codes=[]
    for H in layers:
        st,groups,neq=problem(H);out=assignments(groups,neq,4096)
        assert 0 in out and len(out)<=4096 and len(out)==len(set(out))
        G=[changed(H,st,groups,t) for t in out]
        lines.append(str(len(G)))
        for g in G:lines.append(' '.join(map(str,word(g))))
        variants.append(G);codes.append(out)
    lines.append(str(len(prs)));lines.extend(' '.join(map(str,p)) for p in prs)
    all_configs=sum(2*len(variants[i])*len(variants[j]) for i,j,*_ in prs)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'scan'
        subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',str(P/'stack_scan.cpp'),'-o',exe],check=True)
        data=subprocess.check_output([exe],input=('\n'.join(lines)+'\n').encode())
    counts=Counter();best={};improved=0
    for l,old in zip(data.splitlines(),prs,strict=True):
        i,j,m,a,b,z=map(int,l.split());assert [i,j]==old[:2] and m<=old[2]
        improved+=m<old[2];sector=len(layers[i]);counts[sector,m]+=1
        if sector not in best or m<best[sector][2]:best[sector]=[i,j,m,a,b,z,old[3],old[4:]]
    winners=[]
    for sector,(i,j,m,a,b,z,t,perm) in sorted(best.items()):
        G=variants[i][a];U=act(variants[j][b],t^(64*z),perm)
        assert len(G)==sector and role(G)[0]==role(U)[0]==6
        graph,n=join(G,U);assert n==m
        ds=[sum(x^y==1<<d for x,y in graph) for d in range(8)]
        hist=square_hist(graph,8);assert not hist[4] and ds[:7]==[85]*6+[88]
        name=f'stacks-{sector}-{598-sector}.edges'
        save(name,raw_edges(graph),record)
        winners.append(dict(file=name,edges=len(graph),spectrum=ds,squares=hist,ids=[i,j],assignment=[a,b,z],baseline_translation=t,axes=perm))
        if len(graph)>=683:print('FOUND',name,flush=True)
    check=dict(seed_classes=len(layers),choices=sum(map(len,variants)),max_choices=max(map(len,variants)),pairs=len(prs),
               tested=all_configs,improved_pairs=improved,hist=[[e,m,v] for (e,m),v in sorted(counts.items())],
               winners=winners,raw_sha256=hashlib.sha256(data).hexdigest())
    cost=dict(cpu=round(time.process_time()+sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2]),3),wall=round(time.monotonic()-wall,3),
              peak_KiB=max(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if record:(P/'stacks.json').write_text(json.dumps(dict(checked=check,cost=cost),indent=1)+'\n')
    else:assert json.loads((P/'stacks.json').read_bytes())['checked']==check
    print(all_configs,improved,[(r['file'],r['edges']) for r in winners],cost)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');run(p.parse_args().record)
