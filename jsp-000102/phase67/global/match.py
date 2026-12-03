"""Enumerate symmetric integral missing-pair capacities for each surviving signed board."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys,subprocess,time
from tempfile import TemporaryDirectory
D=Path(__file__).resolve().parent;OLD=D.parents[1]/'phase66/global'
sys.path.insert(0,str(OLD))
import boards446
def cases():
    out=[]
    for i,(ell,m,ws) in enumerate(boards446.group()):
        if i==9:continue
        act=[p for p in boards446.maps() if boards446.transform(m,p)==m and boards446.transform(ell,p)==ell]
        done=set()
        for w in ws:
            if w in done:continue
            orb={boards446.board_map(w,p) for p in act};assert orb<=set(ws)
            done.update(orb)
            marks=Counter(w)
            cap=[(sum(((x>>(u//2))&1)==u%2 and ((x>>(v//2))&1)==v%2 for x in boards446.ROOT)%2+2*marks[16*u+v]) if u//2!=v//2 else 0 for u,v in combinations(range(16),2)]
            out.append((i,m,w,len(orb),cap))
    assert len(out)==307
    return out
def main():
    rows=cases()
    inp=str(len(rows))+'\n'+'\n'.join(' '.join(map(str,(*m,*c))) for i,m,w,n,c in rows)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'match'
        subprocess.run(['g++','-std=c++20','-O3',str(D/'bmatch.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([exe,sys.argv[1] if len(sys.argv)>1 else '100'],input=inp,text=True)
    ans=[]
    for i,line in enumerate(raw.splitlines()):
        k,n,c=map(int,line.split());assert k==i
        ans.append((i,rows[i][0],n,c))
    print(Counter(x[2] for x in ans).most_common(30));print('zero by orbit',Counter(x[1] for x in ans if x[2]==0),'nodes',sum(x[3] for x in ans))
if __name__=='__main__':main()

