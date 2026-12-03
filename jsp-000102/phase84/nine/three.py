from pathlib import Path
import sys
J=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(J/'phase83/top'))
from eleven import *
def rows():
    first=[r for r in groups(15) if r[0]==9 and r[3]==3]
    assert set(r[1]for r in first)=={12,14,16,18}
    assert all(r==[9,12,34,3,8,4,[20]]for r in first if r[2:3]==[34]and r[4]==8)
    return first
def fix(t):
    src=(t/'join.cpp').read_text()
    sc=(HERE/'screen.cpp').read_text()
    sc=sc[sc.index("  unsigned char p["):sc.index("  cout<<flag")]
    sc="bool validWord(const V& w){\n"+sc+"return flag==2;}\n"
    # Distinct namespace to isolate physical square helper functions.
    sc='namespace Check {\n#include "symmetry.hpp"\n'+sc+'}\n'
    src=src.replace("int main(",(HERE/'quick.inc').read_text()+sc+"int main(")
    src=src.replace("assert(argc == 5);","assert(argc == 5);Check::geometry();")
    src=src.replace("Profile high=label(B).axes;","Profile high=accel(B);")
    src=src.replace("out.insert(Canon::canonical(T));","assert(T.size()==15);if(!Check::validWord(T))continue;out.insert(Canon::canonical(T));")
    (t/'fast.cpp').write_text(src)
    sp.run(['g++','-I',R,'-O3','-std=c++20','-mpopcnt',t/'fast.cpp','-o',t/'join'],check=True)
def prepfiles(t,debug=False):
    rr=rows()
    roots(t);build(t);rare.seedgen(t)
    sp.run(['g++','-O3','-mpopcnt','-std=c++20',HERE/'shell.cpp','-o',t/'shell'],check=True)
    files={(r[1],r[3]) for r in rr}|{(r[2],r[4])for r in rr}
    for d,k in sorted(files):
        dest=t/f's{d}_{k}'
        if debug and (d,k)!=(34,8):
            path=Path('/tmp/el83')/dest.name
            if not path.is_file():path=Path('/tmp/mid82')/dest.name
            if path.is_file():dest.symlink_to(path);continue
        exe='rare' if d==34 else 'seed'
        cmd=[t/exe,str(k),str(d)]
        if(d,k)==(34,8):cmd=[t/'shell']
        print('seed',d,k,flush=True)
        with dest.open('wb')as f:sp.run(cmd,stdout=f,check=True)
    fix(t);mid.groups=lambda _:rr
    mid.trial(t,[9],skip=False)
if __name__=='__main__':
    t=Path('/tmp/k384');t.mkdir(exist_ok=True)
    prepfiles(t,True)
