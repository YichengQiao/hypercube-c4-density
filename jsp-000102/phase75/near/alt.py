"""Independent geometry, GPU pruning and rank evaluator. Reuses scan plumbing."""
import subprocess,sys
from pathlib import Path
D=Path(__file__).resolve().parent
f=D.parents[1]/'phase73/opposite/check/fast.py'
scope={'__file__':str(f)}
exec(f.read_text().split('subprocess.run(')[0],scope)
p=scope['s']
def part(a,b):return p[p.index(a):p.index(b)]
src=(D/'alt.cpp').read_text()+part('struct Row','template<int d> U swapaxis')
src+=part('template<int d> void take','struct Perm').replace('if(!slack){','if(false){')
src+=part('struct Buf','S v{0,1,2,3,4,5};')
src+=p[p.index('DB db[2]'):].replace('22:mode==1?20','21:mode==1?21').replace('<=22','<=21')
subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-I'+sys.argv[1],'-L/usr/lib/wsl/lib','-lcuda','-o',sys.argv[2]],input=src.encode(),check=True)
