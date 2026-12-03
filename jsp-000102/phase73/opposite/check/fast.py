"""Semantically identical scan with duplicate tests only for nontrivial stabilizers."""
from pathlib import Path
import subprocess,sys
D=Path(__file__).resolve().parent
a=(D.parents[2]/'phase72/bulk/alternative.cpp').read_text()
s=(D/'check.cpp').read_text()
def repl(x,y):
    global s
    assert s.count(x)==1
    s=s.replace(x,y)
repl('bank(DB&db,S goal,W mass)','bank(DB&db,S goal,W mass,vector<unsigned char>&unique)')
repl('out.push_back(b);','out.push_back(b);unique.push_back(n==46080);')
repl('vector<G> b[2]={bank(db[0],h,expect[2]),bank(db[1],l,expect[3])};',
     'vector<unsigned char> unique[2];vector<G> b[2]={bank(db[0],h,expect[2],unique[0]),bank(db[1],l,expect[3],unique[1])};')
repl('if(!got[t].insert(g).second)return;','if(!unique[k][seed]&&!got[t].insert(g).second)return;')
src=a[:a.index('struct Data{')]+a[a.index('struct Result{'):a.index('#ifdef GPU')]+s
subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-I'+sys.argv[1],'-L/usr/lib/wsl/lib','-lcuda','-o',sys.argv[2]],input=src.encode(),check=True)
