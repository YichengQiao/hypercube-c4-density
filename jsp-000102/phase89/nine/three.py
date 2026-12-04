"""Nested 3+12 words at minimum directional incidence nine."""
import argparse,gzip,json,resource,itertools,sys,subprocess as sp,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
J=P.parents[1]
sys.path.insert(0,str(J/'phase88/flat'))
import replay
roll=replay.roll
cpu,sha=roll.geo.cpu,roll.digest
def sources():
 old=replay.sources()
 s=old['geo'].split('// Count all unordered')[0]
 s=s[:s.index('        if(weight>=0')]+s[s.index('\n    }\n  vector<int>sites;'):]
 s=s.replace('dir[7]==7','dir[7]==9').replace('dir+8)<7','dir+8)<9')
 q=old['physical'].replace('==50','==48').replace('D[7]==7','D[7]==9').replace('D+8)==7','D+8)==9')
 return dict(three=s+(P/'three.inc').read_text(),physical=q)
def compilegeo(d):
 for n,s in sources().items():
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',str(P),'-x','c++','-','-o',d/n],input=s.encode(),check=True)
if __name__=='__main__':compilegeo(Path(sys.argv[1]))
