"""Minimum eleven and two preferred vertical edits."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;J=D.parents[1]
V=J/'phase88/arms'
def replace(s,a,b):
    assert a in s,a
    return s.replace(a,b)
def join():
    s=(V/'join.cpp').read_text()
    for a,b in [('int H[14]','int H[17]'),('n==5','n==3'),
       ('k>=7-n','k>=5-n && k>0'),('n-4-3*z','n-2-3*z'),
       ('m-4-z','m-2-z'),('bound.x[i]=7','bound.x[i]=11'),
       ('hsize==7+n','hsize==11+n'),('hsize<=14 && extra<=2','hsize<=17 && extra<=3'),
       ('assert(i==13);\n      for(int j=0;j<448;j++)if(!inside[pool[j]])go(pool[j],j+1);',
        (J/'phase84/one9/extra.cpp').read_text())]:
        s=replace(s,a,b)
    return replace(s,'       for(int e:B){used[e]=0;',"""
        if(n>=5)for(int x:sites)for(int r=0;r<128;r++)
            if(!bd[r] && (pc(x^r)==1)+bd[x]>=8-n)visit({x,r});
        for(int e:B){used[e]=0;""")
s=(V/'geo.py').read_text()
for a,b in [('dir[7]==7','dir[7]==11'),("(D/'join.cpp').read_text()","join()"),
    ('range(18,(25 if n==m else 33)','range(max(12,46-6*n),(29 if n==6 else 31 if n==5 else 35)'),('50-b','46-b')]:
    s=replace(s,a,b)
s=replace(s,"    data={}","    if n==6:assert all(not sp.check_output([t/'upper','6',str(k)],stderr=sp.DEVNULL)for k in [10,11,12])\n    if n==5:assert all(not sp.check_output([t/'upper','5',str(k)],stderr=sp.DEVNULL)for k in [8,9])\n    data={}")
exec(s)
