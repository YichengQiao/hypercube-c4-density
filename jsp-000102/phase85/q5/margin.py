from local import *
def load(d,gap):
 rows=[tuple(map(int,s.split()))for s in open(d/f'c{gap}')]
 out={}
 for r in rows[308:]:
    f,q,m=r[:5],r[5:10],32-r[10]
    out.setdefault(f,{})[q]=m
 S=[]
 for r in rows[:308]:
    S.append({tuple(q[i]for i in r[5:10]):m for q,m in out[r[:5]].items()})
 return S
def add(x,y):return tuple(a+b for a,b in zip(x,y))
