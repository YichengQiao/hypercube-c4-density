from scan71 import *
def build(C,tables):
    far=read(J/'phase70/adj/far4.json.gz')['checked']['rows']
    grouped={}
    for z,idx,r,*rest in tables:
        if not z:continue
        key=(r,*C[idx][:2]);grouped[key]=max(z,grouped.get(key,0))
    return [[i,*far[k],a,b,z]for i,((k,a,b),z)in enumerate(sorted(grouped.items()))]

