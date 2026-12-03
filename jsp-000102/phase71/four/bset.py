from barm import *
def data():
    ref={i:(h,q)for i,k,h,q in cases(40)}
    ms=[]
    for s in range(20):
        for i,vs in read(D/f'B{s:02}.json.gz')['checked']:
            h,q=ref[i]
            for v in vs:
                a=int(v,16)
                ms.append([i,h%2**32,h>>32,*q[:-1]]+[(a>>(16*j))&65535 for j in range(10)])
    return ms
if __name__=='__main__':
    b=data();print(len(b))
    for j,r in enumerate(b):print(j,*r)

