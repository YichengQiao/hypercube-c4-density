from models import *
def room(row):
    id,j,t,n,*cells=row
    x,y,d,e=(cells[5*i:5*(i+1)]for i in range(4))
    w,u,v,h=cells[20:]
    assert h.bit_count()==11 and not (h&w&u&v)
    E=[]
    for side,sheet,mask in [(0,0,x),(0,1,y),(1,0,d),(1,1,e)]:
       for i,W in enumerate(mask):
           slots=[z+64*sheet+32*side for z in range(32)if z>>i&1==0]
           E.extend((z,z+2**i)for l,z in enumerate(slots)if W>>l&1)
    for bit,shift,W in [(5,0,u),(5,64,v),(6,0,w),(6,32,h)]:
        E.extend((z+shift,z+shift+2**bit)for z in range(32)if W>>z&1)
    return E
def inputs(lines,near):
    far=[room(list(map(int,l.split()[1:])))for l in lines if l.startswith('live ')]
    assert len(near)==16 and len(far)==8
    graphs=near+far
    for F in graphs:
        E=set(map(tuple,F))
        assert len(E)==len(F)==299
        for i in range(7):
            for j in range(i):
                a,b=1<<i,1<<j
                for x in range(128):
                    if x&(a|b):continue
                    assert not {(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}<=E
    return ''.join('299\n'+''.join(f'{u} {v}\n'for u,v in E)for E in graphs)
if __name__=='__main__':print(inputs(sys.stdin,verify()))
