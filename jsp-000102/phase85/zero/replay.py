"""Full regeneration by default. --summary checks archived counts and tails."""
from pathlib import Path
import json,sys,subprocess as sp,tempfile
D=Path(__file__).resolve().parent
ii=[40000]+[80000]*7+[85854]
jj=[20000,320000,366402]
def batches(sizes):
    i=0
    for n in sizes:
        yield i,n
        i+=n
def replay(t):
    def call(f,*x):sp.run([sys.executable,'-B',D/(f+'.py'),str(t),*map(str,x)],check=True)
    call('bank')
    call('isolated','make')
    for i,n in batches(ii):call('isolated',i,n)
    call('tails')
    call('groups')
    call('control')
    call('project')
    call('price','make')
    for i,n in batches(jj):call('price',i,n)
def check():
    def get(f):return json.loads((D/(f+'.json')).read_bytes())['checked']
    counts,digest,size=get('bank')
    assert counts[-1][-1]==sum(ii)
    live=marks=nodes=0
    for i,n in batches(ii):
        s=get(f'iso{i}-{n}')
        assert digest==s[0] and s[2]==n
        live+=s[5][3];marks+=s[3];nodes+=s[5][4]
    extra=get('tails')[2]
    assert live==sum(a[1] for a in extra) and all(len(a)==3 for a in extra)
    print('isolated',sum(ii),marks,nodes,live,sum(a[2] for a in extra))
    g=get('groups');h=get('finish')
    assert get('control')==g and g[0][-1]==h[0][0] and h[0][-1]==sum(jj)
    marks=nodes=j=0
    for i,n in batches(jj):
        for row in get(f'price{i}'):
            assert row[0]==j and row[-1]==[] and row[-2][-1]==0
            j+=row[1];marks+=row[2];nodes+=sum(a[1] for a in row[4:-1])
        assert j==i+n
    print('touching',sum(jj),marks,nodes)
if __name__=='__main__':
    if not __debug__:raise ValueError
    if '--summary'not in sys.argv:
        with tempfile.TemporaryDirectory()as temp:replay(temp)
    check()
