from bank import *
def run(t):
    st=cpu()
    s=(D.parents[1]/'phase81/five/gauge.cpp').read_text()
    s=s[:s.index('  vector<int>sites;')]+s[s.index('  int m=0;'):s.index('  if(!signatures.')]
    s=s.replace('53','50').replace('[15]','[14]').replace('i<15','i<14')
    s=s.replace('int main()', '#include "groups.cpp"\nint main()')
    s+="append(string((char*)C.data(),100),mv,m,w);\n}output();}"
    cc(t,'grp',s)
    assert sha((t/'w14').read_bytes())==json.loads((D/'bank.json').read_bytes())['checked'][1]
    with open(t/'w14','rb')as x,open(t/'grp.txt','wb')as y:
        p=sp.run([t/'grp'],check=True,stdin=x,stdout=y,stderr=sp.PIPE)
    raw=(t/'grp.txt').read_bytes();ct=list(map(int,p.stderr.split()))
    assert raw.count(b'\n')==ct[-2]
    q=dict(checked=[ct,sha(raw),len(raw)],cpu=cpu()-st,rss=resource.getrusage(-1).ru_maxrss)
    print(q);rep(D/'groups.json',q)
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
