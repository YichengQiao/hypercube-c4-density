from zero import *
from collections import Counter
def key(t):
    s=(J/'phase82/mid/key.cpp').read_text().replace('55>','52>').replace('==55','==52').replace('../radius/','../../phase82/radius/')
    (t/'key.cpp').write_text(s)
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',D,t/'key.cpp','-o',t/'key'],check=True)
    w=words(t)
    src=''.join('0 16 '+' '.join(map(str,z))+'\n'for z in w)
    ids=list(map(int,sp.check_output([t/'key'],input=src,text=True).split()))
    assert len(ids)==len(w) and all(j<=i and ids[j]==j for i,j in enumerate(ids))
    groups={j:w[j] for j in sorted(set(ids))}
    print('classes',len(groups),'spikes',Counter(max(Counter(e%8 for e in z).values())for z in groups.values()))
    return groups
if __name__=='__main__':key(Path(sys.argv[1]))
