"""Regenerate marked neighbours with the adjacency-list isomorphism implementation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import json,subprocess
H=Path(__file__).resolve().parent;J=H.parents[1]
def get(active):
    source=(J/'phase16/price/independent.cpp').read_text()
    marker='    using Triple=pair<Label,Label>;'
    assert source.count(marker)==1
    source=source.partition(marker)[0]+r'''
    for (int i=0;i<n;i++) for (int j=0;j<7;j++) {
        const auto& a=all[14*i+2*j];const auto& b=all[14*i+2*j+1];
        const auto& left=extensions(a.near);const auto& right=extensions(b.near);
        for(int side=0;side<2;side++) for(const auto& [far,v,lab]:(side?right:left)){
            cout<<"E "<<i<<" "<<2*j+side<<" "<<v;
            for(int x:far)cout<<" "<<x;
            cout<<"\n";
        }
        for (const auto& [f,x,l]:left) for (const auto& [g,y,r]:right)
            for(const auto& [h,z,top]:extensions(f)) if(h==g && !(a.vertical&x&y&z)){
                cout<<"B "<<i<<" "<<j<<" "<<x<<" "<<y<<" "<<z;
                for(int u:f) cout<<" "<<u; for(int u:g)cout<<" "<<u;cout<<"\n";
            }
    }
}
'''
    # The old translation/permutation routine and plane-intersection geometry are disjoint from cliques.cpp.
    lines=[f'{len(active)} 0']
    for h,_,_ in active:
        val=int(h,16);es=iter(range(448));adj=[0]*128
        for i in range(7):
            for x in range(128):
                if x>>i&1:continue
                k=next(es)
                if (val>>k)&1:adj[x]|=1<<i;adj[x^(1<<i)]|=1<<i
        lines.append(' '.join(map(str,adj)))
    with TemporaryDirectory() as t:
        base=Path(t);src=base/'audit.cpp';src.write_text(source);exe=base/'audit'
        subprocess.run(['g++','-std=c++20','-O2',src,'-o',exe],check=True)
        ot=subprocess.check_output([exe],input='\n'.join(lines),text=True)
    edges=[(x,x^(1<<i)) for i in range(8) for x in range(256) if not x&(1<<i)];index={e:k for k,e in enumerate(edges)}
    bottom_projection=[k for k,(x,y) in enumerate(edges) if y<128]
    assert len(bottom_projection)==448
    def y(x,i,side):return (x%(1<<i))|((x>>i)<<(i+1))|(side<<i)
    def pos(i,side):
        block=[]
        for a in range(6):
            for x in range(64):
                if x>>a&1:continue
                block.append(index[(128+y(x,i,side),128+y(x^(1<<a),i,side))])
        block+= [index[(y(x,i,side),128+y(x,i,side))] for x in range(64)]
        return block
    coords=[pos(q//2,q%2) for q in range(14)]
    def make(i,q,flags,vert):
        values=[(flags[x]>>a)&1 for a in range(6) for x in range(64) if not x>>a&1]+[(vert>>x)&1 for x in range(64)]
        return sum(bit<<e for bit,e in zip(values,coords[q],strict=True))
    cases=[[set() for _ in range(14)] for _ in active];boards=set()
    for line in ot.splitlines()[len(active):]:
        tag,*vv=line.split();i,q,*args=map(int,vv)
        if tag=='E':
            v,*far=args;cases[i][q].add(make(i,q,far,v))
        else:
            assert tag=='B'
            x,yv,z,*both=args;B=int(active[i][0],16)
            board=sum(((B>>j)&1)<<e for j,e in enumerate(bottom_projection))
            board|=make(i,2*q,both[:64],x)|make(i,2*q+1,both[64:],yv)
            board|=sum(((z>>x)&1)<<index[(128+y(x,q,0),128+y(x,q,1))] for x in range(64))
            boards.add(board)
    mask=[sum(1<<p for p in row) for row in coords]
    result=[]
    for options in cases:
        adj=[0]*14
        for p,q in combinations(range(14),2):
            seen=mask[p]&mask[q]
            match=not {v&seen for v in options[p]}.isdisjoint(v&seen for v in options[q])
            if match:adj[p]|=1<<q;adj[q]|=1<<p
        result.append(adj)
    return result,sorted(boards)
if __name__=='__main__':
    from overlap import ticket_info
    r,b=get(ticket_info());ref=json.loads((H/'overlap.json').read_bytes())['checked']
    assert r==[n for h,n in ref['patterns']]
    from collections import Counter
    print('adjacency rows',len(r),'two opposite pairs',len(b),'edge bins',Counter(x.bit_count() for x in b))
