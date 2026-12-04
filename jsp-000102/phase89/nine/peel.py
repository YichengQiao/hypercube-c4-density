"""Two peeling bounds for cancellation 18 on twelve edits."""
from three import *
def build_peel(d):
 s=(J/'phase81/axis/upper.cpp').read_text()
 s=s.replace(' Shapes layer',''' assert(L==12&&target==18);
 int path[13]={};path[11]=16;
 for(int i=11;i>=2;i--)path[i-1]=path[i]-2*path[i]/i;
 int multi[16384]={};
 Shapes layer''')
 s=s.replace('Shape t=s;t.push_back(z);next.insert(canonical(t));','''Shape t=s;t.push_back(z);
    if(c+a<path[i]){
        // Such a prefix can only be needed when the full minimum
        // loss is three. Then all losses are three and no triple
        // square occurs. Every cofacial partner persists.
        for(int e:t)for(int f:squares[e])multi[f]++;
        for(int e:t){
           int share=0,unfinished=0;
           for(int f:squares[e])share+=multi[f]>=2,unfinished+=multi[f]==3;
           if(share>3 || 3-share+unfinished>L-i)skip=true;
        }
        for(int e:t)for(int f:squares[e])multi[f]=0;
        if(skip)continue;
    }
    next.insert(canonical(t));''')
 sp.run(['g++','-std=c++20','-march=native','-O3','-I',str(P),'-x','c++','-','-o',d/'peel'],input=s.encode(),check=True)
if __name__=='__main__':build_peel(Path(sys.argv[1]))
