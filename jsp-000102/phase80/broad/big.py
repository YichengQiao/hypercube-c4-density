from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent
root=here.parents[1]
def build(d):
 c=(root/'phase79/lights/local.cpp').read_text().split('int main(')[0]
 c=c.replace('int split_depth=0;', 'int split_depth=0,N,T;')
 c=c.replace('j<15;', 'j<N;').replace('i<15;', 'i<N;')
 c=c.replace('assert(defects==53);','valid=(N==11?defects==37:N==12?(defects==36 || defects==38):N==13?defects==41:defects==46);').replace('struct Case{','struct Case{ bool valid;')
 c=c.replace('zmo=0','zmo=2*T').replace('zmax=0','zmax=5*T')
 c=c.replace('qU+=u;qG+=g;qH[pc(x)%2]+=h;', 'if(a+b){qU+=u;qG+=g;qH[pc(x)%2]+=h;}')
 c=c.replace('if(qU+opp>left || qG>=zmo','if(qH[0]+qH[1]+(3-T)*(15-N-T)>2*K || qU+opp>left || qG>=zmo')
 c=c.replace('for(int d=lo;d<=hi;d++){','if(!a&&!b) continue;for(int d=lo;d<=hi;d++){')
 c=c.replace('r=pc(m);','r=T+pc(m);').replace('room=candidates.size()-1-3*r;assert(room>=0&&room<=10);','room=int(candidates.size())+T*(15-N-T)-1-3*r;')
 # A lone addition must have unblocked source endpoint sum <=7.
 c=c.replace('zmo=2*T','zmo=2*T-(N==14)').replace('room=int(candidates.size())', 'room=-(N==14)+int(candidates.size())')
 c=c.replace('+(3-T)*(15-N-T)>2*K', '+(3-T)*(15-N-T)+(N==14)>2*K')
 c+= (here/'main.cpp').read_text()
 (d/'big.cpp').write_text(c)
 subprocess.run(['g++','-O3','-march=native','-std=c++20',str(d/'big.cpp'),'-o',str(d/'b')],check=True)
