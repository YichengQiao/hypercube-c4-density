from components import *
sys.path.insert(0,str(J/'phase87/q3'))
import turbo
def source():
 s=turbo.source().decode()
 def rep(a,b):
    nonlocal s
    assert s.count(a)==1
    s=s.replace(a,b)
 rep('int hi=99;','int pay[4]={},ub[4],hi=99;')
 rep(' if(gap==2){\n    int changes=',(HERE/'pay.inc').read_text()+'\n if(gap==2){\n    int changes=')
 rep('t.hi=maxscore;','t.hi=min(maxscore,t.ub[d]);')
 rep('cp[k]=t.L[k]+y;','cp[k]=t.L[k]+y;if(cp[k]>t.ub[k])break;')
 rep('if(k==4)return rec(rec,4,rem,{t.C[0],t.C[1],t.C[2],t.C[3]});',
     '''if(k==4){
           for(int h=0;h<4;h++)if(rem+cp[X[h]]+cp[Y[h]]<t.pay[h])return false;
           return rec(rec,4,rem,{t.C[0],t.C[1],t.C[2],t.C[3]});
       }''')
 return s.encode()
