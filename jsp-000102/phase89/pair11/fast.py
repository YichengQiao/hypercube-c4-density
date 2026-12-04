import geo,limits,sys
from pathlib import Path
t=Path(sys.argv[1]).resolve()
l=limits.table(t)
s=geo.join()
opt='int minpref[7]={};\n'
s=opt+geo.replace(s,'if(c<0||c>6*(14-i))','if(c<0||c>6*(14-i)||c>need-minpref[i+1-(m+z)])')
code=''.join('if(n==%d&&need==%d){int val[7]={%s};copy(val,val+7,minpref);}'%(n,c,','.join(map(str,v)))for n,c,v in l)
s=geo.replace(s,'Shape B(m);',code+'\n Shape B(m);')
s=geo.replace(s,'>=8-n)visit({x,r});',""">=8-n){
    if(n==6&&need>=8&&pc(x^r)>2){
       bool near=false;
       for(int j=0;j<7;j++)if(bd[r^(1<<j)])near=true;
       if(!near)continue;
    }
    visit({x,r});
}""")
geo.join=lambda:s
geo.run(t,2,int(sys.argv[2]))
