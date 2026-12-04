"""Minimum-nine geometry for one preferred vertical edit."""
from pathlib import Path
import importlib.util,sys,json
D=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('nine',D/'geo.py')
nine=importlib.util.module_from_spec(spec);spec.loader.exec_module(nine)
g,edit,J,V,sp,cpu=nine.g,nine.edit,nine.J,nine.V,nine.sp,nine.cpu
rows=nine.rows
standard=nine.join
def join():
    s=standard()
    s=edit(s,'int H[15]','int H[16]')
    s=edit(s,'hsize<=15 && extra<=2','hsize<=16 && extra<=3')
    s=edit(s,'assert(i==13);\n      for(int j=0;j<448;j++)if(!inside[pool[j]])go(pool[j],j+1);',
           (J/'phase84/one9/extra.cpp').read_text())
    s=edit(s,'if(k<=2 && k>=6-n && k>0)sites.push_back(x);',"""if(n==6 && k==0 && need>=8){
              bool close=false;
              for(int l=0;l<7;l++)close|=deg[128+(x^(1<<l))]>0;
              if(!close)continue;
          }
          if(k<=2 && k>=6-n)sites.push_back(x);""")
    return edit(s,'if(n==6)for(int x:sites)','if(false)for(int x:sites)')
nine.D=D;nine.join=join
def run(t,z,n,pilot=False):
    assert z==1 and 4<=n<=7
    nine.run(t,z,n,pilot)
    assert all(not sp.check_output([t/'upper','5',str(j)],stderr=sp.DEVNULL) for j in (8,9,10))
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]).resolve(),int(sys.argv[2]),int(sys.argv[3]),'--pilot'in sys.argv)
