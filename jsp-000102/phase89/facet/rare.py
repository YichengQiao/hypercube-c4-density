"""Nine difficult high placements in physical slot order."""
from ultra import *
def generate(d):
 _,rows=data(d,True)
 z=[]
 for group,E in rows.items():
    g,l,h,n,*D=E[0]
    assert g==group
    for j,c,r,*H in E[1:n+1]:
       z.append(dict(group=g,index=j,far_low=D,far_high=H[6:],far_join=r,high=H[:6],high_fee=c,low_min=l))
 return z
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:
    rows=generate(Path(d));f=HERE/'rare8.json'
    if '--record'in sys.argv:f.write_text(json.dumps(rows,indent=2)+'\n')
    else:assert json.loads(f.read_text())==rows
