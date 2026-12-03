"""Independent square-hitting and isometry scan, using vertex covers."""
from review import *
def test(seconds):
    t=cpu()
    _,inputs=info()
    source='#include<bits/stdc++.h>\nusing namespace std;using W=uint64_t;using U=unsigned;using G=array<W,7>;\n'
    source+=(N/'review.cpp').read_text().split('int main(')[0]+(N/'direct.cpp').read_text()
    with tempfile.TemporaryDirectory()as td:
       p=Path(td)/'direct'
       subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',p],input=source.encode(),check=True)
       r=subprocess.check_output([p],input=''.join(' '.join(map(str,z))+'\n'for z in inputs).encode(),timeout=seconds)
    ck=list(map(int,r.split()))
    assert ck[0]==len(inputs)and ck[2]==len(inputs)*(len(inputs)+1)//2*645120
    obj=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=N/'direct.json'
    if '--record'in sys.argv:f.write_text(json.dumps(obj,indent=1)+'\n')
    assert json.loads(f.read_text())['checked']==ck
    print(obj)
if __name__=='__main__':test(int(sys.argv[1]))
