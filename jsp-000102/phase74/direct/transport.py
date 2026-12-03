from run import *
def run(o):
 t=cpu()
 pri=json.loads((D.parent/'equality/add.json').read_text())['checked']
 assert seal(o.work/'out1')==json.loads((D/'out1.json').read_text())['checked']['stream']
 assert seal(o.exact)==pri['files']['exact'][1]
 src=(D/'all.cpp').read_text().split('int main(int argc')[0]
 src+='#define STEP 1\n#include "../../phase73/near247/export.hpp"\n'
 src+=(D/'compare.h').read_text()
 cmd=['g++','-O3','-march=native','-std=c++20','-x','c++','-I'+str(D),'-','-o',o.work/'check']
 subprocess.run(cmd,input=src.encode(),check=True)
 with o.exact.open('rb')as f:out=subprocess.check_output([o.work/'check',o.work/'out1'],stdin=f,timeout=55)
 v=[list(map(int,row.split()))for row in out.splitlines()]
 assert v==[[37]+row[:7]+row[9:11]for row in pri['rows']]
 ck=dict(rows=v,counts=list(map(sum,zip(*v)))[6:],sha=hashlib.sha256(src.encode()).hexdigest())
 obj=dict(checked=ck,cpu_s=cpu()-t)
 fn=D/'transport.json'
 if o.record:fn.write_text(json.dumps(obj,indent=2)+'\n')
 assert json.loads(fn.read_text())['checked']==ck
 print(ck['counts'],cpu()-t)
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('work',type=Path);a.add_argument('exact',type=Path);a.add_argument('--record',action='store_true')
 run(a.parse_args())
