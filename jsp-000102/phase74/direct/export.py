from bank import *
def export(o):
 t=cpu();p=o.work
 rec=json.loads((D/'out1.json').read_text())['checked']
 assert seal(p/'out1')==rec['stream']
 dual=json.loads((D.parent/'equality/pairs0-421.json').read_text())['checked']
 assert [r[1:9]for r in rec['rows']]==dual['by_quota']
 subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'export.cpp','-o',p/'export'],check=True)
 with (p/'three').open('wb')as f:
    out=subprocess.run([p/'export',p/'out1'],stdout=f,stderr=subprocess.PIPE,check=True,timeout=40)
 ck=[list(map(int,r.split()))for r in out.stderr.splitlines()]
 assert ck[0]==rec['counts'][:1:-1]
 assert [r[1:6]+[37,r[6]+r[7]]for r in rec['rows']if three(r[:6])]==ck[1:]
 rows=len((p/'three').read_bytes().splitlines())
 assert rows==sum(r[10]for r in rec['rows']if three(r[:6]))
 checked=dict(stream=seal(p/'three'),counts=ck,rows=rows)
 obj=dict(checked=checked,cpu=cpu()-t);print(obj)
 path=D/'export.json'
 if o.record:path.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert json.loads(path.read_text())['checked']==checked
if __name__=='__main__':
 x=argparse.ArgumentParser();x.add_argument('work',type=Path);x.add_argument('--record',action='store_true')
 export(x.parse_args())
