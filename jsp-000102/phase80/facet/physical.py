from deficit import *
def test(d,n):
 t=cpu();w=time.monotonic()
 exe=d/'physical'
 subprocess.run(['g++','-std=c++20','-O3','-march=native',str(D/'physical.cpp'),'-o',str(exe)],check=True)
 rows=[]
 def read(n):return json.loads((D/(n+'.json')).read_text())['checked']
 ref=read('near')
 for k in n:
    if k<8:q=ref['q'][k];dig=ref['sha'][k]
    else:
       z=read('def0') if k==10 else next(r['rows'][str(k-10)]for r in (read(p.stem)for p in D.glob('multi*.json'))if str(k-10)in r['rows'])
       dig=z['sha'];q=z['q']
    f=d/f'near{k}';assert sha(f)==dig
    r=subprocess.run([exe,str(f)]+list(map(str,q)),capture_output=True,check=True)
    v=list(map(int,r.stdout.split()));assert v[0]*56==f.stat().st_size
    rows.append([k]+v)
 print(rows)
 save('physical'+str(n[0]),rows,t,w)
if __name__=='__main__':test(Path(sys.argv[1]),[int(s)for s in sys.argv[2:]if s.isdigit()]or list(range(8))+[10])

