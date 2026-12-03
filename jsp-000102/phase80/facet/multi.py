from deficit import *
def go(d,m):
 t=cpu();w=time.monotonic()
 exe=d/'mc'
 subprocess.run(['g++','-std=c++20','-O3','-march=native',str(D/'multi.cpp'),'-o',str(exe)],check=True)
 f=d/'single'
 assert sha(f)==json.loads((D/'deficient.json').read_text())['checked']['sha']
 with (d/'data').open('rb')as h:
    z=subprocess.run([exe,f,'1',str(m),d/'near1'],stdin=h,check=True,stderr=subprocess.PIPE,timeout=int(far.os.environ.get('CAP_SECONDS',720)))
 text=z.stderr.decode().strip();print(text,flush=True)
 rows={}
 for i in range(6):
    if (m>>i)&1:
       rows[str(i)]=dict(q=quotas()[i],sha=sha(d/('near1'+str(i))))
 save(f'multi{m}',dict(text=text,rows=rows),t,w)
if __name__=='__main__':go(Path(sys.argv[1]),int(sys.argv[2]))

