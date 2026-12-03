"""Near candidates among 247/38 with a four- or five-hole prism."""
from pilot247 import *
from generate import code75,compile,lines
def run(d):
    start=cpu();qs,_=setup();hi=[r[:6]for r in graph(132)]
    ck=[]
    with tempfile.TemporaryDirectory()as td:
       exe=Path(td)/'scan'
       compile(code75().split('int main(')[0]+(N/'k45.cpp').read_text(),exe)
       for k in [4,5]:
          raw=(d/f'k{k}.bin').read_bytes()
          key=read(N/'pilot247.json')['checked'][k-4];assert sha(raw)==key['sha']
          lo=[r[:6] for r in struct.iter_unpack('<7I',raw)]
          name=d/f'{k}.out'
          with name.open('wb')as f:
             r=subprocess.run([exe,str(k)],input=lines([lo,hi,sorted(qs)]),stdout=f,stderr=subprocess.PIPE,check=True,timeout=73)
          stats=list(map(int,r.stderr.split()))
          assert stats[1]==key['trials']
          ck.append(dict(rows=stats,sha=sha(name.read_bytes())))
          print(k,stats,flush=True)
    obj=dict(checked=ck,cpu_s=cpu()-start,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    lock=N/'k45.json'
    if '--record'in sys.argv:lock.write_text(json.dumps(obj,indent=1)+'\n')
    assert read(lock)['checked']==ck
if __name__=='__main__':run(Path(sys.argv[1]))
