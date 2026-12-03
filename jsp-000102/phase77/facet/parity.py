from twins import *
from survey import source
def run(d):
 t=cpu(); q=[p for p in itertools.combinations_with_replacement(range(18,23),5)if sum(p)==102 and sum(v%2 for v in p)==4]
 exe=d/'stat'
 compile(source(),exe)
 z=subprocess.run([exe],input=''.join(' '.join(map(str,v))+'\n'for v in q).encode(),capture_output=True,check=True,timeout=42)
 r=dict(checked=[list(map(int,s.split()))for s in z.stderr.splitlines()],cpu=cpu()-t)
 print(r);file=D/'parity.json'
 if '--record'in sys.argv:file.write_text(json.dumps(r,indent=1)+'\n')
 assert json.loads(file.read_text())['checked']==r['checked']
if __name__=='__main__':run(Path(sys.argv[1]))
