import json,subprocess,tempfile,zipfile,sys
from pathlib import Path
P=Path(__file__).resolve().parent
old=P.parents[1]/'phase91/mix3'
sys.path.insert(0,str(old))
from replay import H,src,groups,model
def unpack(d):
 book=json.loads((old/'index.json').read_text())
 assert H((old/'proof.zip').read_bytes())==book['archive']
 for name,sha in book['sources'].items():assert H((old/name).read_bytes().replace(b'\r\n',b'\n'))==sha
 assert H(src.read_bytes().replace(b'\r\n',b'\n'))==book['drat_trim_lf']
 ex=d/'checker';cnf=d/'f.cnf';drat=d/'p.drat'
 subprocess.run(['gcc','-O2',src,'-o',ex],check=True)
 with zipfile.ZipFile(old/'proof.zip')as z:
  for i,g in enumerate(groups()):
    a=book['groups'][i];proof=z.read(str(i)+'.drat')
    assert H(proof)==a['drat']
    c,n=model(g)
    f=(f'p cnf {n} {len(c)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in c)).encode()
    assert H(f)==a['cnf']
    cnf.write_bytes(f);drat.write_bytes(proof)
    core=d/f'c{i}';trace=d/f'p{i}'
    res=subprocess.run([ex,cnf,drat,'-L',trace,'-c',core],stdout=subprocess.PIPE,check=True)
    assert b's VERIFIED'in res.stdout
    print(i,core.stat().st_size,trace.stat().st_size,flush=True)
if __name__=='__main__':
 unpack(Path('/tmp/lratmix'))
