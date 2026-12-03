"""Regenerate physical LRAT proofs with the *unaugmented* grouped formula."""
from pathlib import Path
import sys,hashlib,json,gzip,os,argparse
D=Path(__file__).resolve().parent
J=D.parents[1]
T=J/'phase72/p246/lean'
from group13 import groups,read
def catalogue():
    gs=groups();ws={z['id']:z for z in read('words.json.gz')}
    ix=[i for i,(_,q) in enumerate(gs)if any(min(z)==36 for z in q)]
    assert len(ix)==661 and len(ws)==16 and set(ws)<=set(ix)
    out=[]
    for i in ix:
        h,q=gs[i];q=[z for z in q if min(z)==36]
        if i in ws:
            a=ws[i]
            out.append(('words',i,(h,q),a['words'],a['sha'],a['trace'],a['bytes'],500000))
        else:
            out.append(('empty',i,(h,q),None,None,None,0,500000))
    assert sum(len(r[2][1])for r in out)==1210
    return out
def main(args):
    src=(T/'build.py').read_text().split("if __name__=='__main__':")[0]
    src=src.replace('assert sha(doc)==lock','assert lock is None or sha(doc)==lock')
    src=src.replace('assert sha(proof)==seals and len(proof)==size',
                    "assert seals is None or (sha(proof)==seals and len(proof)==size)\n                ledger.append([ix,key,h,goals,sha(doc),sha(proof),len(proof)])")
    src=src.replace("P246_","Facet73_").replace("file=D/(name+'.json')","file=HERE/(name+'.json')")
    src=src.replace("if args:usage.update(json.loads(subprocess.check_output(args+[mod],text=True)))",
        """if args:
                usage.update(json.loads(subprocess.check_output(args+[mod],text=True)))
                used=cpu()-start+(sum(r['cpu_s']for r in usage.values())if win else 0)
                print(mod,round(used,3),flush=True)
                if used>stop:raise RuntimeError('CPU budget')""")
    z={'__file__':str(T/'build.py'),'__name__':'inherited','HERE':D,'ledger':[],'stop':args.stop}
    exec(compile(src,str(T/'build.py'),'exec'),z)
    z['catalogue']=catalogue;z['build'](args)
    ledger=json.dumps(z['ledger'],separators=(',',':')).encode()
    dest=D/('physical%d-%d.json.gz'%tuple(args.batch))
    if args.record:dest.write_bytes(gzip.compress(ledger,mtime=0))
    elif dest.is_file():assert gzip.decompress(dest.read_bytes())==ledger
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--batch',type=int,nargs=2,default=[0,661])
    ap.add_argument('--stop',type=int,default=900)
    ap.add_argument('--lean',type=Path)
    ap.add_argument('--export',type=Path)
    ap.add_argument('--record',action='store_true')
    main(ap.parse_args())
