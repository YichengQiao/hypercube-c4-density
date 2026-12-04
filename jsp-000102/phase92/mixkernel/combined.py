"""Combine the exported modules from full.py into one Fin 64 theorem."""
from full import *
def main():
    if not __debug__:raise ValueError
    a=argparse.ArgumentParser()
    a.add_argument('--lean',required=True)
    a.add_argument('--objects',required=True,type=Path)
    a.add_argument('--record',action='store_true')
    args=a.parse_args()
    d=args.objects.resolve()
    receipt=P/'combined.json'
    rows=json.loads((P/'full.json').read_text())['modules']
    for row in rows:
        f=d/(row['module']+'.lean')
        assert H(f.read_bytes())==row['sha256'] and f.with_suffix('.olean').is_file()
    env=os.environ.copy();env['LEAN_PATH']=str(d)
    src=(P/'AllMix92.lean').read_bytes().replace(b'\r\n',b'\n')
    (d/'AllMix92.lean').write_bytes(src)
    start=time.monotonic()
    before=0 if os.name=='nt'else cpu(None)
    with subprocess.Popen([args.lean,'-s','65536','-o','AllMix92.olean','AllMix92.lean'],
            cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)as p:
        text=p.communicate(timeout=120)[0].decode()
        print(text[:900])
        seconds=cpu(p)-before
        assert p.returncode==0
    lines=text.splitlines()
    assert not any(x in text for x in ['sorry','native','ofReduceBool'])
    item=dict(source=H(src),modules=len(rows),axioms=lines,cpu=seconds,wall=time.monotonic()-start)
    if args.record:
        assert not receipt.exists()
        receipt.write_text(json.dumps(item,indent=1)+'\n')
    else:
        old=json.loads(receipt.read_text())
        assert all(old[k]==item[k]for k in ['source','modules','axioms'])
if __name__=='__main__':main()
