from pathlib import Path
import argparse,gzip,hashlib,json,os,subprocess,tempfile,time
P=Path(__file__).resolve().parent
def H(data):return hashlib.sha256(data).hexdigest()
def source(packets,ids):
    body=['import MixKernel92','set_option maxRecDepth 200000','set_option maxHeartbeats 0']
    for i in ids:
        body.append('prove_mix C%d %s'%(i,json.dumps(packets[i])))
        body.append('#print axioms MixKernel92.C%d.impossible'%i)
    return '\n'.join(body)+'\n'
def main():
    if not __debug__: raise ValueError
    a=argparse.ArgumentParser()
    a.add_argument('--lean',required=True);a.add_argument('--ids',nargs='+',type=int)
    a.add_argument('--record',action='store_true');a.add_argument('--export',type=Path)
    args=a.parse_args()
    raw=(P/'packets.json.gz').read_bytes()
    pkts=json.loads(gzip.decompress(raw))
    assert len(pkts)==64
    with tempfile.TemporaryDirectory()as temp:
        d=(args.export or Path(temp)).resolve();d.mkdir(exist_ok=True)
        assert not any(d.iterdir())
        env=os.environ.copy();env['LEAN_PATH']=str(d)
        rows=[]
        def run(name,s):
            start=time.monotonic()
            file=d/(name+'.lean');file.write_bytes(s.encode())
            p=subprocess.run([args.lean,'-s','65536','-o',name+'.olean',file.name],cwd=d,
                 env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=100)
            m=p.stdout.decode()
            if p.returncode:print(m[:700]);raise RuntimeError(p.returncode)
            assert all(x not in m for x in ['sorry','native','ofReduceBool'])
            print(name,time.monotonic()-start,m[:150],flush=True)
            rows.append(dict(module=name,sha256=H(s.encode()),axioms=m.splitlines(),wall=time.monotonic()-start))
        run('MixKernel92',(P/'MixKernel92.lean').read_text(encoding='utf8'))
        batches=[[i]for i in range(3)]+[list(range(a,min(a+16,64)))for a in range(3,64,16)]
        if args.ids:batches=[args.ids]
        for ids in batches:run('Panel'+str(ids[0]),source(pkts,ids))
        if args.ids:return
        item=dict(rows=rows,archive_sha256=H(raw))
        receipt=P/'cold.json'
        if args.record:
            assert not receipt.exists()
            receipt.write_text(json.dumps(item,indent=1)+'\n')
        else:
            got=json.loads(receipt.read_text())
            for obj in (item,got):
                for r in obj['rows']:del r['wall']
            assert item==got
if __name__=='__main__':main()
