"""Check and optionally rebuild the 109-row Lean reduction in a fresh directory."""
import argparse,gzip,hashlib,json,subprocess,sys,tempfile,zipfile
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase68/h11sat'))
from compile import run
def sha(x):return hashlib.sha256(x).hexdigest()
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def lines(rows):return ''.join(' '.join(map(str,r))+'\n' for r in rows).encode()

def inputs():
    raw=read(D/'base.json.gz')
    ids=json.loads((D/'geometry247.json').read_bytes())['checked']['parity_and_physical']
    decisions=read(D/'proofs247.json.gz')['checked']
    assert ids==list(map(int,decisions['needed'])) and decisions['remaining_ids']==[114,256,384]
    data=[[i]+raw[i][1]+raw[i][2]+sum(raw[i][3],[]) for i in ids]
    qs=[key+cost+charts for (key,cost),charts in zip(decisions['query_keys'],decisions['query_charts'],strict=True)]
    assert len(data)==109 and all(len(r)==29 for r in data)
    assert len(qs)==32 and all(len(q)>=15 and sum(q[6:14])==247 for q in qs)
    return {'tri-rows.txt':lines(data),'tri-queries.txt':lines(qs),
            'Moment69.lean':(D.parent/'three246/Moment69.lean').read_bytes(),
            'marked.txt':(D.parent/'three246/marked.txt').read_bytes(),
            'Triple69.lean':(D/'Triple69.lean').read_bytes()}

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path);p.add_argument('--pack',type=Path,help='directory exported by lrat247.py')
    p.add_argument('--receipt',type=Path);a=p.parse_args()
    data=inputs()
    modules=['Check68']+['Three247Batch'+str(i) for i in range(10)]+['Three247','Moment69','Triple69']
    data['modules.txt']=('\n'.join(modules)+'\n').encode()
    file=D/'lean-source.zip'
    if a.pack:
        for src in a.pack.iterdir():
            if src.suffix in {'.txt','.ids','.lean','.lrat'} and src.name not in data:data[src.name]=src.read_bytes()
        with zipfile.ZipFile(file,'w') as z:
            for name,b in sorted(data.items()):
                info=zipfile.ZipInfo(name,(2026,12,3,0,0,0));info.create_system=3;info.external_attr=0o644<<16
                z.writestr(info,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    else:
        expected=json.loads((D/'bundle-cold.json').read_bytes())['sha256']
        assert sha(file.read_bytes())==expected
    with zipfile.ZipFile(file) as archive,tempfile.TemporaryDirectory() as work:
        for name,b in data.items():assert archive.read(name)==b,name
        assert all(Path(name).name==name for name in archive.namelist()) and archive.testzip() is None
        if a.lean:
            lean=a.lean.resolve()
            version=subprocess.check_output([lean,'--version'],text=True).strip()
            assert 'version 4.19.0' in version and '6caaee842e94' in version
            archive.extractall(work)
            logs=run(lean,work,modules)
            res=dict(version=version,sha256=sha(file.read_bytes()),zip_bytes=file.stat().st_size,
                     cpu_s=round(sum(r['cpu_s'] for r in logs.values()),3),
                     wall_s=round(sum(r['wall_s'] for r in logs.values()),3),
                     peak_kib=max(r['peak_KiB'] for r in logs.values()),modules=logs)
            if a.receipt:a.receipt.write_text(json.dumps(res,indent=1)+'\n',encoding='utf-8')
            print(res['cpu_s'],res['peak_kib'],logs['Triple69']['output'])
        else:print('109 physical count rows, 32 charts of quotas, archive',sha(file.read_bytes()))
if __name__=='__main__':main()
