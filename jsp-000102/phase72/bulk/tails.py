"""CPU replay of all small-stream rows left open by either first packing."""
from compare import *
from retry import run
def main(o):
    assert __debug__
    start=cpu();tm=time.monotonic()
    src=D/'tails.json.gz'
    p=json.loads((D/'primary.json').read_bytes())['checked']['small']['exceptions']
    q=json.loads((D/'small.json').read_bytes())['checked']
    raw=gzip.decompress((D/'small.bin.gz').read_bytes())
    u={i:struct.unpack_from('<3I',raw,i*12)for i,c in p}
    d=difficult(raw);assert not (u.keys() & d.keys())
    idx=set(u)|set(d)
    if o.input:
        assert sha(o.input)==q['row_sha256']
        lines={i:s.strip()for i,s in enumerate(o.input.open())if i in idx}
    else:lines={int(i):v for i,v in json.load(gzip.open(src))['checked']['near'].items()}
    assert set(lines)==idx
    with tempfile.TemporaryDirectory()as tmp:
        f=pathlib.Path(tmp)/'bank'
        f.write_text(''.join(' '.join(map(str,x))+'\n'for x in bank()))
        trials=run({k:lines[k]for k in d},d,f)
        assert trials==q['retry']
        primary=run({k:lines[k]for k in u},u,f,initial=0)
        assert len(primary)==len(u) and all(j==0 for _,_,_,j in primary)
    checked=dict(near={str(i):v for i,v in lines.items()},primary=primary,alternative=trials)
    data=dict(checked=checked,cpu_s=round(cpu()-start,3),wall_s=round(time.monotonic()-tm,3))
    if o.record:
        assert o.input
        src.write_bytes(gzip.compress(json.dumps(data).encode(),mtime=0))
    assert checked==json.load(gzip.open(src))['checked']
    print(len(u),len(d),data['cpu_s'],data['wall_s'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--input',type=pathlib.Path);p.add_argument('--record',action='store_true')
    main(p.parse_args())
