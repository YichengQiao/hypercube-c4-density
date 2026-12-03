from words import *
def source():
    text=(J/'phase72/colors/count.cpp').read_text()
    return text.replace('x<64','x<32').replace('i<6','i<5').replace('192','80')
def dataset():
    bank=json.loads(gzip.decompress((D/'words.json.gz').read_bytes()))['checked']
    return [(q['id'],int(w,16))for q in bank for w in q['parents']]
def data(include=False):
    return ''.join(str(i)+' '+(str(h)+' ' if include else '')+''.join(str((x>>k&1)+2*(x>>(k+80)&1))for k in range(80))+'\n'for i,(h,x)in enumerate(dataset())).encode()
def run():
    t=cpu()
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'color'
        subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',exe],input=source().encode(),check=True)
        out=subprocess.check_output([exe],input=data(),timeout=20)
    rows=[list(map(int,row.split()))for row in out.splitlines()]
    assert [v[0]for v in rows]==list(range(len(dataset())))
    print(len(rows),sum(t[3]for t in rows),max(t[3]for t in rows),cpu()-t)
    f=D/'counts.json.gz'
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=rows,cpu_s=cpu()-t)).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(f.read_bytes()))['checked']==rows
if __name__=='__main__':run()
