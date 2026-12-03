from low import *
def main():
    t=cpu()
    src=Path(sys.argv[1]);key=read(D/'export.json.gz')['checked']['sha256']
    assert hashlib.sha256(src.read_bytes()).hexdigest()==key
    with tempfile.TemporaryDirectory()as td:
        d=Path(td)
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'index.cpp','-o',d/'run'],check=True)
        with src.open('rb') as f:
            out=subprocess.run([d/'run'],stdin=f,capture_output=True,text=True,check=True)
    checked=dict(cover=key,counts=list(map(int,out.stderr.split())),rows=out.stdout.splitlines())
    file=D/'index.json.gz'
    if '--record'in sys.argv:file.write_bytes(gzip.compress(json.dumps(dict(checked=checked,cpu_s=cpu()-t),separators=(',',':')).encode(),compresslevel=4,mtime=0))
    else:assert read(file)['checked']==checked
    print(checked['counts'],cpu()-t)
if __name__=='__main__':main()
