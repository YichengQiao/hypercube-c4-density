from color import *
def main():
    s=cpu();rows=dataset();dom=set(h for h,_ in rows)
    vals=sorted((h,''.join(str((w>>k&1)+(w>>(80+k)&1))for k in range(80)))for h,w in rows)
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'oracle'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'blind.cpp','-o',exe],check=True)
        r=subprocess.run([exe],input=' '.join(map(str,sorted(dom))),capture_output=True,text=True,check=True,timeout=25)
    other=sorted((int(h),w)for h,w in map(str.split,r.stdout.splitlines()))
    assert vals==other
    checked=dict(total=len(other),hash=digest(r.stdout.encode()),count=list(map(int,r.stderr.split())))
    print(checked,cpu()-s)
    if '--record'in sys.argv:(D/'blind.json').write_text(json.dumps(dict(checked=checked,cpu_s=cpu()-s),indent=2)+'\n')
    else:assert json.loads((D/'blind.json').read_text())['checked']==checked
if __name__=='__main__':main()
