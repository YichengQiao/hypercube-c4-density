from atlas import *
def main(w):
    t=cpu();exe=w/'bitboard'
    subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'bitboard.cpp','-o',exe],check=True)
    for k in [1,3]:
        c=json.loads((D/f'keep{k}.json').read_text())['checked']
        with (w/f'join{k}.txt').open('rb')as f:
            assert hashlib.file_digest(f,'sha256').hexdigest()==c['input']
            f.seek(0)
            a=subprocess.run([exe],stdin=f,capture_output=True,timeout=30,check=True)
        assert digest(a.stdout)==c['sha']
        assert list(map(int,a.stderr.split()))==c['counts'][1:]
        print(k,c['sha'],c['counts'])
    print('CPU',cpu()-t)
if __name__=='__main__':main(Path(sys.argv[1]))
