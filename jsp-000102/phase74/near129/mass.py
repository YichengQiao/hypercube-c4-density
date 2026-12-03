from atlas import *
if __name__=='__main__':
    t=cpu()
    a=gzip.decompress((D/'atlas.gz').read_bytes())
    assert digest(a)==json.loads((D/'atlas.json').read_text())['checked']['packed_sha']
    s=(J/'phase72/min21/mass.cpp').read_text().split('int main(){')[0].replace('>53-lo','>size<5>(g)-lo')+(D/'mass.h').read_text()
    with tempfile.TemporaryDirectory()as d:
        exe=Path(d)/'audit'
        subprocess.run(['g++','-march=native','-std=c++20','-O3','-x','c++','-','-o',exe],input=s.encode(),check=True)
        stream=''.join(' '.join(map(str,q))+'\n'for q in struct.iter_unpack('<8I',a))
        counts=list(map(int,subprocess.check_output([exe],input=stream.encode(),timeout=15).split()))
    hist=[int(s[-1])for k in [53,54]for s in json.loads((D/f'{k}.json').read_text())['checked']['stats'][1:]if int(s[-1])]
    assert hist==counts
    print(counts,cpu()-t)
