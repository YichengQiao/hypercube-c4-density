from pathlib import Path
import gzip,json,sys
D=Path(__file__).resolve().parent
def words(n):
    return json.loads(gzip.decompress((D.parents[1]/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
def data():
    return ''.join(f'{n} {i} '+' '.join(map(str,g[:6]))+'\n'for n in (131,132) for i,g in enumerate(words(n)))
if __name__=='__main__':sys.stdout.write(data())
