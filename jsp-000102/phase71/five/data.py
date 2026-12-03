from pathlib import Path
import gzip,json,sys
D=Path(__file__).resolve().parent
J=D.parents[1]
def far():return json.loads(gzip.decompress((J/'phase70/adj/far5.json.gz').read_bytes()))['checked']['rows']
def inputs():
    sys.path.insert(0,str(J/'phase70/deg'))
    from make import data
    return ''.join(' '.join(map(str,r))+'\n'for r in far())+data()
if __name__=='__main__':print(inputs())
