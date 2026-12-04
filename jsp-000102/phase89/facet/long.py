from core import *
if __name__=='__main__':
 keys=list(map(int,sys.argv[1]))
 s=engine().replace(b'460000000',b'1750000000')
 with tempfile.TemporaryDirectory()as d:go(Path(d),s,keys,'rare-long'+sys.argv[1]+'.json')
