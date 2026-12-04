from pairrare import *
def engine():
 s=codes().decode()
 s=s.replace(' bool search(int d,int mask,',(HERE/'core.inc').read_text()+'\n bool search(int d,int mask,')
 s=s.replace('if(d>=2){','''if(d>=2){
       int fee=surcharge(a,e,d);if(fee>hi||fails(a,farWords,hi-fee))return true;''')
 return s.encode()
if __name__=='__main__':
 keys=list(map(int,sys.argv[1]))
 with tempfile.TemporaryDirectory()as d:go(Path(d),engine(),keys,'rare-core'+sys.argv[1]+'.json')
