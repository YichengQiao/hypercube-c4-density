from heavy import *
if __name__=='__main__':
 keys=[4]
 s=hard().replace(b'1300000000',b'4800000000L').replace(b'attempts>10000000',b'attempts>100000000')
 with tempfile.TemporaryDirectory()as d:go(Path(d),s,keys,'rare-last4.json',310)
