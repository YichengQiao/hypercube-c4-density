"""Compare accelerated capacity and rectangle code against brute force."""
from run import *
def main(d):
 t=old.cpu()
 if '--focus'in sys.argv:
    import focus
    cached.st=focus.source
 s=cached.st().decode(); s=s[s.index('auto complete='):s.index('// cp[i]')]
 s=s.replace('{-85,-38,-40}','{-a,-b0,-b1}').replace(
    'return check(check,{},{},-1);','array<U,8> init;init.fill(~65537u);return check(check,init,{},-1);')
 src=(old.D/'control.cpp').read_text().replace('bool ans=complete();','bool ans=complete(far,link);')
 src=src.replace('passed++;','''passed++;
          U ban=~mask(t);Graph g=a;
          for(int b=0;b<16;b++)g[b]&=(ban>>b&1)?0:~(ban>>16);
          assert(bound(g,a)-popcount(ban)==n);''')
 src='#define main oldmain\n#include "rectangle.cpp"\n#undef main\n'+src.replace('#include "ctrl.inc"',s)
 old.compile(d,src.encode())
 answer=old.sp.check_output([d/'scan']).decode().strip()
 assert answer=='32768 18097 10703'
 out=dict(answer=answer,sha256=digest(src.encode()),cpu=old.cpu()-t)
 path=HERE/('focus-control.json' if '--focus'in sys.argv else 'control.json')
 if '--record'in sys.argv:path.write_text(json.dumps(out)+'\n')
 else:
    ref=json.loads(path.read_text());assert out['sha256']==ref['sha256'] and answer==ref['answer']
 print(out)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
