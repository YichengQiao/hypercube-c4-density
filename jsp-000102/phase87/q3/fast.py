from groups import *
def source():
 s=focus.source().decode()
 a=s.index('  for(auto N:small)')
 b=s.index('             short score=',a)
 code=(HERE/'fast.inc').read_text()
 return ('#include <immintrin.h>\n'+s[:a]+code+'\n'+s[b:]).encode()
