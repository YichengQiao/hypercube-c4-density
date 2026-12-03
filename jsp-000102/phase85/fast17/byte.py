from fast import *
def build_byte(t):
    s=(t/'opt.cpp').read_text()
    s=edit(s,'Short=vector<short>', 'Short=vector<signed char>')
    s=edit(s,(D.parent/'high17/packed.inc').read_text().strip(),(D/'byte.inc').read_text().strip())
    for z in ['result.val[i]-accum[i]','v-accum[i+z]','v-accum[i+z+delta]']:
        s=edit(s,z,'min(127,'+z+')')
    geo.cc(t,'byte',s)
if __name__=='__main__':build_byte(Path(sys.argv[1]).resolve())
