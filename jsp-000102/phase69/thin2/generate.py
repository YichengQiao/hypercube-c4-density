"""Translate the uncompressed matching certificates to physical Q5 slot IDs."""
import gzip,hashlib,json,sys
from pathlib import Path
D=Path(__file__).resolve().parent
p=D/'ThinData69.lean'
def table(rows):
    pieces=[]
    for a,b,holes,pairs in rows:
        slots=[]; vertices=[]
        for x,y in pairs:
            bit=y-x;assert 0<=x<y<32 and bit==x^y and bit.bit_count()==1
            d=bit.bit_length()-1;slot=d*16+x%bit+bit*(x//(2*bit))
            slots.append(slot);vertices.extend((x,y))
        rest=sorted(set(range(32))-set(vertices))
        assert len(rest)==6 and int(a).bit_count()==55 and int(b).bit_count()==56
        pieces.append('  ⟨'+a+', '+b+', '+str(slots)+', '+str(rest)+'⟩')
    return 'def entries : List Entry := [\n'+',\n'.join(pieces)+'\n]\n'+f"""
theorem entry_count : entries.length = {len(rows)} := by rfl
theorem all_ready : entries.all ready = true := by rfl

theorem all_terminals (e : Entry) (s : Nat → Bool)
    (row : e ∈ entries) (hi : Independent e s) :
    Thin69.count s (List.range 32) ≤ 19 :=
  bound_of_ready e s (List.all_eq_true.mp all_ready e row) hi

#print axioms all_ready
#print axioms all_terminals
end ThinData69
"""
def main():
    source=p.read_text(encoding='utf-8')
    cert=gzip.decompress((D/'certificates.json.gz').read_bytes())
    assert hashlib.sha256(cert).hexdigest()=='ade08ded537f0651ac9ed14db7044922a7fbf096a51a6b41ea02f66e0c85a3ba'
    rows=json.loads(cert);assert len(rows)==196
    prefix=source.split('-- BEGIN GENERATED RECORDS')[0]+'-- BEGIN GENERATED RECORDS\n'
    if '--pilot' in sys.argv:rows=rows[:14]
    out=prefix+table(rows)
    if '--record' in sys.argv:p.write_bytes(out.encode())
    else:assert out==source
    print(len(rows),'matching certificates')
if __name__=='__main__': main()
