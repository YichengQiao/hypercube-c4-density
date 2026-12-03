"""Transcribe the actual catalogue as seven 128-vertex incidence bitmaps per graph."""
import argparse,gzip,json
from pathlib import Path
from physical import P,graph
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');args=ap.parse_args()
    charts=json.loads(gzip.decompress((P/'classes.json.gz').read_bytes()))
    cat=json.loads(gzip.decompress((P/'catalogue.json.gz').read_bytes()))['checked']
    out=['import Std','namespace Atlas69','set_option maxRecDepth 12000','set_option maxHeartbeats 3000000','-- Each mask marks both endpoints incident with the corresponding selected edge.']
    mask=lambda i:sum(1<<x for x in range(128) if not x>>i&1)
    out+=['def lo : Array Nat := #['+', '.join(hex(mask(i)) for i in range(7))+']',
          'def swap (w i : Nat) : Nat :=','  let s := 2^i','  ((w &&& lo[i]!) <<< s) ||| ((w >>> s) &&& lo[i]!)',
          'def pop (w : Nat) : Nat :=','  (List.range 7).foldl (fun v i => (v &&& lo[i]!) + ((v >>> (2^i)) &&& lo[i]!)) w',
          'def oddFaces (words : Array Nat) : Bool :=','  (List.range 7).all fun i => (List.range i).all fun j =>',
          '    (words[i]! ^^^ swap words[i]! j ^^^ words[j]! ^^^ swap words[j]! i) == 2^128-1',
          'def test (G : Array Nat) (counts : Array Nat) : Bool :=',
          '  G.size == 7 && counts.size == 7 && counts[6]! == 52 && counts.toList.sum == 300 &&',
          '  ((List.range 7).all fun i => G[i]! < 2^128 && swap G[i]! i == G[i]! && pop G[i]! == 2*counts[i]!) && oddFaces G']
    names=[]
    for n,(i,w,_) in enumerate(cat['representatives']):
        h,ds,_=charts[i];es=graph(int(h,16),int(w,16))
        cols=[sum((1<<x)+(1<<y) for x,y in es if y-x==1<<j) for j in range(7)]
        out+=['def g%d : Array Nat := #['%n+', '.join(map(hex,cols))+']',
              'def q%d : Array Nat := #['%n+', '.join(map(str,ds+[52]))+']',
              f'theorem e{n} : test g{n} q{n} = true := by decide']
        names.append(f'(g{n}, q{n})')
    out+=['def catalogue : List (Array Nat × Array Nat) := ['+', '.join(names)+']','theorem physical : catalogue.length = 74 ∧ (catalogue.all fun z => test z.1 z.2) = true := by',
          '  constructor','  · decide','  · simp only [catalogue, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, '+', '.join(f'e{i}' for i in range(len(names)))+']','#print axioms physical','end Atlas69']
    text='\n'.join(out)+'\n';f=P/'Atlas69.lean'
    if args.record:f.write_text(text,encoding='utf-8')
    else:assert text==f.read_text(encoding='utf-8')
if __name__=='__main__':main()

