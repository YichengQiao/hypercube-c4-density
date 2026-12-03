import Tables70
namespace Sharp70
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

/-- Incident-vertex words of phase69/matching/near298.edges. -/
def g := #[0x33ccf0cffffcfcc30fffccf3003f3f3c,0xffffa5faa55faf0f5aa5ff5f5afaf5f0,
           0x6699ff77aabb77ffffaa99ee55ddee00,0xcccc8f8f5b5bbcbcf5f5b3b3bcbc6767,
           0xdb67db67647c647ce75ee75ebf9bbf9b,0xdeb69e52deb69e5263d5c4ef63d5c4ef,
           0xbd7b7ebdffe7dbffbd7b7ebdffe7dbff]
def counts := [40,44,42,40,42,38,52]
def split (i : Nat) :=
  min (Balance69.half (Balance69.holes g) i false) (Balance69.half (Balance69.holes g) i true)

theorem unbalanced246 :
    g.size = 7 ∧ counts.sum = 298 ∧ counts[6]! = 52 ∧
    ((List.range 7).all fun i => g[i]! < 2^128 && Atlas69.swap g[i]! i == g[i]! &&
      Atlas69.pop g[i]! == 2*counts[i]!) = true ∧
    Tables70.squares g = true ∧ split 1 = 5 ∧ split 5 = 4 := by decide

#print axioms unbalanced246
end Sharp70
