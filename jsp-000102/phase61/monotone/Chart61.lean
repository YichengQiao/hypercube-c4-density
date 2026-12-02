import Monotone61

namespace Chart61

abbrev Axis := Fin 8
abbrev Vertex := Axis → Bool

def swap (h i : Axis) : Axis := if i = h then 7 else if i = 7 then h else i

@[simp] theorem swap_twice (h i : Axis) : swap h (swap h i) = i := by
  decide +revert +kernel

@[simp] theorem swap_heavy (h : Axis) : swap h h = 7 := by simp [swap]
@[simp] theorem swap_last (h : Axis) : swap h 7 = h := by decide +revert +kernel

theorem swap_inj {h i j : Axis} : swap h i = swap h j ↔ i = j := by
  constructor
  · intro e; simpa only [swap_twice] using congrArg (swap h) e
  · rintro rfl; rfl

def put (x : Vertex) (i : Axis) (b : Bool) : Vertex :=
  fun j => if j = i then b else x j

def flip (x : Vertex) (i : Axis) : Vertex := put x i (!(x i))

def vertex (h : Axis) (s x : Vertex) : Vertex :=
  fun j => (x (swap h j)).xor (s j)

def invSign (h : Axis) (s : Vertex) : Vertex := fun j => s (swap h j)

@[simp] theorem vertex_inv (h : Axis) (s x : Vertex) :
    vertex h (invSign h s) (vertex h s x) = x := by
  funext j; simp [vertex,invSign]

@[simp] theorem vertex_right (h : Axis) (s x : Vertex) :
    vertex h s (vertex h (invSign h s) x) = x := by
  funext j; simp [vertex,invSign]

theorem vertex_flip (h : Axis) (s x : Vertex) (i : Axis) :
    vertex h s (flip x i) = flip (vertex h s x) (swap h i) := by
  funext j
  by_cases hj : j = swap h i
  · subst j
    simp [vertex,flip,put]
  · have hj' : swap h j ≠ i := fun e => hj (by simpa using congrArg (swap h) e)
    simp [vertex,flip,put,hj,hj']

structure Edge where
  dir : Axis
  lo : Vertex
  lower : lo dir = false

@[ext] theorem Edge.ext {e f : Edge} (hd : e.dir = f.dir) (hx : e.lo = f.lo) : e = f := by
  cases e; cases f; cases hd; cases hx; rfl

def edge (x : Vertex) (i : Axis) : Edge := ⟨i, put x i false, by simp [put]⟩

@[simp] theorem edge_self (e : Edge) : edge e.lo e.dir = e := by
  refine Edge.ext (e := edge e.lo e.dir) (f := e) rfl ?_
  funext j
  by_cases h : j=e.dir <;> simp [edge,put,h,e.lower]

def move (h : Axis) (s : Vertex) (e : Edge) : Edge := edge (vertex h s e.lo) (swap h e.dir)

@[simp] theorem move_edge (h : Axis) (s x : Vertex) (i : Axis) :
    move h s (edge x i) = edge (vertex h s x) (swap h i) := by
  refine Edge.ext (e := move h s (edge x i)) (f := edge (vertex h s x) (swap h i)) rfl ?_
  funext j
  by_cases hj : j = swap h i
  · simp [move,edge,put,hj]
  · have hj' : swap h j ≠ i := fun e => hj (by simpa using congrArg (swap h) e)
    simp [move,edge,put,vertex,hj,hj']

@[simp] theorem move_inv (h : Axis) (s : Vertex) (e : Edge) :
    move h (invSign h s) (move h s e) = e := by
  change move h (invSign h s) (edge (vertex h s e.lo) (swap h e.dir)) = e
  simp

@[simp] theorem move_right (h : Axis) (s : Vertex) (e : Edge) :
    move h s (move h (invSign h s) e) = e := by
  change move h s (edge (vertex h (invSign h s) e.lo) (swap h e.dir)) = e
  simp

def image (h : Axis) (s : Vertex) (g : List Edge) := g.map (move h s)

@[simp] theorem image_length (h : Axis) (s : Vertex) (g : List Edge) :
    (image h s g).length = g.length := by simp [image]

@[simp] theorem mem_image (h : Axis) (s : Vertex) (g : List Edge) (e : Edge) :
    move h s e ∈ image h s g ↔ e ∈ g := by
  simp only [image,List.mem_map]
  constructor
  · rintro ⟨f,hf,he⟩
    have hfe : f=e := by simpa only [move_inv] using congrArg (move h (invSign h s)) he
    simpa [hfe] using hf
  · intro he; exact ⟨e,he,rfl⟩

theorem edge_mem (h : Axis) (s x : Vertex) (i : Axis) (g : List Edge) :
    edge (vertex h s x) (swap h i) ∈ image h s g ↔ edge x i ∈ g := by
  rw [← move_edge,mem_image]

def full (g : List Edge) (x : Vertex) (i j : Axis) : Prop :=
   edge x i ∈ g ∧ edge (flip x j) i ∈ g ∧ edge x j ∈ g ∧ edge (flip x i) j ∈ g

theorem full_move (h : Axis) (s x : Vertex) (i j : Axis) (g : List Edge) :
    full (image h s g) (vertex h s x) (swap h i) (swap h j) ↔ full g x i j := by
  simp only [full,← vertex_flip,edge_mem]

def NoSquare (g : List Edge) := ∀ x i j, i≠j → ¬ full g x i j

theorem noSquare_iff (h : Axis) (s : Vertex) (g : List Edge) :
    NoSquare (image h s g) ↔ NoSquare g := by
  constructor
  · intro hg x i j hn hf
    exact hg _ _ _ (fun he => hn (swap_inj.mp he)) ((full_move h s x i j g).2 hf)
  · intro hg y a b hn hf
    have hy := full_move h s (vertex h (invSign h s) y) (swap h a) (swap h b) g
    simp only [vertex_right,swap_twice] at hy
    exact hg _ _ _ (fun he => hn (swap_inj.mp he)) (hy.1 hf)

abbrev Fixed := Axis × Bool

def fixCoord (h : Axis) (s : Vertex) (p : Fixed) : Fixed :=
  (swap h p.1, p.2.xor (s (swap h p.1)))

def liesIn (e : Edge) (p : Fixed) : Bool := decide (e.dir ≠ p.1) && (e.lo p.1 == p.2)

theorem liesIn_move (h : Axis) (s : Vertex) (e : Edge) (p : Fixed) :
    liesIn (move h s e) (fixCoord h s p) = liesIn e p := by
  by_cases hp : p.1 = e.dir
  · simp [liesIn,move,edge,fixCoord,hp]
  · have hj : swap h p.1 ≠ swap h e.dir := fun H => hp (swap_inj.mp H)
    have ih : e.dir ≠ p.1 := Ne.symm hp
    simp [liesIn,move,edge,fixCoord,put,vertex,ih,Ne.symm hj,hj]
    cases e.lo p.1 <;> cases p.2 <;> cases s (swap h p.1) <;> decide

def faceCount (g : List Edge) (pins : List Fixed) : Nat :=
  g.countP fun e => pins.all (liesIn e)

theorem faceCount_move (h : Axis) (s : Vertex) (g : List Edge) (pins : List Fixed) :
    faceCount (image h s g) (pins.map (fixCoord h s)) = faceCount g pins := by
  have point (e : Edge) : (pins.map (fixCoord h s)).all (liesIn (move h s e)) =
      pins.all (liesIn e) := by
    induction pins with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.all_cons,liesIn_move,ih]
  induction g with
  | nil => rfl
  | cons e gs ih =>
    simp only [faceCount,image,List.map_cons,List.countP_cons,point] at *
    omega

def dirCount (g : List Edge) (i : Axis) : Nat := g.countP fun e => e.dir == i

theorem dirCount_move (h : Axis) (s : Vertex) (g : List Edge) (i : Axis) :
    dirCount (image h s g) (swap h i) = dirCount g i := by
  induction g with
  | nil => rfl
  | cons e gs ih =>
    have eqb : ((move h s e).dir == swap h i) = (e.dir == i) := by
      change (swap h e.dir == swap h i) = (e.dir == i)
      by_cases he : e.dir = i
      · simp [he]
      · have hn : swap h e.dir ≠ swap h i := fun w => he (swap_inj.mp w)
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr he]
    simp only [dirCount,image,List.map_cons,List.countP_cons,eqb] at *
    omega

theorem image_nodup (h : Axis) (s : Vertex) (g : List Edge) (hg : g.Nodup) :
    (image h s g).Nodup := by
  apply List.pairwise_map.mpr
  exact hg.imp fun {e f} H hh => H (by simpa only [move_inv] using congrArg (move h (invSign h s)) hh)

def Proper (pins : List Fixed) : Prop := pins.Pairwise (fun a b => a.1 ≠ b.1)

theorem proper_image (h : Axis) (s : Vertex) (pins : List Fixed) (hp : Proper pins) :
    Proper (pins.map (fixCoord h s)) := by
  apply List.pairwise_map.mpr
  exact hp.imp (fun {_ _} ne eq => ne (swap_inj.mp eq))

@[simp] theorem fix_right (h : Axis) (s : Vertex) (p : Fixed) :
    fixCoord h s (fixCoord h (invSign h s) p) = p := by
  rcases p with ⟨j,b⟩
  simp [fixCoord,invSign]

def Upper (c B : Nat) (g : List Edge) : Prop :=
  ∀ pins : List Fixed, Proper pins → pins.length=c → faceCount g pins ≤ B

/-- Taking c=2 gives every Q6 bound, and c=3 gives every Q5 bound. -/
theorem upper_iff (h : Axis) (s : Vertex) (g : List Edge) (c B : Nat) :
    Upper c B (image h s g) ↔ Upper c B g := by
  constructor
  · intro hu pins hp hn
    have z := hu (pins.map (fixCoord h s)) (proper_image h s pins hp) (by simpa)
    rwa [faceCount_move] at z
  · intro hu pins hp hn
    let q := pins.map (fixCoord h (invSign h s))
    have hq : Proper q := proper_image h _ _ hp
    have hl : q.length=c := by simpa [q]
    have e : q.map (fixCoord h s) = pins := by
      induction pins with
      | nil => rfl
      | cons a l ih => simp [q, List.map_map,Function.comp_def]
    have k := faceCount_move h s g q
    rw [e] at k
    rw [k]
    exact hu q hq hl

/-- A source slot is ascending from its sign-selected lower endpoint.
The invariant only uses seven comparisons, along the axes distinct from h. -/
def SignedHolesDown (g : List Edge) (h : Axis) (orient : Vertex) : Prop :=
  ∀ x j, j≠h → x j = orient j → edge (flip x j) h ∉ g → edge x h ∉ g

def NormalHolesDown (g : List Edge) : Prop := SignedHolesDown g 7 (fun _=>false)

theorem normalize (h : Axis) (s : Vertex) (g : List Edge)
    (down : SignedHolesDown g h (invSign h s)) : NormalHolesDown (image h s g) := by
  intro y a ha hy hf hl
  let x := vertex h (invSign h s) y
  let j := swap h a
  have fx : vertex h s x = y := vertex_right h s y
  have jj : swap h j = a := swap_twice h a
  have jh : j ≠ h := by
    intro w
    apply ha
    simpa [j] using congrArg (swap h) w
  have hx : x j = invSign h s j := by
    simp [x,j,vertex,invSign,hy]
  apply down x j jh hx
  · intro e
    have he := (edge_mem h s (flip x j) h g).2 e
    rw [vertex_flip,fx,jj,swap_heavy] at he
    exact hf he
  · apply (edge_mem h s x h g).1
    simpa [fx] using hl

def lightSigns (t : Fin 7 → Bool) : Vertex :=
  fun j => if hj : j.val < 7 then t ⟨j.val,hj⟩ else false

@[simp] theorem lightSigns_last (t : Fin 7 → Bool) : lightSigns t 7 = false := by rfl

def decode (x : Fin 256) : Vertex := fun j => x.val.testBit j.val

private def pack : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n+1, f => 2*pack n (fun t => f t.succ)+(f 0).toNat

private theorem pack_lt (n : Nat) (f : Fin n → Bool) : pack n f < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun t => f t.succ)
    rw [pack,Nat.pow_succ]
    cases e : f 0 <;> simp [e,Bool.toNat] <;> omega

private theorem pack_bit (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    (pack n f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Fin.val_zero,pack,Nat.testBit_zero]
      cases h : f 0 <;> simp [h,Bool.toNat]
    · rw [pack,Fin.val_succ,Nat.testBit_succ]
      have z : (2*pack n (fun t=>f t.succ)+(f 0).toNat)/2=pack n (fun t=>f t.succ) := by
        cases hh : f 0 <;> simp [hh,Bool.toNat] <;> omega
      rw [z]; exact ih _ j

def encode (x : Vertex) : Fin 256 := ⟨pack 8 x,pack_lt 8 x⟩

@[simp] theorem decode_encode (x : Vertex) : decode (encode x) = x := by
  funext i; exact pack_bit _ _ _

@[simp] theorem encode_decode (x : Fin 256) : encode (decode x) = x := by
  have e : BitVec.ofFin (w:=8) (encode (decode x)) = BitVec.ofFin x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    exact congrFun (decode_encode (decode x)) ⟨i,hi⟩
  exact congrArg BitVec.toFin e

def code (e : Edge) := 8*(encode e.lo).val+e.dir.val
def readCode (n : Nat) := edge (fun j=>(n/8).testBit j.val) ⟨n%8,by omega⟩

private theorem lowCode (e : Edge) : code e/8 = (encode e.lo).val := by
  have z := e.dir.isLt; unfold code; omega
private theorem dirCode (e : Edge) : code e%8 = e.dir.val := by
  have z := e.dir.isLt; unfold code; omega

@[simp] theorem read_code (e : Edge) : readCode (code e)=e := by
  have hv : (fun j : Axis => (code e / 8).testBit j.val) = e.lo := by
    rw [lowCode]; exact decode_encode _
  have hd : (⟨code e%8, by omega⟩ : Axis) = e.dir := Fin.ext (dirCode _)
  simp only [readCode,hv,hd,edge_self]

theorem legal_code (e : Edge) : code e ∈ Dense59.edges := by
  have hv := (encode e.lo).isLt
  have hi := e.dir.isLt
  have hb : (encode e.lo).val.testBit e.dir.val = false := by
    change decode (encode e.lo) e.dir = false
    simp [e.lower]
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by unfold code; omega),by simp [lowCode,dirCode,hb]⟩

theorem code_read {n : Nat} (hn : n ∈ Dense59.edges) : code (readCode n) = n := by
  obtain ⟨hn,hb⟩ := List.mem_filter.mp hn
  have bound := List.mem_range.mp hn
  let x : Fin 256 := ⟨n/8,by omega⟩
  let i : Axis := ⟨n%8,by omega⟩
  have low : decode x i = false := by simpa [decode,x,i] using hb
  let e : Edge := ⟨i,decode x,low⟩
  have eq : readCode n = e := edge_self e
  rw [eq]
  change 8*(encode (decode x)).val+i.val=n
  rw [encode_decode]
  dsimp [x,i]; omega

def ofSparse (g : Capacity61.Graph) : List Edge := (Dense59.edges.filter g).map readCode

def graph (xs : List Edge) : Capacity61.Graph := fun n=>(xs.map code).contains n

@[simp] theorem graph_code (xs : List Edge) (e : Edge) : graph xs (code e) = true ↔ e∈xs := by
  simp only [graph,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨f,hf,he⟩
    have eq : f=e := by simpa only [read_code] using congrArg readCode he
    simpa [eq] using hf
  · intro he; exact ⟨e,he,rfl⟩

@[simp] theorem mem_ofSparse (g : Capacity61.Graph) (e : Edge) :
    e ∈ ofSparse g ↔ g (code e) = true := by
  simp only [ofSparse,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨n,⟨hn,hg⟩,rfl⟩; simpa [code_read hn] using hg
  · intro hg; exact ⟨code e,⟨legal_code e,hg⟩,read_code e⟩

private theorem count_filter (l : List Nat) (g : Nat → Bool) :
    Dense59.count l g = (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : g a <;> simp [Dense59.count,h,List.filter_cons, Dense59.count] at ih ⊢ <;> omega

theorem sparse_length (g : Capacity61.Graph) : (ofSparse g).length=Partition61.edges g := by
  rw [Partition61.canonicalEdges,count_filter]
  simp [ofSparse]

private theorem on_axis (l : List Nat) (g : Capacity61.Graph) (i : Axis) :
   dirCount ((l.filter g).map readCode) i = Dense59.count l (Dense59.axis g i.val) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have eqb : ((readCode c).dir == i) = decide (c%8=i.val) := by
      change (⟨c%8, by omega⟩ == i) = decide (c%8=i.val)
      by_cases x : c%8=i.val
      · have y : (⟨c%8,by omega⟩ : Axis)=i := Fin.ext x
        simp [x,y]
      · have y : (⟨c%8,by omega⟩ : Axis)≠i := fun z=>x (congrArg Fin.val z)
        rw [beq_eq_false_iff_ne.mpr y,decide_eq_false x]
    cases hg : g c <;> cases hi : decide (c%8=i.val) <;>
      simp [dirCount,List.filter_cons,hg,Dense59.count,Dense59.axis,hi,eqb,List.countP_cons] at ih ⊢ <;> omega

theorem sparse_dir (g : Capacity61.Graph) (i : Axis) :
    dirCount (ofSparse g) i = Partition61.dir g i.val := by
  rw [Partition61.canonicalDir]
  exact on_axis _ _ _

private theorem ndFilter {α : Type} (xs : List α) (p : α → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp h
    cases e : p a <;> simp only [List.filter_cons,e,Bool.false_eq_true,if_false,if_true]
    · exact ih hx
    · exact List.nodup_cons.mpr ⟨fun w=>hn (List.mem_filter.mp w).1,ih hx⟩

theorem ofSparse_nodup (g : Capacity61.Graph) : (ofSparse g).Nodup := by
  have hu : Dense59.edges.Nodup := ndFilter _ _ List.nodup_range
  have hg := ndFilter _ g hu
  have helper (l : List Nat) (nd : l.Nodup) (allLegal : ∀ n∈l,n∈Dense59.edges) :
      (l.map readCode).Nodup := by
    induction l with
    | nil => simp
    | cons v vs hv =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
      apply List.nodup_cons.mpr
      constructor
      · intro mem
        obtain ⟨w,hw,he⟩ := List.mem_map.mp mem
        have hc := congrArg code he
        rw [code_read (allLegal w (by simp [hw])),code_read (allLegal v (by simp))] at hc
        exact hn (hc ▸ hw)
      · exact hv ht (fun w hw=>allLegal w (by simp [hw]))
  exact helper _ hg (fun n hn=>(List.mem_filter.mp hn).1)

private theorem nd_count (a : Nat) (xs : List Nat) (hn : xs.Nodup) : xs.count a ≤ 1 := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    have hh := ih ht
    by_cases eq : b=a
    · subst b; have hz := List.count_eq_zero.mpr hb
      simp [List.count_cons,hz]
    · have hbe : (b==a)=false := beq_eq_false_iff_ne.mpr eq
      simp [List.count_cons,hbe,hh]

theorem graph_perm (xs : List Edge) (hn : xs.Nodup) :
    (ofSparse (graph xs)).Perm xs := by
  let u := Dense59.edges.filter (graph xs)
  let v := xs.map code
  have nu : u.Nodup := ndFilter _ _ (ndFilter _ _ List.nodup_range)
  have nv : v.Nodup := List.pairwise_map.mpr (hn.imp (fun {a b} hab h =>
      hab (by simpa only [read_code] using congrArg readCode h)))
  have equ (n : Nat) : n∈u ↔ n∈v := by
    constructor
    · intro H; exact List.contains_iff_mem.mp (List.mem_filter.mp H).2
    · intro H; obtain ⟨e,he,eq⟩ := List.mem_map.mp H
      subst n; exact List.mem_filter.mpr ⟨legal_code e,(graph_code _ _).2 he⟩
  have pu : u.Perm v := List.perm_iff_count.mpr (fun n=>by
    have hu := nd_count n u nu
    have hv := nd_count n v nv
    by_cases hit : n∈u
    · have a := List.count_pos_iff.mpr hit
      have b := List.count_pos_iff.mpr ((equ n).mp hit)
      omega
    · rw [List.count_eq_zero.mpr hit,List.count_eq_zero.mpr (fun hv=>hit ((equ n).mpr hv))])
  have key : v.map readCode = xs := by simp [v,List.map_map,Function.comp_def]
  have final := pu.map readCode
  rw [key] at final
  exact final

def rechart (h : Axis) (s : Vertex) (g : Capacity61.Graph) : Capacity61.Graph :=
  graph (image h s (ofSparse g))

theorem rechart_edges (h : Axis) (s : Vertex) (g : Capacity61.Graph) :
    Partition61.edges (rechart h s g)=Partition61.edges g := by
  rw [← sparse_length,← sparse_length g]
  exact (graph_perm _ (image_nodup _ _ _ (ofSparse_nodup g))).length_eq.trans (image_length _ _ _)

theorem rechart_dir (h : Axis) (s : Vertex) (g : Capacity61.Graph) (i : Axis) :
    Partition61.dir (rechart h s g) (swap h i).val=Partition61.dir g i.val := by
  rw [← sparse_dir,← sparse_dir g]
  exact (List.Perm.countP_eq _ (graph_perm _ (image_nodup _ _ _ (ofSparse_nodup g)))).trans
    (dirCount_move _ _ _ _)

theorem code_at (x : Vertex) (i : Axis) (lo : x i = false) :
    code (edge x i)=8*(encode x).val+i.val := by
  let e : Edge := ⟨i,x,lo⟩
  rw [show edge x i=e from edge_self e]; rfl

private theorem flip_inv (x : Vertex) (i : Axis) : flip (flip x i) i=x := by
  funext j; by_cases h : j=i <;> simp [flip,put,h]

private theorem flip_comm (x : Vertex) (i j : Axis) (hn : i≠j) :
    flip (flip x i) j = flip (flip x j) i := by
  funext a; by_cases ha : a=i <;> by_cases hb : a=j <;> simp_all [flip,put]

private theorem edge_flip (x : Vertex) (i : Axis) : edge (flip x i) i = edge x i := by
  refine Edge.ext (e:=edge (flip x i) i) (f:=edge x i) rfl ?_
  funext a; by_cases h : a=i <;> simp [edge,flip,put,h]

private theorem base_i (g : List Edge) (x : Vertex) (i j : Axis) (hn : i≠j) :
    full g (flip x i) i j ↔ full g x i j := by
  simp only [full,flip_comm x i j hn,edge_flip,flip_inv]
  exact and_congr_right (fun _=>and_congr_right (fun _=>and_comm))

private theorem base_j (g : List Edge) (x : Vertex) (i j : Axis) (hn : i≠j) :
    full g (flip x j) i j ↔ full g x i j := by
  simp only [full,flip_comm x j i (Ne.symm hn),edge_flip,flip_inv]
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨b,a,c,d⟩

private theorem up_label_table (x : Fin 256) (i : Axis) (h : decode x i=false) :
    (encode (flip (decode x) i)).val=x.val+2^i.val := by
  revert h; decide +revert +kernel

private theorem up_label (x : Vertex) (i : Axis) (h : x i=false) :
    (encode (flip x i)).val=(encode x).val+2^i.val := by
  have hh := up_label_table (encode x) i (by simpa only [decode_encode])
  simpa only [decode_encode] using hh

def squareWord (g : Capacity61.Graph) (v : Nat) (i j : Axis) : Bool :=
    g (8*v+i.val) && g (8*(v+2^j.val)+i.val) &&
    g (8*v+j.val) && g (8*(v+2^i.val)+j.val)

private theorem ascending (g : Capacity61.Graph) (x : Vertex) (i j : Axis)
    (hn : i ≠ j) (hi : x i=false) (hj : x j=false) :
    full (ofSparse g) x i j ↔ squareWord g (encode x).val i j=true := by
  have e1 : flip x j i=false := by simp [flip,put,hn,hi]
  have e2 : flip x i j=false := by simp [flip,put,Ne.symm hn,hj]
  simp only [full,mem_ofSparse,code_at x i hi,code_at x j hj,code_at _ i e1,code_at _ j e2,
    up_label x i hi,up_label x j hj,squareWord,Bool.and_eq_true]
  simp only [and_assoc]

theorem sparse_square (g : Capacity61.Graph) :
    NoSquare (ofSparse g) ↔ Capacity61.NoQ8Square g := by
  constructor
  · intro hg n hn i j hd hi hj
    let v : Fin 256 := ⟨n,hn⟩
    have h := ascending g (decode v) i j hd hi hj
    rw [encode_decode] at h
    have nc := hg (decode v) i j hd
    change squareWord g n i j=false
    cases he : squareWord g n i j with
    | false => rfl
    | true => exact False.elim (nc (h.mpr he))
  · intro h x i j hn hf
    let y := if x i then flip x i else x
    let z := if y j then flip y j else y
    have yf : full (ofSparse g) y i j := by
      cases w : x i <;> simp [y,w,base_i _ _ _ _ hn,hf]
    have yi : y i=false := by cases w : x i <;> simp [y,w,flip,put]
    have zf : full (ofSparse g) z i j := by
      cases w : y j <;> simp [z,w,base_j _ _ _ _ hn,yf]
    have zi : z i=false := by cases w : y j <;> simp [z,w,flip,put,hn,yi]
    have zj : z j=false := by cases w : y j <;> simp [z,w,flip,put]
    have non : squareWord g (encode z).val i j = false := h _ (encode z).isLt i j hn
      (by change decode (encode z) i=false;simpa) (by change decode (encode z) j=false;simpa)
    rw [(ascending g z i j hn zi zj).mp zf] at non
    contradiction

private theorem sq_perm (l r : List Edge) (perm : l.Perm r) : NoSquare l ↔ NoSquare r := by
  simp only [NoSquare,full,perm.mem_iff]

theorem rechart_square (h : Axis) (s : Vertex) (g : Capacity61.Graph) :
    Capacity61.NoQ8Square (rechart h s g) ↔ Capacity61.NoQ8Square g := by
  rw [← sparse_square,← sparse_square g]
  exact (sq_perm _ _ (graph_perm _ (image_nodup _ _ _ (ofSparse_nodup g)))).trans (noSquare_iff _ _ _)

/-- Oriented product order on the addresses of actual h-edges. The bit at h is immaterial. -/
def SignedLE (h : Axis) (b x y : Vertex) : Prop :=
  ∀ i, i ≠ h → (x i).xor (b i) = true → (y i).xor (b i) = true

def SignedIdeal (g : Capacity61.Graph) (h : Axis) (b : Vertex) : Prop :=
  ∀ x y, SignedLE h b x y → g (code (edge y h)) = false → g (code (edge x h)) = false

def base7 (v : Fin 128) : Vertex := decode ⟨v.val,by omega⟩

private theorem seventh (v : Fin 128) : base7 v 7=false :=
  Nat.testBit_lt_two_pow (by change v.val < 128; exact v.isLt)

private theorem code7 (v : Fin 128) : code (edge (base7 v) 7)=8*v.val+7 := by
  rw [code_at _ _ (seventh v)]; simp [base7]; rfl

private theorem normal_vertical (h : Axis) (s : Vertex) (g : Capacity61.Graph) (v : Fin 128) :
    Capacity61.vertical (rechart h s g) v.val =
      g (code (edge (vertex h (invSign h s) (base7 v)) h)) := by
  have hh := edge_mem h s (vertex h (invSign h s) (base7 v)) h (ofSparse g)
  simp only [vertex_right,swap_heavy,mem_ofSparse] at hh
  have eq := (graph_code (image h s (ofSparse g)) (edge (base7 v) 7)).trans hh
  rw [code7] at eq
  exact Bool.eq_iff_iff.mpr eq

private theorem sub_bit {v w : Fin 128} (hv : MonoRank61.sub v w) (j : Axis) :
    base7 v j = true → base7 w j = true := by
  intro e
  have h := congrArg (fun n : Nat => n.testBit j.val) hv
  change (v.val &&& w.val).testBit j.val = v.val.testBit j.val at h
  rw [Nat.testBit_and] at h
  change v.val.testBit j.val=true at e
  simpa [base7,decode,e] using h

theorem normalize_ideal (h : Axis) (s : Vertex) (g : Capacity61.Graph)
    (hi : SignedIdeal g h (invSign h s)) :
    MonoRank61.Downset (PhysicalPrice61.missing (rechart h s g)) := by
  intro x y my xy
  have le : SignedLE h (invSign h s)
      (vertex h (invSign h s) (base7 x)) (vertex h (invSign h s) (base7 y)) := by
    intro j _ ex
    simpa [vertex] using sub_bit xy (swap h j) (by simpa [vertex] using ex)
  simp only [PhysicalPrice61.missing,normal_vertical,Bool.not_eq_true'] at my ⊢
  exact hi _ _ le my

theorem rechart_upper (h : Axis) (s : Vertex) (g : Capacity61.Graph) (c B : Nat) :
    Upper c B (ofSparse (rechart h s g)) ↔ Upper c B (ofSparse g) := by
  have pm := graph_perm _ (image_nodup h s _ (ofSparse_nodup g))
  have eq (ps : List Fixed) : faceCount (ofSparse (rechart h s g)) ps =
      faceCount (image h s (ofSparse g)) ps := pm.countP_eq _
  simpa only [Upper,eq] using (upper_iff h s (ofSparse g) c B)

/-- The only external extremal information is requested for actual square-free graphs.
A separate length-7 tuple describes the source signs in normalized axis order. -/
theorem no_signed_ideal (h : Axis) (s : Vertex) (g : Capacity61.Graph)
    (he : Partition61.edges g=683) (rich : Monotone61.Rich g) (sq : Capacity61.NoQ8Square g)
    (caps : ∀ f : Capacity61.Graph, Capacity61.NoQ8Square f →
      Monotone61.Caps6 f ∧ Monotone61.Caps5 f) : ¬SignedIdeal g h (invSign h s) := by
  intro down
  have ok := (rechart_square h s g).2 sq
  have limits := caps _ ok
  apply Monotone61.no_downset (rechart h s g) ((rechart_edges _ _ _).trans he) _ ok limits.1 limits.2
    (normalize_ideal _ _ _ down)
  intro k
  have eq := rechart_dir h s g (swap h k)
  rw [swap_twice] at eq
  rw [eq]; apply rich

/-- Source orientation is given in the original physical coordinates.
Its bit at h has no effect; the other seven bits are all independent. -/
theorem no_unate_holes (h : Axis) (orig : Vertex) (g : Capacity61.Graph)
    (he : Partition61.edges g=683) (rich : Monotone61.Rich g) (sq : Capacity61.NoQ8Square g)
    (caps : ∀ f : Capacity61.Graph, Capacity61.NoQ8Square f →
      Monotone61.Caps6 f ∧ Monotone61.Caps5 f) : ¬SignedIdeal g h orig := by
  have z := no_signed_ideal h (invSign h orig) g he rich sq caps
  have hh : invSign h (invSign h orig)=orig := by funext i; simp [invSign]
  simpa only [hh] using z

#print axioms no_unate_holes
#print axioms normalize_ideal
#print axioms rechart_upper
#print axioms no_signed_ideal

#print axioms rechart_square

#print axioms rechart_edges
#print axioms rechart_dir

#print axioms sparse_length
#print axioms sparse_dir

#print axioms normalize
#print axioms upper_iff

#print axioms noSquare_iff
#print axioms faceCount_move
#print axioms dirCount_move
end Chart61
