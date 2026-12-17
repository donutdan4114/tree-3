import StandardMaximum
import NativeAddresses

/-! Two primary definitions are used: Friedman's finite partially ordered tree
and its one-to-one infimum embedding (What You Cannot Prove 1, p. 15),
and his March 28, 2006 FOM definition of TREE[k] as the longest bad history,
with the i-th tree at most i vertices and colours preserved exactly.
https://u.osu.edu/friedman.8/files/2014/01/CCRTalk1.121905-xkz4qf.pdf#page=15
https://fomarchive.ugent.be/2006-March/010279.html

The finite carrier is enumerated by Fin n. Only its separately supplied
ancestry relation occurs in mathematical comparisons. -/
namespace FriedmanOrderBridge

structure Rooted (q : Nat) where
  n : Nat
  colour : Fin n → Fin q
  anc : Fin n → Fin n → Prop
  refl : ∀x, anc x x
  trans : ∀{x y z}, anc x y → anc y z → anc x z
  anti : ∀{x y}, anc x y → anc y x → x=y
  root : Fin n
  least : ∀x, anc root x
  linear : ∀ {x y z}, anc x z → anc y z → anc x y ∨ anc y x

def IsInf (T : Rooted q) (x y z : Fin T.n) :=
  T.anc z x ∧ T.anc z y ∧ ∀a, T.anc a x → T.anc a y → T.anc a z

theorem uniqueInf {T : Rooted q} {x y u v : Fin T.n} (hu : IsInf T x y u) (hv : IsInf T x y v) : u=v :=
  T.anti (hv.2.2 _ hu.1 hu.2.1) (hu.2.2 _ hv.1 hv.2.1)

/-- A finite chain of common predecessors has a greatest element, starting from the least vertex. -/
theorem hasInf (T : Rooted q) (x y : Fin T.n) : ∃z, IsInf T x y z := by
  have scan (vs : List (Fin T.n)) : ∃z, T.anc z x ∧ T.anc z y ∧
      ∀a∈vs, T.anc a x → T.anc a y → T.anc a z := by
    induction vs with
    | nil => exact ⟨T.root,T.least _,T.least _,fun _ h => (List.not_mem_nil h).elim⟩
    | cons v vs ih =>
      obtain ⟨z,zx,zy,best⟩ := ih
      by_cases add : T.anc v x ∧ T.anc v y
      · rcases T.linear add.1 zx with vz|zv
        · exact ⟨z,zx,zy,fun a ha ax ay => by
            rcases List.mem_cons.mp ha with rfl|tail
            · exact vz
            · exact best _ tail ax ay⟩
        · exact ⟨v,add.1,add.2,fun a ha ax ay => by
            rcases List.mem_cons.mp ha with rfl|tail
            · exact T.refl _
            · exact T.trans (best _ tail ax ay) zv⟩
      · exact ⟨z,zx,zy,fun a ha ax ay => by
          rcases List.mem_cons.mp ha with rfl|tail
          · exact (add ⟨ax,ay⟩).elim
          · exact best _ tail ax ay⟩
  obtain ⟨z,zx,zy,all⟩ := scan (List.finRange T.n)
  exact ⟨z,zx,zy,fun a => all a (StandardTree.memAll _)⟩

noncomputable def inf (T : Rooted q) (x y : Fin T.n) := (hasInf T x y).choose
theorem infSpec (T : Rooted q) (x y : Fin T.n) : IsInf T x y (inf T x y) := (hasInf T x y).choose_spec

theorem ancIff (T : Rooted q) (x y : Fin T.n) : T.anc x y ↔ inf T x y=x := by
  constructor
  · intro xy; exact uniqueInf (infSpec ..) ⟨T.refl _,xy,fun _ ax _ => ax⟩
  · intro eq; rw [←eq] at *; exact (infSpec T _ _).2.1

theorem assoc (T : Rooted q) (x y z : Fin T.n) : inf T (inf T x y) z=inf T x (inf T y z) := by
  let a := inf T x y; let b := inf T y z
  have A := infSpec T x y; have B := infSpec T y z
  have left := infSpec T a z; have right := infSpec T x b
  exact T.anti
    (right.2.2 _ (T.trans left.1 A.1) (B.2.2 _ (T.trans left.1 A.2.1) left.2.1))
    (left.2.2 _ (A.2.2 _ right.1 (T.trans right.2.1 B.1)) (T.trans right.2.1 B.2.1))

noncomputable def table (T : Rooted q) : TreeResearch.Tree q where
  n := T.n
  nonempty := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.isLt
  colour := T.colour
  meet := inf T
  idem x := (ancIff ..).mp (T.refl x)
  comm x y := uniqueInf (infSpec ..) ⟨(infSpec T y x).2.1,(infSpec T y x).1,fun _ ax ay => (infSpec T y x).2.2 _ ay ax⟩
  assoc := assoc T
  ancestorsLinear x y z xz yz := (T.linear ((ancIff T x z).mpr xz) ((ancIff T y z).mpr yz)).imp
    (ancIff T x y).mp (ancIff T y x).mp

noncomputable def order (T : TreeResearch.Tree q) : Rooted q where
  n := T.n
  colour := T.colour
  anc := StandardTree.Anc T
  refl := StandardTree.refl
  trans := StandardTree.trans
  anti := StandardTree.anti
  root := NativeAddresses.root T
  least := NativeAddresses.above T
  linear := StandardTree.along

theorem givenInf (T : TreeResearch.Tree q) (x y : Fin T.n) : IsInf (order T) x y (T.meet x y) :=
  ⟨StandardTree.left ..,StandardTree.right ..,fun _ => StandardTree.glb⟩

structure Emb {q : Nat} (S T : Rooted q) where
  map : Fin S.n → Fin T.n
  one : ∀{x y}, map x=map y → x=y
  colour : ∀x, T.colour (map x)=S.colour x
  preserves : ∀{x y z}, IsInf S x y z → IsInf T (map x) (map y) (map z)

theorem tableEmbedding (S T : Rooted q) : Nonempty (Emb S T) ↔ Nonempty (TreeResearch.Embedding (table S) (table T)) := by
  constructor
  · rintro ⟨m⟩; exact ⟨⟨m.map,m.one,m.colour,fun x y => uniqueInf (m.preserves (infSpec S x y)) (infSpec T _ _)⟩⟩
  · rintro ⟨m⟩; refine ⟨⟨m.f,m.inj,m.label,?_⟩⟩
    intro x y z hz
    have eq := uniqueInf hz (infSpec ..)
    have im : m.f (inf S x y)=inf T (m.f x) (m.f y) := m.infimum x y
    rw [eq,im]; exact infSpec ..

theorem orderEmbedding (S T : TreeResearch.Tree q) :
    Nonempty (Emb (order S) (order T)) ↔ Nonempty (TreeResearch.Embedding S T) := by
  constructor
  · rintro ⟨m⟩; exact ⟨⟨m.map,m.one,m.colour,fun x y => uniqueInf (m.preserves (givenInf S x y)) (givenInf T _ _)⟩⟩
  · rintro ⟨m⟩; refine ⟨⟨m.f,m.inj,m.label,?_⟩⟩
    intro x y z hz
    have eq := uniqueInf hz (givenInf S x y)
    rw [eq,m.infimum]; exact givenInf ..

/-- Directly indexed, one-based budget and pairwise prohibition. -/
def Indexed {α : Type} (w : α→Nat) (R : α→α→Prop) {n : Nat} (t : Nat) (trees : Fin n→α) :=
  (∀i, w (trees i)≤t+i.val) ∧ ∀i j, i.val<j.val → ¬R (trees i) (trees j)

theorem indexedIff {α : Type} (w : α→Nat) (R : α→α→Prop) {n : Nat} (t : Nat) (f : Fin n→α) :
    Indexed w R t f ↔ TreeResearch.Legal R w t (List.ofFn f) := by
  induction n generalizing t with
  | zero => exact ⟨fun _ => trivial,fun _ => ⟨fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · rintro ⟨cost,bad⟩
      refine ⟨by simpa using cost 0,?_,(ih _ _).mp ⟨?_,?_⟩⟩
      · intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact bad 0 i.succ (by simp)
      · intro i; simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cost i.succ
      · intro i j lt; exact bad i.succ j.succ (by simpa using lt)
    · rintro ⟨fee,no,tail⟩
      obtain ⟨cost,bad⟩ := (ih _ _).mpr tail
      constructor
      · intro i; refine Fin.cases (by simpa using fee) (fun i => ?_) i
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cost i
      · intro i j; refine Fin.cases (fun h => ?_) (fun a h => ?_) i
        · refine Fin.cases (fun lt => ?_) (fun b _ => ?_) j h
          · omega
          · exact no _ (List.mem_ofFn.mpr ⟨b,rfl⟩)
        · refine Fin.cases (fun lt => ?_) (fun b lt => ?_) j h
          · exact (Nat.not_lt_zero _ lt).elim
          · exact bad a b (by simpa using lt)

def playable (q n : Nat) := ∃ f : Fin n→Rooted q, Indexed Rooted.n (fun S T => Nonempty (Emb S T)) 1 f

theorem spectrum (q n : Nat) : playable q n ↔ ∃ xs : List (TreeResearch.Tree q), TreeResearch.TreeLegal 1 xs ∧ xs.length=n := by
  constructor
  · rintro ⟨f,sz,bad⟩
    refine ⟨List.ofFn (fun i => table (f i)),(indexedIff _ _ _ _).mp ⟨sz,?_⟩,List.length_ofFn⟩
    intro i j lt h; exact bad i j lt ((tableEmbedding ..).mpr h)
  · rintro ⟨xs,h,rfl⟩
    have rep : List.ofFn xs.get=xs := by apply List.ext_getElem <;> simp
    have indexed := (indexedIff _ _ 1 xs.get).mpr (rep ▸ h)
    refine ⟨fun i => order (xs.get i),indexed.1,?_⟩
    intro i j lt hit; exact indexed.2 i j lt ((orderEmbedding ..).mp hit)

def HasMaximum (q n : Nat) := playable q n ∧ ∀m, playable q m → m≤n

theorem maximumIff (q n : Nat) : HasMaximum q n ↔ TreeResearch.IsTREE q n := by
  constructor
  · rintro ⟨hit,cap⟩; exact ⟨(spectrum ..).mp hit,fun xs good => cap _ ((spectrum ..).mpr ⟨xs,good,rfl⟩)⟩
  · rintro ⟨hit,cap⟩; refine ⟨(spectrum ..).mpr hit,?_⟩
    intro m hm; obtain ⟨xs,good,rfl⟩ := (spectrum ..).mp hm; exact cap xs good

theorem orderMaximum (q : Nat) : HasMaximum q (StandardTree.TREE q) :=
  (maximumIff ..).mpr (StandardTree.specification q)

/-- The maximum defined from the indexed game on finite posets. Its uniqueness
is proved by comparison of all attained sequence lengths. -/
theorem existsUniqueLength (q : Nat) : ∃ n, HasMaximum q n ∧ ∀m, HasMaximum q m → m=n :=
  ⟨StandardTree.TREE q,orderMaximum q,fun _ h => StandardTree.unique ((maximumIff ..).mp h)⟩

noncomputable def TREE (q : Nat) : Nat := (existsUniqueLength q).choose

theorem TREE_eq_native (q : Nat) : TREE q=StandardTree.TREE q :=
  StandardTree.unique ((maximumIff ..).mp (existsUniqueLength q).choose_spec.1)

/-- Two colours distinguish the root of the target chain from its child.
Every embedding of this source must move the root. -/
def one : Rooted 2 where
  n := 1
  colour := fun _ => 1
  anc := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial
  anti := fun _ _ => Subsingleton.elim _ _
  root := 0
  least := fun _ => trivial
  linear := fun _ _ => Or.inl trivial

def two : Rooted 2 where
  n := 2
  colour := id
  anc := (·≤·)
  refl := Fin.le_refl
  trans := Fin.le_trans
  anti := Fin.le_antisymm
  root := 0
  least := fun _ => Nat.zero_le _
  linear := fun _ _ => Fin.le_total _ _

theorem movement : Nonempty (Emb one two) ∧ ∀m : Emb one two, m.map one.root≠two.root := by
  refine ⟨⟨⟨fun _ => (1 : Fin 2),fun {x y} _ => (show (x : Fin 1)=y from @Subsingleton.elim (Fin 1) inferInstance x y),fun _ => rfl,?_⟩⟩,?_⟩
  · intro x y z _; exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ h _ => h⟩
  · intro m eq
    have col := m.colour one.root
    rw [eq] at col
    exact (by decide : (0 : Fin 2)≠1) col

#print axioms maximumIff
#print axioms orderMaximum
#print axioms TREE_eq_native
#print axioms movement
end FriedmanOrderBridge
