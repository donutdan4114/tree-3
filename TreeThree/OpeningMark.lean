import TreeThree.OpeningLift

/-! Colour transfers using a distinguished vertex in the two-colour game.
A legal suffix may be recoloured by a rule depending on its opening.
It is enough to reflect comparisons on that suffix. -/
namespace TreeThree.OpeningMark
open TreeResearch GlobalExchange Small Pairs Opening

abbrev C : Pair := (edge 0 0, fan 1 0 0)
abbrev B : Pair := (edge 0 0, path 1 0 1)
abbrev A : Pair := (edge 0 0, path 1 1 0)
abbrev H : Pair := (edge 1 0, fan 0 0 1)

theorem transferOn {P : Game} (code : Bi → Bi)
    (reflect : ∀ {S T}, P S → P T → E (code S) (code T) → E S T)
    (fee : ∀ S, P S → (code S).n ≤ S.n)
    {t : Nat} {xs : List Bi} (ok : TreeLegal t xs) (all : ∀ T ∈ xs, P T) :
    TreeLegal t (xs.map code) := by
  induction xs generalizing t with
  | nil => trivial
  | cons S xs ih =>
    have head := all S (.head _)
    have tail : ∀ T ∈ xs, P T := fun T h => all T (.tail _ h)
    refine ⟨(fee S head).trans ok.1,?_,ih ok.2.2 tail⟩
    intro U hu e
    obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hu
    exact ok.2.1 T ht (reflect head (tail T ht) e)

theorem reduce {p q : Pair} (code : Bi → Bi)
    (reflect : ∀ {S T}, after hit p S → after hit p T → E (code S) (code T) → E S T)
    (fee : ∀ S, after hit p S → (code S).n ≤ S.n)
    (good : ∀ S, after hit p S → after hit q (code S)) :
    score hit p ≤ score hit q := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after hit p)).1
  have new := transferOn code reflect fee ok all
  have cap := (peakSpec 4 (after hit q)).2 _ new (by
    intro T ht
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
    exact good S (all S hs))
  rw [List.length_map,len] at cap
  exact cap

theorem bit (x : Bit) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) x

theorem sameBit {x y c : Bit} (h : x = c ↔ y = c) : x = y := by
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;>
    rcases bit c with rfl|rfl <;> simp_all

theorem zeroExists {T : Bi} (h : hit T) : ∃ x, T.colour x = 0 := by
  by_contra no
  exact h (fun x => (bit _).resolve_left (fun hx => no ⟨x,hx⟩))

theorem extremum {α : Type} (R : α → α → Prop) (P : α → Prop)
    (irr : ∀ x, ¬ R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (xs : List α) (avail : ∃ x ∈ xs, P x) :
    ∃ m, P m ∧ ∀ y ∈ xs, P y → ¬ R m y := by
  classical
  induction xs with
  | nil => simp at avail
  | cons x xs ih =>
    by_cases rest : ∃ y ∈ xs, P y
    · obtain ⟨m,hm,best⟩ := ih rest
      by_cases improve : P x ∧ R m x
      · refine ⟨x,improve.1,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|h
        · exact irr _
        · exact fun e => best y h py (trans m x y improve.2 e)
      · refine ⟨m,hm,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|h
        · exact fun e => improve ⟨py,e⟩
        · exact best y h py
    · obtain ⟨y,hy,py⟩ := avail
      have eq := (List.mem_cons.mp hy).resolve_right (fun h => rest ⟨y,h,py⟩)
      subst y
      refine ⟨x,py,?_⟩
      intro z hz pz
      rcases List.mem_cons.mp hz with rfl|h
      · exact irr _
      · exact (rest ⟨z,h,pz⟩).elim

theorem lastZero {T : Bi} (ok : hit T) :
    ∃ m, T.colour m = 0 ∧ ∀ y, T.colour y = 0 → ¬ Above T m y := by
  obtain ⟨x,hx⟩ := zeroExists ok
  obtain ⟨m,h,best⟩ := extremum (Above T) (fun y => T.colour y = 0)
    (fun _ h => h.2 rfl) (fun _ _ _ => above_trans)
    (List.ofFn id) ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,hx⟩
  exact ⟨m,h,fun y => best y (List.mem_ofFn.mpr ⟨y,rfl⟩)⟩

theorem firstZero {T : Bi} (ok : hit T) :
    ∃ m, T.colour m = 0 ∧ ∀ y, T.colour y = 0 → ¬ Above T y m := by
  obtain ⟨x,hx⟩ := zeroExists ok
  obtain ⟨m,h,best⟩ := extremum (fun x y => Above T y x) (fun y => T.colour y = 0)
    (fun _ h => h.2 rfl) (fun _ _ _ a b => above_trans b a)
    (List.ofFn id) ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,hx⟩
  exact ⟨m,h,fun y => best y (List.mem_ofFn.mpr ⟨y,rfl⟩)⟩

def mark (S : Bi) (m : V S) : Bi :=
  { S with colour := fun i => if i = m then 0 else 1 }

theorem onlyMark {S : Bi} {m x : V S} : (mark S m).colour x = 0 ↔ x = m := by
  simp [mark]

theorem accept (S : Bi) (m : V S) : after hit C (mark S m) := by
  refine ⟨fun h => ?_,?_,?_⟩
  · have no : (mark S m).colour m = 1 := h m
    rw [onlyMark.mpr rfl] at no
    contradiction
  · intro e
    obtain ⟨x,y,hx,hy,u⟩ := edge_iff.mp e
    exact u.2 ((onlyMark.mp hx).trans (onlyMark.mp hy).symm)
  · intro e
    obtain ⟨x,y,z,_,hy,hz,_,_,ne,_⟩ := three_iff.mp e
    exact ne ((onlyMark.mp hy).trans (onlyMark.mp hz).symm)

theorem matched {S T : Bi} {m : V S} {n : V T}
    (e : Embedding (mark S m) (mark T n)) : e.f m = n :=
  onlyMark.mp ((e.label m).trans (onlyMark.mpr rfl))

theorem meet_iff {S T : Bi} {m : V S} {n : V T}
    (e : Embedding (mark S m) (mark T n)) (x y : V S) :
    T.meet (e.f x) (e.f y) = e.f x ↔ S.meet x y = x := by
  have eq : e.f (S.meet x y) = T.meet (e.f x) (e.f y) := e.infimum x y
  rw [←eq]
  exact ⟨e.inj,congrArg _⟩

theorem above_iff {S T : Bi} {m : V S} {n : V T}
    (e : Embedding (mark S m) (mark T n)) (x y : V S) :
    Above T (e.f x) (e.f y) ↔ Above S x y := by
  unfold Above
  rw [meet_iff e]
  exact and_congr_right (fun _ => not_congr ⟨e.inj,congrArg _⟩)

/-- Recovering one of the two colours by a relation to a single vertex is
enough, provided embeddings preserve and reflect that relation. -/
theorem byMark {p : Pair} (c : Bit) (R : ∀ T : Bi, V T → V T → Prop)
    (rule : ∀ T, after hit p T → ∃ m, ∀ x, T.colour x = c ↔ R T m x)
    (stable : ∀ {S T : Bi} {m : V S} {n : V T}
      (e : Embedding (mark S m) (mark T n)) (x : V S), R T n (e.f x) ↔ R S m x) :
    score hit p ≤ score hit C := by
  classical
  have existsMark (T : Bi) : ∃ m, after hit p T → ∀ x, T.colour x = c ↔ R T m x := by
    by_cases h : after hit p T
    · obtain ⟨m,hm⟩ := rule T h
      exact ⟨m,fun _ => hm⟩
    exact ⟨⟨0,T.nonempty⟩,fun h' => (h h').elim⟩
  let k (T : Bi) := (existsMark T).choose
  refine reduce (fun S => mark S (k S)) ?_ (fun _ _ => Nat.le_refl _) (fun S _ => accept S _)
  intro S T hs ht e
  obtain ⟨f⟩ := e
  refine ⟨⟨f.f,f.inj,?_,f.infimum⟩⟩
  intro x
  exact sameBit (((existsMark T).choose_spec ht (f.f x)).trans
    ((stable f x).trans ((existsMark S).choose_spec hs x).symm))

theorem meetLeft (T : Bi) (x y : V T) :
    T.meet (T.meet x y) x = T.meet x y := by
  rw [T.comm _ x,← T.assoc,T.idem]

theorem meetRight (T : Bi) (x y : V T) :
    T.meet (T.meet x y) y = T.meet x y := by
  rw [T.assoc,T.idem]

theorem forkAt {T : Bi} {x y : V T} {a b c : Bit}
    (hm : T.colour (T.meet x y) = a) (hx : T.colour x = b) (hy : T.colour y = c)
    (lx : T.meet x y ≠ x) (ly : T.meet x y ≠ y) : E (fan a b c) T := by
  refine three_iff.mpr ⟨_,_,_,hm,hx,hy,⟨meetLeft ..,lx⟩,⟨meetRight ..,ly⟩,?_,rfl⟩
  rintro rfl
  exact lx (T.idem _)

theorem unique_iff {T : Bi} : after hit C T ↔ ∃ m, ∀ x, T.colour x = 0 ↔ x = m := by
  constructor
  · rintro ⟨someZero,edgeNo,fanNo⟩
    obtain ⟨m,hm⟩ := zeroExists someZero
    refine ⟨m,fun x => ⟨fun hx => ?_,fun h => h.symm ▸ hm⟩⟩
    by_contra ne
    have left : T.meet x m ≠ x := fun h => edgeNo (edge_iff.mpr ⟨x,m,hx,hm,h,ne⟩)
    have right : T.meet x m ≠ m := fun h =>
      edgeNo (edge_iff.mpr ⟨m,x,hm,hx,(T.comm m x).trans h,Ne.symm ne⟩)
    rcases bit (T.colour (T.meet x m)) with h|h
    · exact edgeNo (edge_iff.mpr ⟨_,x,h,hx,meetLeft ..,left⟩)
    exact fanNo (forkAt h hx hm left right)
  · rintro ⟨m,hm⟩
    refine ⟨fun h => ?_,?_,?_⟩
    · have : T.colour m = 1 := h _
      rw [(hm m).mpr rfl] at this
      contradiction
    · intro e
      obtain ⟨x,y,hx,hy,u⟩ := edge_iff.mp e
      exact u.2 (((hm x).mp hx).trans ((hm y).mp hy).symm)
    · intro e
      obtain ⟨x,y,z,_,hy,hz,_,_,ne,_⟩ := three_iff.mp e
      exact ne (((hm y).mp hy).trans ((hm z).mp hz).symm)

end TreeThree.OpeningMark
