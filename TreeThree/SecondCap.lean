import TreeThree.SecondShadow

/-! A finite horizon on the vertex count. Once the allowance reaches
the cap, every surviving shape can be played. For cap t+2, maximizing
length is equivalent to minimizing two specified omission counts. -/
noncomputable section
namespace TreeThree.SecondCap
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three)
open Profile (Present)
open scoped Classical

variable {x y z : Trio} {xs ys pre : List Trio} {t s b n : Nat}
  {P Q : Trio → Prop}

def cap (t : Nat) (P : Trio → Prop) (z : Trio) := P z ∧ cost z ≤ t+2

/-- Both the allowance and the cap are fixed before the first move. -/
def Prefix (t : Nat) (P : Trio → Prop) (x y : Trio) :=
  P x ∧ P y ∧ cost x = t ∧ cost y = t+1 ∧ ¬ Match x y

def first (t : Nat) (P : Trio → Prop) (x z : Trio) :=
  P z ∧ cost z = t+1 ∧ Match x z

def second (t : Nat) (P : Trio → Prop) (x y z : Trio) :=
  P z ∧ cost z = t+2 ∧ (Match x z ∨ Match y z)

/-- Each direction of the defining equivalence for bounded predicates
is proved in `catalog` below. -/
def table (Q : Trio → Prop) : Finset (Set Trio) :=
  if h : ∃ S, Catalog Q S then h.choose else ∅

def tally (Q : Trio → Prop) := (table Q).card
def total (t : Nat) (P : Trio → Prop) := tally (cap t P)
def loss (t : Nat) (P : Trio → Prop) (x y : Trio) :=
  tally (first t P x) + tally (second t P x y)

theorem best (r : Rule P b) (t : Nat) (sub : ∀ x, Q x → P x) :
    ∃ xs, Opt t Q xs := by
  obtain ⟨n,h⟩ : ∃ n, Trio.Maximum P t n := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,TrioMore.pairSpec t⟩
    exact ⟨_,TrioMore.tripleSpec t⟩
  let F (k : Nat) := ∃ xs, Play t xs ∧ (∀ x ∈ xs, Q x) ∧ xs.length = k
  have start : F 0 := ⟨[],trivial,by simp,rfl⟩
  obtain ⟨xs,p,g,l⟩ := Nat.findGreatest_spec (P:=F) (Nat.zero_le n) start
  refine ⟨xs,p,g,?_⟩
  intro ys leg ok
  rw [l]
  exact Nat.le_findGreatest (P:=F) (h.2 _ leg (fun y m => sub y (ok y m))) ⟨_,leg,ok,rfl⟩

theorem fullCatalog (a : Opt s Q xs) (small : ∀ z, Q z → cost z ≤ s) :
    Catalog Q (xs.map shape).toFinset := by
  intro c
  rw [List.mem_toFinset]
  constructor
  · intro m
    obtain ⟨u,h,e⟩ := List.mem_map.mp m
    exact ⟨u,a.2.1 _ h,e⟩
  rintro ⟨u,h,rfl⟩
  obtain ⟨v,m,e,f⟩ := a.maxed.initial law h (small u h)
  exact List.mem_map.mpr ⟨v,m,shapeEq.mpr ⟨f,e⟩⟩

theorem catalog (r : Rule P b) (sub : ∀ z, Q z → P z)
    (small : ∀ z, Q z → cost z ≤ s) : Catalog Q (table Q) := by
  obtain ⟨xs,a⟩ := best r s sub
  have e : ∃ S, Catalog Q S := ⟨_,fullCatalog a small⟩
  rw [table,dif_pos e]
  exact e.choose_spec

theorem card {C : Finset (Set Trio)} (c : Catalog P C) : tally P = C.card := by
  have h : ∃ S, Catalog P S := ⟨C,c⟩
  unfold tally table
  rw [dif_pos h]
  exact congrArg Finset.card (Finset.ext fun r => (h.choose_spec r).trans (c r).symm)

theorem uniqueShapes (a : Play t xs) : (xs.map shape).toFinset.card = xs.length := by
  have distinct : (xs.map shape).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (Profile.necessary a).1.imp (fun z e => z (shapeEq.mp e))
  rw [List.toFinset_card_of_nodup distinct,List.length_map]

/-- General exhaustion rule, applicable once the current allowance
covers every remaining eligible shape. -/
theorem fill (a : Opt s Q xs) (small : ∀ z, Q z → cost z ≤ s) :
    tally Q = xs.length :=
  (card (fullCatalog a small)).trans (uniqueShapes a.1)

theorem Prefix.join (p : Prefix t P x y)
    (a : Opt (t+2) (Live (cap t P) [x,y]) xs) :
    Play t (x::y::xs) ∧ ∀ z ∈ x::y::xs, cap t P z := by
  obtain ⟨px,py,cx,cy,h⟩ := p
  have all := a.2.1
  refine ⟨⟨cx.le,?_,cy.le,?_,a.1⟩,?_⟩
  · intro z m
    rcases List.mem_cons.mp m with rfl|u
    · exact h
    exact (all z u).2 x (by simp)
  · exact fun z u => (all z u).2 y (by simp)
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨px,by omega⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨py,by omega⟩
  exact (all _ m).1

theorem Prefix.existsTail (p : Prefix t P x y) (r : Rule P b) :
    ∃ xs, Opt (t+2) (Live (cap t P) [x,y]) xs ∧
      Play t (x::y::xs) ∧ ∀ z ∈ x::y::xs, cap t P z := by
  obtain ⟨xs,a⟩ := best (Q:=Live (cap t P) [x,y]) r (t+2) (fun _ h => h.1.1)
  exact ⟨xs,a,p.join a⟩

/-- After a fixed full-cost pair, every shape in the cap is either
selected or lies in exactly one of the two excluded layers. -/
theorem partition (p : Prefix t P x y)
    (a : Opt (t+2) (Live (cap t P) [x,y]) xs) (q : cap t P z) :
    Present Match (x::y::xs) z ↔ ¬ first t P x z ∧ ¬ second t P x y z := by
  obtain ⟨_,_,cx,cy,no⟩ := p
  have sz := q.2
  constructor
  · rintro ⟨u,m,f,g⟩
    have e := TagExact.sameCost (shapeEq.mpr ⟨f,g⟩)
    rcases List.mem_cons.mp m with rfl|m
    · unfold first second
      omega
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨fun h => no (law.trans h.2.2 f),fun h => by have := h.2.1; omega⟩
    have l := a.2.1 _ m
    have n : ¬ Match x z := fun k => l.2 x (by simp) (law.trans k f)
    have d : ¬ Match y z := fun k => l.2 y (by simp) (law.trans k f)
    simp [first,second,n,d]
  rintro ⟨h,k⟩
  by_cases e : Match x z
  · have le := TrioNext.mono e
    have cm : cost x = cost z := by
      have l : cost z ≠ t+1 := fun l => h ⟨q.1,l,e⟩
      have u : cost z ≠ t+2 := fun u => k ⟨q.1,u,.inl e⟩
      omega
    exact ⟨x,.head _,reverseMatch e cm,e⟩
  by_cases f : Match y z
  · have le := TrioNext.mono f
    have u : cost z ≠ t+2 := fun u => k ⟨q.1,u,.inr f⟩
    exact ⟨y,.tail _ (.head _),reverseMatch f (by omega),f⟩
  have live : Live (cap t P) [x,y] z := ⟨q,by simp [e,f]⟩
  obtain ⟨w,m,f,g⟩ := a.maxed.initial law live sz
  exact ⟨w,.tail _ (.tail _ m),f,g⟩

theorem firstCatalog (r : Rule P b) :
    Catalog (first t P x) (table (first t P x)) :=
  catalog (s:=t+1) r (fun _ h => h.1) (fun _ h => h.2.1.le)

theorem secondCatalog (r : Rule P b) :
    Catalog (second t P x y) (table (second t P x y)) :=
  catalog (s:=t+2) r (fun _ h => h.1) (fun _ h => h.2.1.le)

theorem capCatalog (r : Rule P b) :
    Catalog (cap t P) (table (cap t P)) :=
  catalog (s:=t+2) r (fun _ h => h.1) (fun _ h => h.2)

/-- Exact length equation for the best continuation after any full
legal pair. Shape counts include no multiplicities from vertex names. -/
theorem fixed (r : Rule P b) (p : Prefix t P x y)
    (a : Opt (t+2) (Live (cap t P) [x,y]) xs) :
    (x::y::xs).length + loss t P x y = total t P := by
  let C := ((x::y::xs).map shape).toFinset
  let D := table (first t P x)
  let F := table (second t P x y)
  have c : ∀ w, shape w ∈ C ↔ Present Match (x::y::xs) w := by
    intro w
    simp only [C,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨u,m,e⟩
      exact ⟨u,m,(shapeEq.mp e).2,(shapeEq.mp e).1⟩
    rintro ⟨u,m,l,f⟩
    exact ⟨u,m,shapeEq.mpr ⟨f,l⟩⟩
  have d : Catalog (first t P x) D := firstCatalog r
  have f : Catalog (second t P x y) F := secondCatalog r
  have sep : Disjoint D F := by
    apply Finset.disjoint_left.mpr
    intro w u v
    obtain ⟨z,h,rfl⟩ := (d w).mp u
    obtain ⟨l,g,e⟩ := (f _).mp v
    have := TagExact.sameCost e
    have := g.2.1
    have := h.2.1
    omega
  have other : Disjoint C (D ∪ F) := by
    apply Finset.disjoint_left.mpr
    intro w u v
    rcases Finset.mem_union.mp v with b|b
    · obtain ⟨z,h,rfl⟩ := (d w).mp b
      have q : cap t P z := ⟨h.1,by have := h.2.1; omega⟩
      exact ((partition p a q).mp ((c _).mp u)).1 h
    obtain ⟨z,h,rfl⟩ := (f w).mp b
    exact ((partition p a ⟨h.1,h.2.1.le⟩).mp ((c _).mp u)).2 h
  have all : Catalog (cap t P) (C ∪ (D ∪ F)) := by
    intro w
    rw [Finset.mem_union,Finset.mem_union,d w,f w]
    constructor
    · rintro (u|⟨v,g,e⟩|⟨v,g,e⟩)
      · obtain ⟨z,m,e⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
        exact ⟨z,(p.join a).2 _ m,e⟩
      · exact ⟨v,⟨g.1,by have := g.2.1; omega⟩,e⟩
      exact ⟨v,⟨g.1,g.2.1.le⟩,e⟩
    rintro ⟨z,q,rfl⟩
    by_cases u : first t P x z
    · exact Or.inr (Or.inl ⟨z,u,rfl⟩)
    by_cases v : second t P x y z
    · exact Or.inr (Or.inr ⟨z,v,rfl⟩)
    exact Or.inl ((c _).mpr ((partition p a q).mpr ⟨u,v⟩))
  have cl : C.card = (x::y::xs).length := uniqueShapes (p.join a).1
  rw [total,card all,Finset.card_union_of_disjoint other,
    Finset.card_union_of_disjoint sep,cl]
  rfl

/-- Any strict affordable extension of the actual head would have been
forced into the play, which contradicts legality. -/
theorem noExtension (a : Opt s Q (x::xs)) (q : Q z) (fit : cost z ≤ s)
    (e : Match x z) (lt : cost x < cost z) : False := by
  obtain ⟨u,m,h,_⟩ := a.maxed.initial law q fit
  rcases List.mem_cons.mp m with rfl|m
  · exact (not_le_of_gt lt) (TrioNext.mono h)
  exact a.1.2.1 u m (law.trans e h)

/-- The cap has no effect on the full costs of the first two moves. -/
theorem prefixUnder (r : Rule P b) (sub : ∀ u, Q u → P u)
    (inc : ∀ u, P u → cost u ≤ t+2 → Q u) (opt : Opt t Q (x::y::xs)) :
    Prefix t P x y := by
  have px := sub x (opt.2.1 x (.head _))
  have py := sub y (opt.2.1 y (.tail _ (.head _)))
  have cx : cost x = t := by
    apply le_antisymm opt.1.1
    by_contra! lt
    obtain ⟨a,_,ha,_⟩ := TagPeak.witnesses r px
    have := ha.2.2
    exact noExtension opt (z:=a) (inc _ ha.1 (by omega)) (by omega) ha.2.1 (by omega)
  have no : ¬ Match x y := opt.1.2.1 y (.head _)
  refine ⟨px,py,cx,?_,no⟩
  have tail := Second.afterOne opt
  apply le_antisymm tail.1.1
  by_contra! lt
  have blocked {z} (lift : TagPeak.Lift P y z) : Match x z := by
    by_contra avoid
    have := lift.2.2
    exact noExtension tail (z:=z) (Second.live (inc _ lift.1 (by omega)) avoid)
      (by omega) lift.2.1 (by omega)
  obtain ⟨a,c,ha,hc,diff,both⟩ := TagPeak.witnesses r py
  have ea := blocked ha
  have ec := blocked hc
  by_cases eq : cost x = cost y
  · exact no (both x eq ea ec)
  have := TrioNext.mono ea
  have := ha.2.2
  exact diff (law.trans (reverseMatch ea (by omega)) ec)

theorem prefixOf (r : Rule P b) (opt : Opt t (cap t P) (x::y::xs)) :
    Prefix t P x y :=
  prefixUnder r (fun _ h => h.1) (fun _ p l => ⟨p,l⟩) opt

theorem exactLength (r : Rule P b) (opt : Opt t (cap t P) (x::y::xs)) :
    (x::y::xs).length + loss t P x y = total t P :=
  fixed r (prefixOf r opt) (Opt.suffix (pre:=[x,y]) opt)

theorem minimizes (r : Rule P b) (opt : Opt t (cap t P) (x::y::xs))
    {u v : Trio} (p : Prefix t P u v) : loss t P x y ≤ loss t P u v := by
  obtain ⟨zs,a,leg,h⟩ := p.existsTail r
  have := fixed r p a
  have := opt.2.2 _ leg h
  have := exactLength r opt
  omega

theorem existsPair (r : Rule P b) (p : Prefix t P x y) :
    ∃ u v xs, Opt t (cap t P) (u::v::xs) := by
  obtain ⟨xs,a⟩ := best (Q:=cap t P) r t (fun _ h => h.1)
  obtain ⟨zs,_,leg,h⟩ := p.existsTail r
  have len := a.2.2 _ leg h
  match xs with
  | [] => simp at len
  | [_] => simp at len
  | u::v::us => exact ⟨u,v,us,a⟩

/-- Characterization of all maximizing full-cost pairs. The cap
restricts the moves, while the allowance still increases each turn. -/
theorem optimalPair (r : Rule P b) (p : Prefix t P x y) :
    (∃ xs, Opt t (cap t P) (x::y::xs)) ↔
      ∀ u v, Prefix t P u v → loss t P x y ≤ loss t P u v := by
  constructor
  · rintro ⟨xs,a⟩ u v q
    exact minimizes r a q
  intro low
  obtain ⟨u,v,zs,o⟩ := existsPair r p
  obtain ⟨xs,a,leg,h⟩ := p.existsTail r
  have := fixed r p a
  have := exactLength r o
  have := low u v (prefixOf r o)
  refine ⟨xs,leg,h,?_⟩
  intro as ok g
  exact (o.2.2 _ ok g).trans (by omega)

/-- A candidate attaining a proved lower bound on combined omissions
certifies the exact maximum length at cap t+2. -/
theorem certificate (r : Rule P b) (p : Prefix t P x y)
    (attained : loss t P x y = n)
    (lower : ∀ u v, Prefix t P u v → n ≤ loss t P u v) :
    Trio.Maximum (cap t P) t (total t P - n) := by
  obtain ⟨xs,a⟩ := (optimalPair r p).mpr (fun u v q => attained.le.trans (lower u v q))
  have len := exactLength r a
  have eq : (x::y::xs).length = total t P - n := by omega
  exact ⟨⟨_,a.1,a.2.1,eq⟩,fun as leg h => (a.2.2 _ leg h).trans eq.le⟩

/-- The two separate shadow counts used in the Three calculation.
For example, verified minima of 6 and 34 at a common witness would
give a deficit of exactly 40. The counting hypotheses are explicit. -/
theorem three {i j : Nat} (p : Prefix t Three x y)
    (atFirst : tally (first t Three x) = i)
    (atSecond : tally (second t Three x y) = j)
    (lower : ∀ u v, Prefix t Three u v →
      i ≤ tally (first t Three u) ∧ j ≤ tally (second t Three u v)) :
    Trio.Maximum (cap t Three) t (total t Three - (i+j)) := by
  exact certificate (b:=9) (.inr ⟨rfl,rfl⟩) p (congrArg₂ Nat.add atFirst atSecond)
    (fun u v q => Nat.add_le_add (lower u v q).1 (lower u v q).2)

#print axioms firstCatalog
#print axioms secondCatalog
#print axioms capCatalog
#print axioms fill
#print axioms fixed
#print axioms prefixUnder
#print axioms prefixOf
#print axioms exactLength
#print axioms minimizes
#print axioms optimalPair
#print axioms certificate
#print axioms three
end TreeThree.SecondCap
end
