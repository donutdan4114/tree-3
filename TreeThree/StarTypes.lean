import TreeThree.FullCode
import TreeThree.MixOrder
import TreeThree.StarSpare

/-! Separate three residuals after a star and two more arms, at
least one of which fits the complete tree of edge height n+1.
The other fits that tree or the next larger star. Copy index j pads
just the last fork. -/
noncomputable section
namespace TreeThree.StarTypes
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize child)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open MixOrder (Both)
open MixPair (pack)
open GuardPair (fork forkSize left)
open ArmReplay (stem stemIn stemSize stemCancel)
open FullCode (full)
open StarSpare (High)
variable {A B C D P U V W T L U' V' W' L' : Tree 1} {x y p q : Trio}
variable {d n i j k b : Nat} {c : Tree 1 → Tree 1}

def One (B : Tree 1) (x : Trio) := ∃ i, E B (x i)
def Two (B : Tree 1) (x : Trio) := ∃ i j, i ≠ j ∧ E B (x i) ∧ E B (x j)
def Large (A : Tree 1) (x : Trio) := ∀ i, A.n < (x i).n
def Warm (A B : Tree 1) (x : Trio) :=
  High A x ∧ (Two B x ∨ (One B x ∧ Large A x))

theorem One.map (p : One B x) (e : Match x y) : One B y := by
  obtain ⟨i,s⟩ := p
  obtain ⟨f,_,h⟩ := e
  exact ⟨_,ProfileTrees.law.trans s (h i)⟩

theorem Two.map (p : Two B x) (e : Match x y) : Two B y := by
  obtain ⟨i,j,ne,s,t⟩ := p
  obtain ⟨f,inj,h⟩ := e
  exact ⟨_,_,inj.ne ne,ProfileTrees.law.trans s (h i),ProfileTrees.law.trans t (h j)⟩

theorem Two.one (p : Two B x) : One B x := by
  obtain ⟨i,_,_,s,_⟩ := p
  exact ⟨i,s⟩

theorem Large.map (p : Large A x) (e : Match x y) : Large A y := by
  obtain ⟨f,inj,h⟩ := e
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  exact (p i).trans_le (ProfileTrees.mono (h i))

theorem Warm.map (p : Warm A B x) (e : Match x y) : Warm A B y := by
  refine ⟨p.1.map e,?_⟩
  rcases p.2 with l|⟨o,s⟩
  · exact .inl (l.map e)
  exact .inr ⟨o.map e,s.map e⟩

def pad (p : Trio) (j : Nat) : Trio := ![p 0,p 1,stem (p 2) j]

theorem price (p : Trio) (j : Nat) : cost (pad p j) = cost p + j := by
  change (p 0).n+(p 1).n+(stem (p 2) j).n = _
  rw [stemSize,cost]
  omega

private theorem across (a : E A B) (j : Nat) : E A (stem (fork B W) j) :=
  ProfileTrees.law.trans a (ProfileTrees.law.trans (left _ _) (stemIn _ _))

private theorem noStar {m : Nat} {f : Fin m → Tree 1} (bound : m ≤ d)
    (miss : ∀ i, ¬ E (bush (d+1)) (f i)) : ¬ E (bush (d+1)) (RayShape.node f) := by
  intro e
  rcases RayShape.project e with ⟨p,inj,_⟩|⟨i,e⟩
  · have le : d+1 ≤ m := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  exact miss i e

private theorem gap (d) : ¬ E (bush (d+1)) (bush d) := by
  intro e
  have h := ProfileTrees.mono e
  simp only [bushSize] at h
  omega

private theorem missPad (hd : 3 ≤ d) (miss : ¬ E (bush (d+1)) W) (j : Nat) :
    ¬ E (bush (d+1)) (stem (fork (bush d) W) j) := by
  induction j with
  | zero =>
    apply noStar (by omega)
    intro i
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
    · exact gap _
    exact miss
  | succ j ih => exact noStar (by omega : 1 ≤ d) (fun _ => ih)

def low (B L U V : Tree 1) : Trio := ![L,fork B U,fork B V]

def plain (A : Tree 1) (x : Trio) : Trio := GuardPrefix.wrap A x

def pair (A B P U V W : Tree 1) : Trio := ![A,pack P U V,fork B W]

theorem lowFacts (m : ¬ E A L) (B U V j) :
    ¬ High A (pad (low B L U V) j) ∧ Two B (pad (low B L U V) j) :=
  ⟨fun h => m (h 0),1,2,by decide,left B U,across (ProfileTrees.law.refl B) j⟩

private theorem plainAt (A : Tree 1) (x : Trio) (j : Nat) (i : Fin 3) :
    ∃ k, pad (plain A x) j i = stem (fork A (x i)) k := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  exact ⟨j,rfl⟩

theorem plainFacts (hd : 3 ≤ d) (m : ¬ One (bush (d+1)) x) (j : Nat) :
    High (bush d) (pad (plain (bush d) x) j) ∧ Large (bush d) (pad (plain (bush d) x) j) ∧
      ¬ One (bush (d+1)) (pad (plain (bush d) x) j) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨k,h⟩ := plainAt (bush d) x j i
    rw [h]
    exact across (ProfileTrees.law.refl _) _
  · intro i
    obtain ⟨k,h⟩ := plainAt (bush d) x j i
    rw [h,stemSize,forkSize]
    omega
  rintro ⟨i,e⟩
  obtain ⟨k,h⟩ := plainAt (bush d) x j i
  rw [h] at e
  exact missPad hd (fun f => m ⟨i,f⟩) _ e

private theorem pairMiss (hd : 3 ≤ d) (u : ¬ E (bush (d+1)) U)
    (v : ¬ E (bush (d+1)) V) :
    ¬ E (bush (d+1)) (pack (full d (2*(n+1))) U V) := by
  apply noStar hd
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact FullCode.fullDegree _ _
  · exact u
  exact v

private theorem pairFix (a : ¬ E B A) (r : ¬ E B (pack P U V)) {i : Fin 3}
    (e : E B (pad (pair A B P U V W) j i)) : i = 2 := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact (a e).elim
  · exact (r e).elim
  rfl

theorem pairFacts (hd : 3 ≤ d) (u : ¬ E (bush (d+1)) U) (v : ¬ E (bush (d+1)) V)
    (W j) :
    let z := pad (pair (bush d) (bush (d+1)) (full d (2*(n+1))) U V W) j
    High (bush d) z ∧ One (bush (d+1)) z ∧ ¬ Large (bush d) z ∧ ¬ Two (bush (d+1)) z := by
  refine ⟨?_,⟨2,across (ProfileTrees.law.refl _) _⟩,fun h => Nat.lt_irrefl _ (h 0),?_⟩
  · intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact ProfileTrees.law.refl _
    · exact ProfileTrees.law.trans (FullCode.fullIn (by omega : 0 < d) (by omega : 1 ≤ 2*(n+1)))
        (child ![full d (2*(n+1)),U,V] 0)
    exact across (RayShape.anyBush _ (Nat.le_succ d)) _
  rintro ⟨i,l,ne,e,f⟩
  have pr := pairMiss (n:=n) hd u v
  exact ne ((pairFix (gap d) pr e).trans (pairFix (gap d) pr f).symm)

theorem lowCompare (a : E A B) (m : ¬ E A L') (l : Both x ![L,U,V])
    (r : Both y ![L',U',V']) (e : Match (pad (low B L U V) j) (pad (low B L' U' V') k)) :
    Match x y := by
  obtain ⟨f,inj,s⟩ := e
  have z : f 0 = 0 := by
    obtain ⟨i,h⟩ := Finite.surjective_of_injective inj 0
    have g := s i
    rw [h] at g
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h
    · exact (m (ProfileTrees.law.trans (across (W:=U) a 0) g)).elim
    exact (m (ProfileTrees.law.trans (across (W:=V) a j) g)).elim
  have h := s 0
  rw [z] at h
  apply l.wrap r h
  have i := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have t := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have w := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have g := s 1
  have q := s 2
  rcases (by omega : (f 1 = 1 ∧ f 2 = 2) ∨ (f 1 = 2 ∧ f 2 = 1)) with ⟨p,u⟩|⟨p,u⟩
  · rw [p] at g
    rw [u] at q
    exact .inl ⟨GuardPair.cancel g,stemCancel q⟩
  rw [p] at g
  rw [u] at q
  exact .inr ⟨stemCancel (j:=0) (k:=k) (A:=B) g,stemCancel (j:=j) (k:=0) (A:=B) q⟩

theorem plainCompare (e : Match (pad (plain A x) j) (pad (plain A y) k)) : Match x y := by
  obtain ⟨f,inj,s⟩ := e
  refine ⟨f,inj,?_⟩
  intro i
  obtain ⟨_,l⟩ := plainAt A x j i
  obtain ⟨_,r⟩ := plainAt A y k (f i)
  have h := s i
  rw [l,r] at h
  exact stemCancel h

def factor (d n : Nat) := d*(full d (2*(n+1))).n+2

structure Kit (d n : Nat) (c : Tree 1 → Tree 1) : Prop where
  degree : 3 ≤ d
  code : ∀ U, ¬ E (full d (n+1)) U →
    ¬ E (full d (2*(n+1))) (c U) ∧ ¬ E (bush (d+1)) (c U) ∧ (c U).n ≤ factor d n*U.n
  back : ∀ U V, ¬ E (full d (n+1)) U → ¬ E (full d (n+1)) V → E (c U) (c V) → E U V

theorem kitExists (hd : 3 ≤ d) : ∃ c, Kit d n c := by
  obtain ⟨c,g,h⟩ := FullCode.compile hd (by omega : 1 ≤ n+1)
  exact ⟨c,hd,fun U m => (g U m).2,h⟩

theorem packLarge (hd : 3 ≤ d) (U V) : (bush d).n < (pack (full d (2*(n+1))) U V).n := by
  have s : (bush d).n ≤ (full d (2*(n+1))).n :=
    ProfileTrees.mono (FullCode.fullIn (by omega : 0 < d) (by omega : 1 ≤ 2*(n+1)))
  rw [MixPair.packSize]
  omega

theorem pairCompare (kit : Kit d n c) (a : Both x ![W,U,V]) (b : Both y ![W',U',V'])
    (u : ¬ E (full d (n+1)) U) (v : ¬ E (full d (n+1)) V)
    (u' : ¬ E (full d (n+1)) U') (v' : ¬ E (full d (n+1)) V')
    (e : Match (pad (pair (bush d) (bush (d+1)) (full d (2*(n+1))) (c U) (c V) W) j)
      (pad (pair (bush d) (bush (d+1)) (full d (2*(n+1))) (c U') (c V') W') k)) :
    Match x y := by
  obtain ⟨f,inj,s⟩ := e
  have o := s 2
  have f2 := pairFix (gap d) (pairMiss (n:=n) kit.degree (kit.code U' u').2.1 (kit.code V' v').2.1)
    (ProfileTrees.law.trans (across (W:=W) (ProfileTrees.law.refl _) j) o)
  rw [f2] at o
  apply a.wrap b (stemCancel o)
  have g := s 1
  have f1 : f 1 = 1 := by
    have ne := inj.ne (by decide : (1 : Fin 3) ≠ 2)
    by_contra neq
    have eq : f 1 = 0 := by omega
    rw [eq] at g
    exact not_le_of_gt (packLarge (n:=n) kit.degree (c U) (c V)) (ProfileTrees.mono g)
  rw [f1] at g
  rcases MixPair.reflect (kit.code U' u').1 (kit.code V' v').1 g with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨kit.back _ _ u u' l,kit.back _ _ v v' r⟩
  exact .inr ⟨kit.back _ _ u v' l,kit.back _ _ v u' r⟩

/-- The comparison inside each class forgets the copy index. -/
inductive Recode (d n : Nat) (c : Tree 1 → Tree 1) (x : Trio) : Trio → Prop
  | low {L U V} : Both x ![L,U,V] → (¬ E (bush d) L) →
      Recode d n c x (StarTypes.low (bush (d+1)) L U V)
  | plain : (¬ One (bush (d+1)) x) → Recode d n c x (StarTypes.plain (bush d) x)
  | pair {W U V} : Both x ![W,U,V] → (¬ E (full d (n+1)) U) → (¬ E (full d (n+1)) V) →
      Recode d n c x (StarTypes.pair (bush d) (bush (d+1)) (full d (2*(n+1))) (c U) (c V) W)

theorem choose (a : E C (full d (n+1))) (b : E D (full d (n+1)) ∨ E D (bush (d+1)))
    (miss : ¬ Match ![bush d,C,D] x) : ∃ p, Recode d n c x p := by
  by_cases all : High (bush d) x
  · rcases b with b|b
    · obtain ⟨_,_,_,h,u,v⟩ := MixOrder.twoMissing all miss a b
      exact ⟨_,.pair h u v⟩
    by_cases h : One (bush (d+1)) x
    · obtain ⟨i,e⟩ := h
      obtain ⟨U,V,r⟩ := MixOrder.orient x i
      have g := all.map r.1
      refine ⟨_,.pair r ?_ ?_⟩
      · intro u
        apply miss
        apply TrioNext.law.trans _ r.2
        refine ⟨![2,1,0],by decide,?_⟩
        intro j
        rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
        · exact g 2
        · exact ProfileTrees.law.trans a u
        exact ProfileTrees.law.trans b e
      intro v
      apply miss
      apply TrioNext.law.trans _ r.2
      refine ⟨![1,2,0],by decide,?_⟩
      intro j
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · exact g 1
      · exact ProfileTrees.law.trans a v
      exact ProfileTrees.law.trans b e
    exact ⟨_,.plain h⟩
  unfold High at all
  push_neg at all
  obtain ⟨i,m⟩ := all
  obtain ⟨U,V,h⟩ := MixOrder.orient x i
  exact ⟨_,.low h m⟩

theorem Recode.separate (r : Recode d n c x p) (kit : Kit d n c) (j : Nat) :
    ¬ Warm (bush d) (bush (d+1)) (pad p j) := by
  rintro ⟨a,h⟩
  cases r with
  | low _ m => exact (lowFacts m _ _ _ j).1 a
  | plain m =>
    have no := (plainFacts kit.degree m j).2.2
    exact no (h.elim Two.one And.left)
  | pair _ u v =>
    obtain ⟨_,_,s,t⟩ := pairFacts (n:=n) kit.degree (kit.code _ u).2.1 (kit.code _ v).2.1 _ j
    exact h.elim t (fun g => s g.2)

theorem Recode.reflect (kit : Kit d n c) (l : Recode d n c x p) (r : Recode d n c y q)
    (h : Match (pad p j) (pad q k)) : Match x y := by
  cases l with
  | @low L U V a m =>
    have two := (lowFacts m (bush (d+1)) U V j).2.map h
    cases r with
    | low b n => exact lowCompare (RayShape.anyBush _ (Nat.le_succ d)) n a b h
    | plain n => exact ((plainFacts kit.degree n k).2.2 two.one).elim
    | pair _ u v =>
      exact ((pairFacts (n:=n) kit.degree (kit.code _ u).2.1 (kit.code _ v).2.1 _ k).2.2.2 two).elim
  | plain m =>
    obtain ⟨all,large,_⟩ := plainFacts kit.degree m j
    cases r with
    | low _ n => exact ((lowFacts n _ _ _ k).1 (all.map h)).elim
    | plain _ => exact plainCompare h
    | pair _ u v =>
      exact ((pairFacts (n:=n) kit.degree (kit.code _ u).2.1 (kit.code _ v).2.1 _ k).2.2.1
        (large.map h)).elim
  | @pair W U V a u v =>
    obtain ⟨all,one,_⟩ := pairFacts (n:=n) kit.degree (kit.code _ u).2.1 (kit.code _ v).2.1 W j
    cases r with
    | low _ n => exact ((lowFacts n _ _ _ k).1 (all.map h)).elim
    | plain n => exact ((plainFacts kit.degree n k).2.2 (one.map h)).elim
    | pair b u' v' => exact pairCompare kit a b u v u' v' h

#print axioms kitExists
#print axioms choose
#print axioms Recode.separate
#print axioms Recode.reflect
end TreeThree.StarTypes
end
