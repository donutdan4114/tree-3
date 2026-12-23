import TreeThree.SafeLow

/-! Replicate a fixed terminal tag on one side of a pair. Distinct
markers force that side of a comparison. On it, permutations cancel,
while a dive into the payload already gives the needed embedding. -/
namespace TreeThree.SafeMark
open NativeBranches (graft real Enters constructorLaw)
open FundingShapes
open EChain (tag)
open DGoal (Safe)
open DModel (Limited limitedTag limitedNode)
open EJ (Has into rootChild)
open SafePair (data represent)
open SafeGrowth (Low)
open Small (E)

def arms (n : Nat) (x : Bi) (i : Fin (n+1)) : Bi := if i = Fin.last n then x else tag 2

def frame (n : Nat) (x : Bi) := graft C (arms n x)

theorem frameArity (n : Nat) (x : Bi) :
    (StandardTree.branches (BinaryNative.top (real (frame n x)))).length = n+1 :=
  Capacity.graftLength C (arms n x)

theorem frameSize (n : Nat) (x : Bi) :
    (frame n x).nodes.length = x.nodes.length + 3*n + 1 := by
  rw [frame,GoucherSize.sizeGraft]
  rw [List.finRange,List.map_ofFn,List.ofFn_succ']
  simp only [Function.comp_def,arms,
    Fin.castSucc_ne_last,if_false,if_true,List.concat_eq_append,List.sum_append,
    List.ofFn_const,List.sum_replicate_nat,EChain.tagSize,List.sum_cons,List.sum_nil]
  omega

theorem frameLimited (n : Nat) {x : Bi} (h : Limited x) : Limited (frame n x) := by
  apply limitedNode
  intro i
  unfold arms
  split
  · exact h
  exact limitedTag (Nat.le_refl _)

theorem frameTag {n : Nat} (pos : 0 < n) (x : Bi) : Enters (tag 2) (frame n x) := by
  have e := rootChild (a:=arms n x) (Fin.castSucc (⟨0,pos⟩ : Fin n))
  rw [arms,if_neg (Fin.castSucc_ne_last _)] at e
  exact e

theorem insert (n : Nat) (x : Bi) : Enters x (frame n x) := by
  have e := rootChild (a:=arms n x) (Fin.last n)
  rw [arms,if_pos rfl] at e
  exact e

theorem cancel {n : Nat} {x y : Bi} (e : Enters (frame n x) (frame n y)) :
    Enters x y := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have hx := sub (Fin.last n)
    simp only [arms,if_true] at hx
    split at hx
    · exact hx
    next moved =>
      obtain ⟨j,eq⟩ := Finite.surjective_of_injective (f:=f) (fun {_ _} => inj _ _) (Fin.last n)
      have hj := sub j
      have ne : j ≠ Fin.last n := by rintro rfl; exact moved eq
      rw [eq,arms,if_neg ne,arms,if_pos rfl] at hj
      exact into hx hj
  · change Enters (frame n x) (arms n y i) at dive
    rw [arms] at dive
    split at dive
    · exact into (insert n x) dive
    next ne =>
      have pos : 0 < n := by omega
      have size := EChain.mono dive
      rw [frameSize,EChain.tagSize] at size
      omega

/-- Arity three, with two terminal markers and the original payload. -/
def M := frame 2

theorem arity (x : Bi) :
    (StandardTree.branches (BinaryNative.top (real (M x)))).length = 3 := frameArity 2 x

theorem size (x : Bi) : (M x).nodes.length = x.nodes.length + 7 := frameSize 2 x

theorem limited {x : Bi} (h : Limited x) : Limited (M x) := frameLimited 2 h

theorem contains (x : Bi) : Enters (tag 2) (M x) := frameTag (by decide : 0 < 2) x

theorem reflect {x y : Bi} (e : Enters (M x) (M y)) : Enters x y := cancel e

theorem markerHas (x : Bi) : Has (M x) := into (EJ.hasRoot _) (contains x)

theorem inside {A : Small.Bi} (a : Low A) : ¬ Enters (tag 2) (data A) := by
  intro e
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨g⟩ := (DModel.original a.1.1.1).2
  exact a.2 ⟨g.comp f⟩

theorem lift {X Y : Small.Bi} (x : Safe X) (y : Safe Y) (e : Enters (data X) (data Y)) :
    E X Y := by
  obtain ⟨f⟩ := (DModel.original x.1.1).1
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨k⟩ := (DModel.original y.1.1).2
  exact ⟨k.comp (g.comp f)⟩

theorem forkSize (x a : Bi) :
    (fork C x a).nodes.length = 1 + (x.nodes.length + a.nodes.length) := by
  rw [fork,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ]

theorem left (x a : Bi) : Enters x (fork C x a) :=
  rootChild (a:=fun i : Fin 2 => if i.val=0 then x else a) 0

theorem right (x a : Bi) : Enters a (fork C x a) :=
  rootChild (a:=fun i : Fin 2 => if i.val=0 then x else a) 1

theorem forkLimited {x a : Bi} (hx : Limited x) (ha : Limited a) : Limited (fork C x a) := by
  apply limitedNode
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact hx
  exact ha

/-- A root match compares both arms. Diving into the marker side
strictly increases its size and still compares the first payload. -/
theorem nativeOrder {x y a b : Bi} (free : ¬ Enters (tag 2) b)
    (e : Enters (fork C (M x) a) (fork C (M y) b)) :
    Enters x y ∧ (x.nodes.length = y.nodes.length → Enters a b) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have l := sub 0
    have r := sub 1
    have first : f 0 = 0 := by
      rcases EJPrelude.twoCases (f 0) with h|h
      · exact h
      rw [h] at l
      exact (free (into (contains x) l)).elim
    have next : f 1 = 1 := by
      rcases EJPrelude.twoCases (f 1) with h|h
      · have := inj _ _ (first.trans h.symm)
        contradiction
      exact h
    rw [first] at l
    rw [next] at r
    exact ⟨reflect l,fun _ => r⟩
  rcases EJPrelude.twoCases i with rfl|rfl
  · change Enters (fork C (M x) a) (M y) at dive
    refine ⟨reflect (into (left _ _) dive),?_⟩
    intro eq
    have h := EChain.mono dive
    rw [forkSize,size,size] at h
    omega
  exact (free (into (contains x) (into (left _ _) dive))).elim

noncomputable def box (X A : Small.Bi) : Small.Bi := real (fork C (M (data X)) (data A))

theorem fee {X A : Small.Bi} (x : Safe X) (a : Low A) :
    (box X A).n = X.n + A.n + 8 := by
  change (fork C (M (data X)) (data A)).nodes.length = _
  rw [forkSize,size,data,data,DModel.size x.1.1,DModel.size a.1.1.1]
  omega

theorem good {X A : Small.Bi} (x : Safe X) (a : Low A) : Safe (box X A) :=
  DModel.safe (into (markerHas _) (left _ _))
    (forkLimited (limited (represent x).2) (represent a.1).2)

theorem order {X Y A B : Small.Bi} (x : Safe X) (y : Safe Y) (a : Low A) (b : Low B)
    (e : E (box X A) (box Y B)) : E X Y ∧ (X=Y → E A B) := by
  obtain ⟨l,r⟩ := nativeOrder (x:=data X) (y:=data Y) (a:=data A) (inside b)
    ((NativeBranches.exact ..).mpr e)
  exact ⟨lift x y l,fun eq => lift a.1 b.1 (r (by rw [eq]))⟩

#print axioms reflect
#print axioms fee
#print axioms good
#print axioms order
end TreeThree.SafeMark
