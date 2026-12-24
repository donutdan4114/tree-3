import TreeThree.QuadPhaseLength

/-! No labels or markers are needed for the phase of width three.
A move is three ordinary one-colour trees. Embedding allows a
permutation of the components. -/
namespace TreeThree.QuadPhase
open TreeResearch NativeBranches FundingShapes EJ
open MarkedNext (SameTree)
open T5 (frame arms pair high)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Quad Triple Target)
open Shift (Payload)
open Small (E)

variable {w X Y Z A D : Bi} {T U V : Small.Bi} {a b c : Fin 3 → Bi}
  {t k n : Nat} {xs : List Small.Bi}

open GlobalExchange (peak peakSpec)
open NativeAddresses (present isomorphism)
open MultiOrder (mono flat monoOrder flatOrder)

abbrev Trio := Fin 3 → TreeResearch.Tree 1
def cost (x : Trio) := (x 0).n + (x 1).n + (x 2).n
def Match (x y : Trio) := ∃ f : Fin 3 → Fin 3, Function.Injective f ∧
  ∀ i, Nonempty (TreeResearch.Embedding (x i) (y (f i)))
def Play := Legal Match cost

noncomputable def place (x : Trio) (i : Fin 3) :=
  present (mono (1 : Fin 2) (x i))

noncomputable def erase (a : Fin 3 → Bi) : Trio := fun i => flat (real (a i))

theorem placePlain (x : Trio) : Plain (place x) :=
  fun _ => WidePure.only (fun _ => rfl)

theorem placeSize (x : Trio) : total (place x) = cost x := by
  simp only [total,place,NativeAddresses.size]
  rfl

theorem eraseSize (a : Fin 3 → Bi) : cost (erase a) = total a := rfl

theorem placeOrder {x y : Trio} (h : Fits (place x) (place y)) : Match x y := by
  obtain ⟨f,inj,sub⟩ := h
  refine ⟨f,inj,fun i => (monoOrder (1 : Fin 2) _ _).mp ?_⟩
  obtain ⟨u,_,_⟩ := isomorphism (mono (1 : Fin 2) (x i))
  obtain ⟨_,v,_⟩ := isomorphism (mono (1 : Fin 2) (y (f i)))
  obtain ⟨e⟩ := (NativeBranches.exact ..).mp (sub i)
  exact ⟨v.comp (e.comp u)⟩

theorem eraseOrder (p : Plain a) (q : Plain b) (h : Match (erase a) (erase b)) :
    Fits a b := by
  obtain ⟨f,inj,sub⟩ := h
  exact ⟨f,inj,fun i => (NativeBranches.exact ..).mpr
    (flatOrder (plainOnly (p i)) (plainOnly (q (f i))) (sub i))⟩

noncomputable def code (w : Bi) (x : Trio) := real (root w (place x))

theorem packTriple (s : Payload w) {ys : List Trio} (ok : Play t ys) :
    TreeLegal (t+5) (ys.map (code w)) ∧ ∀ T ∈ ys.map (code w), Triple w T := by
  refine ⟨?_,?_⟩
  · induction ys generalizing t with
    | nil => trivial
    | cons x ys ih =>
      refine ⟨?_,?_,ih ok.2.2⟩
      · change (root w (place x)).nodes.length ≤ _
        rw [rootSize s,placeSize]
        have := ok.1
        omega
      intro U m e
      obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
      exact ok.2.1 y k (placeOrder (matchRoot s (placePlain y) e))
  intro T m
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  exact triple w (placePlain x)

theorem unpackTriple (s : Payload w) (ok : TreeLegal (t+5) xs)
    (all : ∀ T ∈ xs, Triple w T) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧
      ∀ x ∈ ys, ∃ T ∈ xs, ∃ a, x = erase a ∧ Plain a ∧ SameTree (root w a) T := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨a,p,eq⟩ := all T (.head _)
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨erase a::ys,⟨?_,?_,leg⟩,by simp only [List.length_cons,len],?_⟩
    · have le : (root w a).nodes.length ≤ t+5 := eq.size.le.trans ok.1
      rw [rootSize s] at le
      rw [eraseSize]
      omega
    · intro x m cmp
      obtain ⟨U,k,b,rfl,q,e⟩ := each x m
      have h := (NativeBranches.exact ..).mp (frameEnter (eraseOrder p q cmp) (unary B w))
      exact ok.2.1 U k (ProfileTrees.law.trans eq.2 (ProfileTrees.law.trans h e.1))
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,a,rfl,p,eq⟩
    obtain ⟨U,k,b,h,q,e⟩ := each x m
    exact ⟨U,.tail _ k,b,h,q,e⟩

def Maximum (t n : Nat) :=
  (∃ ys, Play t ys ∧ ys.length = n) ∧ ∀ ys, Play t ys → ys.length ≤ n

theorem tripleMaximum (s : Payload w) (t : Nat) : Maximum t (peak (t+5) (Triple w)) := by
  constructor
  · obtain ⟨xs,ok,all,len⟩ := (peakSpec (t+5) (Triple w)).1
    obtain ⟨ys,leg,k,_⟩ := unpackTriple s ok all
    exact ⟨ys,leg,k.trans len⟩
  intro ys ok
  obtain ⟨leg,all⟩ := packTriple s ok
  have := (peakSpec (t+5) (Triple w)).2 _ leg all
  rwa [List.length_map] at this

theorem attained (t : Nat) : ∃ n, Maximum t n :=
  ⟨_,tripleMaximum (w:=DPrelude.green 2) (.inl rfl) t⟩

noncomputable def triples (t : Nat) := (attained t).choose

theorem spec (t : Nat) : Maximum t (triples t) := (attained t).choose_spec

theorem lengthTriple (s : Payload w) (t : Nat) :
    peak (t+5) (Triple w) = triples t := by
  have m := tripleMaximum s t
  obtain ⟨xs,ok,h⟩ := m.1
  obtain ⟨ys,leg,k⟩ := (spec t).1
  exact Nat.le_antisymm (h ▸ (spec t).2 xs ok) (k ▸ m.2 ys leg)

theorem shifted (s : Payload w) (x : Nat) :
    peak (12+x) (Triple w) = triples (7+x) := by
  rw [show 12+x=7+x+5 by omega,lengthTriple s]

#print axioms lengthTriple
#print axioms shifted
end TreeThree.QuadPhase
