import TreeThree.EJCode

/-! In the first K case any mixed tree with a nontrivial zero star
has only one chain of ones. Every zero attached strictly above its
last one is a singleton. -/
namespace TreeThree.EKOne
open NativeBranches FundingShapes EJ
open EChain (star)
open Small (E hit)
open Opening (after)
open OpeningHC (E₀)

def P := OpeningFour.four .bent 1 1 0 0
def Large (x : Bi) := Enters (star 1) x
def Clean (x : Bi) := ¬ Enters (fork C (leaf C) (star 1)) x

theorem clean {T : Small.Bi} (ht : after hit E₀ T) (h : ¬ E P T) : Clean (before (plan T)) := by
  have fit : E P (real (fork C (leaf C) (star 1))) := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  obtain ⟨f⟩ := fit
  obtain ⟨g⟩ := (EJ.original ht).2
  intro cmp
  obtain ⟨k⟩ := (NativeBranches.exact ..).mp cmp
  exact h ⟨g.comp (k.comp f)⟩

theorem together {n : Nat} {a : Fin n → Bi} (ok : Clean (graft C a))
    {i j : Fin n} (g : Enters (leaf C) (a i)) (z : Large (a j)) : i=j := by
  by_contra ne
  apply ok
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,fun t => if t.val=0 then i else j,?_,?_⟩
  · intro r s
    rcases EJPrelude.twoCases r with rfl|rfl <;> rcases EJPrelude.twoCases s with rfl|rfl <;>
      simp [ne,Ne.symm ne]
  intro r
  rcases EJPrelude.twoCases r with rfl|rfl
  · exact g
  exact z

def Single (ks : List Nat) := ∀ i, ks.get i = 0

theorem narrow {m : Nat} {ks : List Nat} {xs : Fin m → Old}
    (ok : Clean (source (.node ks xs))) (big : Large (source (.node ks xs))) (i : Fin m) :
    (∀ j, i=j) ∧ Single ks ∧ Large (source (xs i)) ∧ Clean (source (xs i)) := by
  rw [source] at ok big
  let a := join (fun j => source (xs j)) (stars ks)
  have one (j : Fin m) : Enters (leaf C) (a (j.castAdd _)) := by
    unfold a; rw [join_left]
    exact here _
  rcases (constructorLaw ..).mp big with ⟨bad,_⟩|⟨j,z⟩
  · contradiction
  have eq (r : Fin m) := together (a:=a) ok (one r) z
  have blue : Large (a (i.castAdd _)) := by rw [eq i]; exact z
  refine ⟨fun r => Fin.castAdd_injective _ _ ((eq i).trans (eq r).symm),?_,?_,?_⟩
  · intro k
    by_contra ne
    have top : Large (a (Fin.natAdd m k)) := by
      unfold a
      rw [join_right]
      exact EChain.starMono (Nat.pos_of_ne_zero ne)
    have wrong := congrArg Fin.val (together ok (one i) top)
    simp only [Fin.coe_castAdd,Fin.coe_natAdd] at wrong
    omega
  · unfold a at blue
    rwa [join_left] at blue
  have e := rootChild (a:=a) (i.castAdd ks.length)
  unfold a at e
  rw [join_left] at e
  exact fun h => ok (into h e)

inductive Chain where
  | stop (ks : List Nat)
  | more (ks : List Nat) (h : Single ks) (s : Chain)

def stopTree (ks : List Nat) := graft C (join (m:=0) Fin.elim0 (stars ks))
def stepTree (ks : List Nat) (t : Bi) := graft C (join (fun _ : Fin 1 => t) (stars ks))

def read : Chain → Bi
  | .stop ks => stopTree ks
  | .more ks _ s => stepTree ks (read s)

theorem shape {x : Old} (ok : Clean (source x)) (big : Large (source x)) :
    ∃ s : Chain, read s = source x := by
  induction x with
  | @node m ks xs ih =>
    cases m with
    | zero =>
      refine ⟨.stop ks,?_⟩
      rw [read,stopTree,source]
      have eq : (fun i => source (xs i)) = Fin.elim0 := funext fun i => i.elim0
      rw [eq]
    | succ n =>
      obtain ⟨uniq,unit,z,c⟩ := narrow ok big 0
      have zero : n = 0 := by
        have eq := congrArg Fin.val (uniq (Fin.last n))
        simpa using eq.symm
      subst n
      obtain ⟨s,recov⟩ := ih 0 c z
      refine ⟨.more ks unit s,?_⟩
      rw [read,stepTree,recov,source]
      have eq : (fun i => source (xs i)) = (fun _ : Fin 1 => source (xs 0)) :=
        funext fun i => by rw [uniq i]
      rw [eq]

end TreeThree.EKOne
