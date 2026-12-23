import TreeThree.BoostNextPlay

/-! A single fixed tree missing at all finite levels lets the side
play use a different finite level at every move of the source. -/
namespace TreeThree.BoostNext
open NativeBranches (graft real Enters constructorLaw)
open FundingShapes
open EChain (tag)
open DGoal (Safe)
open EJ (into rootChild)
open SafePair (data represent)
open SafeMark (forkLimited forkSize left right lift)
open Small (E)

def mark (x : Bi) := fork C Q x
def pair (x y : Bi) := fork C (mark x) y

variable {X Y A B : Small.Bi} {x y a b : Bi}

theorem fixed : DModel.Limited Q :=
  DModel.limitedNode (fun _ => DModel.limitedNode
    (fun _ => DModel.limitedTag (Nat.le_refl 2)))

theorem tagCost : Q.nodes.length = 13 := rfl

theorem markSize (x : Bi) : (mark x).nodes.length = 14 + x.nodes.length := by
  rw [mark,forkSize,tagCost]
  omega

theorem unmark (cmp : Enters (mark x) (mark y)) : Enters x y := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have l := sub 0
    have r := sub 1
    rcases EJPrelude.twoCases (f 1) with h|h
    · rw [h] at r
      rcases EJPrelude.twoCases (f 0) with k|k
      · exact (by decide : (0:Fin 2) ≠ 1) (inj _ _ (k.trans h.symm)) |>.elim
      rw [k] at l
      exact into (show Enters x Q from r) l
    rw [h] at r
    exact r
  rcases EJPrelude.twoCases i with rfl|rfl
  · have eq : (mark x).nodes.length ≤ Q.nodes.length := EChain.mono dive
    rw [markSize,tagCost] at eq
    omega
  exact into (right _ _) dive

theorem extract (free : ¬ Enters Q b) (e : Enters (pair x a) (pair y b)) :
    Enters x y ∧ (x.nodes.length = y.nodes.length → Enters a b) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have l := sub 0
    have r := sub 1
    have first : f 0 = 0 := by
      rcases EJPrelude.twoCases (f 0) with h|h
      · exact h
      rw [h] at l
      exact (free (into (left _ x) l)).elim
    have next : f 1 = 1 := by
      rcases EJPrelude.twoCases (f 1) with h|h
      · have := inj _ _ (first.trans h.symm)
        contradiction
      exact h
    rw [first] at l
    rw [next] at r
    exact ⟨unmark l,fun _ => r⟩
  rcases EJPrelude.twoCases i with rfl|rfl
  · change Enters (fork C (mark x) a) (mark y) at dive
    refine ⟨unmark (into (left _ _) dive),?_⟩
    intro eq
    have le := EChain.mono dive
    rw [forkSize,markSize,markSize] at le
    omega
  exact (free (into (left Q x) (into (left _ a) dive))).elim

noncomputable def topBox (X A : Small.Bi) := real (pair (data X) (data A))

theorem topFee (hx : Safe X) (ha : Clear A) :
    (topBox X A).n = X.n + A.n + 15 := by
  change (fork C (mark (data X)) (data A)).nodes.length = _
  rw [forkSize,markSize,data,data,DModel.size hx.1.1,DModel.size ha.1.1.1]
  omega

theorem topGood (hx : Safe X) (ha : Clear A) : Safe (topBox X A) :=
  DModel.safe (into (represent ha.1).1 (right _ _))
    (forkLimited (forkLimited fixed (represent hx).2) (represent ha.1).2)

theorem topOrder (hx : Safe X) (hy : Safe Y) (ha : Clear A) (hb : Clear B)
    (e : E (topBox X A) (topBox Y B)) : E X Y ∧ (X=Y → E A B) := by
  obtain ⟨l,r⟩ := extract (x:=data X) (y:=data Y) (a:=data A) (noQ hb)
    ((NativeBranches.exact ..).mpr e)
  exact ⟨lift hx hy l,fun eq => lift ha.1 hb.1 (r (by rw [eq]))⟩

#print axioms unmark
#print axioms topOrder
end TreeThree.BoostNext
