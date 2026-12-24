import TreeThree.TrioCode

/-! After the first singleton, pack the mixed continuation into two places. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

theorem noLower {us : Fin n → Bi} (le : A.nodes.length ≤ D.nodes.length)
    (avoid : ∀ i, ¬ Enters D (us i)) (e : Enters (high D) (frame A us)) : False := by
  obtain ⟨i,h⟩ := Twin.below e
  cases i using Fin.cases with
  | zero =>
    have l : (unary C D).nodes.length ≤ A.nodes.length := EChain.mono h
    rw [T5.unarySize] at l
    omega
  | succ i => exact avoid i (into (SevenArms.up _) h)

theorem frameFlip {us vs : Fin n → Bi} (avoid : ∀ i, ¬ Enters D (vs i))
    (e : Enters D A) (f : Enters (frame A us) (frame D vs)) : Fits us vs := by
  have fit : Fits (arms D us) (arms A us) :=
    Eleven.Pack.put e ⟨id,Function.injective_id,fun _ => EChain.self _⟩
  obtain ⟨g,inj,sub⟩ := fit
  have h : Enters (frame D us) (frame A us) :=
    (constructorLaw ..).mpr (.inl ⟨rfl,g,fun _ _ q => inj q,sub⟩)
  exact Eleven.Pack.frameOrder avoid (into h f)

theorem tooMany {us : Fin 3 → Bi} {vs : Fin 2 → Bi}
    (le : A.nodes.length ≤ D.nodes.length) (avoid : ∀ i, ¬ Enters D (vs i))
    (e : Enters (frame D us) (frame A vs)) : False := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,_⟩|⟨i,d⟩
  · have lt := Fintype.card_le_of_injective f (fun {_ _} => inj _ _)
    simp at lt
  cases i using Fin.cases with
  | zero =>
    have h : (frame D us).nodes.length ≤ A.nodes.length := EChain.mono d
    rw [Eleven.Pack.frameSize] at h
    omega
  | succ i => exact avoid i (into (MixedOrder.main _) d)

inductive Row (A D : Bi) where
  | left (u : Fin 3 → Bi) (p : Plain u) (miss : ∀ i, ¬ Enters A (u i))
  | right (u : Fin 3 → Bi) (p : Plain u) (miss : ∀ i, ¬ Enters D (u i))
  | both (X : Bi) (v : Fin 2 → Bi) (x : ¬Has X) (p : ∀ i, ¬Has (v i))
      (a : Enters A X) (d : Enters D X)
      (ma : ∀ i, ¬ Enters A (v i)) (md : ∀ i, ¬ Enters D (v i))

def Row.old : Row A D → Fin 3 → Bi
  | .left u _ _ | .right u _ _ => u
  | .both X v .. => arms X v

def Row.out : Row A D → Fin 3 → Bi
  | .left u _ _ => low (high D) (frame A u)
  | .right u _ _ => low (high A) (frame D u)
  | .both X v .. => low (raise3 X) (frame A v)

theorem Row.plain (c : ¬Has A) (d : ¬Has D) (x : Row A D) : Plain x.out := by
  cases x with
  | left u p => exact lowPlain (highGreen d) (Eleven.Pack.noBlue c p)
  | right u p => exact lowPlain (highGreen c) (Eleven.Pack.noBlue d p)
  | both X v h p => exact lowPlain (rc h) (Eleven.Pack.noBlue c p)

theorem Row.reflect (le : A.nodes.length ≤ D.nodes.length) {x y : Row A D}
    (h : Fits x.out y.out) : Fits x.old y.old := by
  cases x with
  | left u =>
    cases y with
    | left v _ m => exact Eleven.Pack.frameOrder m (strip h)
    | right v _ m =>
      rcases splitLow h with ⟨e,f⟩|⟨e,_⟩
      · exact frameFlip m (lowerTwo e) f
      exact (noPack m e).elim
    | both _ v _ _ _ _ ma md =>
      rcases splitLow h with ⟨_,f⟩|⟨e,_⟩
      · exact (tooMany le_rfl ma f).elim
      exact (noLower le md e).elim
  | right u =>
    cases y with
    | left v _ m =>
      rcases splitLow h with ⟨e,f⟩|⟨e,_⟩
      · exact frameFlip m (lowerTwo e) f
      exact (noPack m e).elim
    | right v _ m => exact Eleven.Pack.frameOrder m (strip h)
    | both _ v _ _ _ _ ma md =>
      rcases splitLow h with ⟨_,f⟩|⟨e,_⟩
      · exact (tooMany le md f).elim
      exact (noPack ma e).elim
  | both X u _ _ a d =>
    have ax := into (liftTwo a) (SevenArms.up _)
    have dx := into (liftTwo d) (SevenArms.up _)
    cases y with
    | left v _ m =>
      rcases splitLow h with ⟨e,_⟩|⟨e,_⟩
      · exact (noDown d e).elim
      exact (noPack m (into ax e)).elim
    | right v _ m =>
      rcases splitLow h with ⟨e,_⟩|⟨e,_⟩
      · exact (noDown a e).elim
      exact (noPack m (into dx e)).elim
    | both _ v _ _ _ _ ma =>
      rcases splitLow h with ⟨e,f⟩|⟨e,_⟩
      · exact Eleven.Pack.put (lowerThree e) (Eleven.Pack.frameOrder ma f)
      exact (noPack ma (into ax e)).elim

#print axioms Row.reflect

end TreeThree.Trio
