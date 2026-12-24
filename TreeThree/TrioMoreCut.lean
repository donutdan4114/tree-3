import TreeThree.TrioFinal

/-! A family of minimal outsiders suffices to force an exchange.
Each has at most 14 vertices. Thirteen extra padding moves pay for
the fixed charge in the shared allowance. -/
namespace TreeThree.TrioMore
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)
open Trio

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

variable {L H : Small.Bi → Prop}

def Down (L : Small.Bi → Prop) (T : Small.Bi) := ∃ U, L U ∧ E T U

theorem ideal (L : Small.Bi → Prop) (T U : Small.Bi) (e : E T U)
    (h : Down L U) : Down L T := by
  obtain ⟨V,l,q⟩ := h
  exact ⟨V,l,ProfileTrees.law.trans e q⟩

theorem down (h : L T) : Down L T := ⟨T,h,ProfileTrees.law.refl _⟩

def Replay (j : Nat) (L : Small.Bi → Prop) (xs : List Small.Bi) :=
  ∃ ys, TreeLegal (j+(j-13)) ys ∧ ys.length = 13 + xs.length ∧ (∀ V ∈ ys, L V)

theorem charge {S : Type} (s : Payload w) (big : 31 ≤ j)
    (old out : S → Bi) (pad : Nat → Bi)
    (price : ∀ i, (out i).nodes.length ≤ (old i).nodes.length+(j-1))
    (reflect : ∀ i l, Enters (out i) (out l) → Enters (old i) (old l))
    (cost : ∀ i, (pad i).nodes.length = k+i) (fit : k ≤ j+6)
    (miss : ∀ i l, ¬ E (real (pad i)) (real (out l)))
    (valid : ∀ i, L (real (out i))) (warm : ∀ i, L (real (pad i)))
    (ok : TreeLegal (j+1) xs) (all : ∀ U ∈ xs, ∃ i, SameTree (old i) U) :
    Replay j L xs := by
  obtain ⟨ys,leg,len,each⟩ := Tenth.run s old out price reflect ok all
  obtain ⟨us,pre,m,p⟩ := pads pad cost (j:=j+(j-13)) (n:=13) (by omega)
  have run := DecimalExchange.join pre (relax leg (by omega : j+1+(j-1) ≤ j+(j-13)+us.length)) (by
    intro V v U u
    obtain ⟨i,_,rfl⟩ := p _ v
    obtain ⟨l,rfl⟩ := each _ u
    exact miss i l)
  refine ⟨_,run,by rw [List.length_append,m,len],?_⟩
  intro V v
  rcases List.mem_append.mp v with a|a
  · obtain ⟨i,_,rfl⟩ := p _ a
    exact warm i
  obtain ⟨l,rfl⟩ := each _ a
  exact valid l

def SmallBase (n : Nat) (H L : Small.Bi → Prop) :=
  ∀ T, H T → ¬ Down L T →
    ∃ P : Small.Bi, P.n = n ∧ E P T ∧ ¬ Down L P ∧
      ∀ U, E P U → E U T → H U

theorem split (big : 31 ≤ t) (perm : ∀ U, L U → H U)
    (base : SmallBase n H L) (bound : n ≤ 14) (closed : ∀ T, H T → Down L T → L T)
    (replay : ∀ {T j ys}, 31 ≤ j → L T → TreeLegal j (T::ys) →
      (∀ U ∈ ys, H U) → Replay j L ys)
    (ext : Phase.Extends L) (opt : Best t H xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (Outside H (Down L)) pre ∧
      Best (t+pre.length) L tail := by
  have eq : Inside H (Down L) = L := by
    funext T
    exact propext ⟨fun h => closed T h.1 h.2, fun h => ⟨perm T h,down h⟩⟩
  have aff : Affordable t H (Down L) := by
    intro pre y rest play all len before small x mem later
    by_contra! large
    let j := t + pre.length
    have lo : 31 ≤ j := by omega
    obtain ⟨front,post,cross⟩ := splitLegal play
    have p := all x (List.mem_append_right _ (.tail _ mem))
    obtain ⟨P,cheap,⟨e⟩,high,keep⟩ := base x p later
    obtain ⟨us,ok,n,each⟩ := MarkedPruning.reserve e j (by omega) large.le
    obtain ⟨ys,leg,size,valid⟩ := replay lo (closed y (all _ (List.mem_append_right _
      (.head _))) small) post (fun U m => all _ (List.mem_append_right _ (.tail _ m)))
    have joined := DecimalExchange.join ok (relax leg (by omega : j+(j-13) ≤ j+us.length)) (by
      intro U a V b hit
      exact high (ideal L _ _ (each U a).2.1 (ideal L _ _ hit (down (valid V b)))))
    have game := DecimalExchange.join front joined (by
      intro U a V b hit
      rcases List.mem_append.mp b with k|k
      · exact cross U a x (.tail _ mem) (ProfileTrees.law.trans hit (each V k).2.2)
      exact before U a (ideal L _ _ hit (down (valid V k))))
    have cap := (peakSpec t H).2 _ game (by
      intro V b
      rcases List.mem_append.mp b with f|f
      · exact all V (List.mem_append_left _ f)
      rcases List.mem_append.mp f with k|k
      · exact keep _ (each V k).2.1 (each V k).2.2
      exact perm _ (valid _ k))
    simp only [List.length_append,List.length_cons] at cap len
    omega
  obtain ⟨pre,tail,e,p,q⟩ := Phase.cut (ideal L) aff rfl eq ext opt
  exact ⟨pre,tail,e,p,by rwa [p.2.2]⟩

theorem pruneThree (clear : ¬ Has X) (sz : 3 ≤ X.nodes.length) :
    ∃ A, ¬Has A ∧ A.nodes.length = 3 ∧ Enters A X := by
  rcases NineCover.greenThree clear sz with h|h
  · exact ⟨DPrelude.green 2,(show Payload (DPrelude.green 2) from .inl rfl).clear,rfl,h⟩
  exact ⟨T5.forkTop,(show Payload T5.forkTop from .inr rfl).clear,rfl,h⟩

abbrev edge := unary C (leaf C)

theorem idTree (X : Bi) : SameTree X (real X) :=
  ⟨(NativeBranches.exact ..).mp (EChain.self _),(NativeBranches.exact ..).mp (EChain.self _)⟩

theorem cmp (w : Bi) (h : Fits a b) : E (real (root w a)) (real (root w b)) :=
  (NativeBranches.exact ..).mp (frameEnter h _)

#print axioms split

end TreeThree.TrioMore
