import TreeThree.FanFrame

/-! A marker cannot occupy too few high slots. Aligned frames have the same shape. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

variable {r a l t : Nat} {G : Fin r → Mono} {H B C Z : Mono}

theorem takeSlots {q : Fin l → Fin k} (inj : Function.Injective q)
    (al : t ≤ l) (miss : ¬ Enters C H)
    (hit : ∀ i : Fin l, i.val < t → Enters C (row k G H (q i))) :
    ∃ v : Fin t → Fin r, Function.Injective v ∧
      ∀ i, (v i).val = (q (Fin.castLE al i)).val := by
  let v (i : Fin t) : Fin r :=
    ⟨_,highSlot miss (hit (Fin.castLE al i) i.isLt)⟩
  refine ⟨v,?_,fun _ => rfl⟩
  intro i j e
  have eq : q (Fin.castLE al i) = q (Fin.castLE al j) :=
    Fin.ext (congrArg Fin.val e : (v i).val = (v j).val)
  exact Fin.ext (congrArg (@Fin.val l) (inj eq))

theorem frameSafe (ha : 1 ≤ a) (an : a ≤ n)
    (mode : Mode n a k r) (no : ¬ Enters C H)
    (good : ∀ i, ¬ Enters (bump n a C) (G i)) :
    ¬ Enters (bump n a C) (frame k G H) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,q,inj,u⟩ | ⟨i,u⟩
  · have sz := Fintype.card_le_of_injective q (fun _ _ => inj _ _)
    obtain ⟨v,vi,_⟩ := takeSlots (q:=q) (fun _ _ => inj _ _) an (G:=G) no
      (fun i lt => by simpa only [slots,if_pos lt] using u i)
    have rs := Fintype.card_le_of_injective v vi
    simp only [Fintype.card_fin] at sz rs
    unfold Mode at mode
    omega
  have lt := highSlot no (compose (bumpIn ha an) u)
  rw [rowIn lt] at u
  exact good _ u

variable {F : Fin t → Mono} {K : Mono}

theorem frameMatch (ha : 1 ≤ a) (an : a ≤ n) (x : Mode n a l t) (y : Mode n a k r)
    (first : ∀ i, Enters C (F i)) (miss : ¬ Enters C H) (large : 1 < K.nodes.length)
    {q : Fin l → Fin k} (inj : Function.Injective q)
    (hit : ∀ i, Enters (row l F K i) (row k G H (q i))) :
    l=k ∧ t=r ∧ (∃ v : Fin t → Fin r, Function.Injective v ∧
      ∀ i, Enters (F i) (G (v i))) ∧ (t<l → Enters K H) := by
  unfold Mode at x y
  have tl : t ≤ l := by omega
  obtain ⟨v,vi,eq⟩ := takeSlots (q:=q) inj tl (G:=G) miss (by
    intro i u
    have z := hit i
    rw [rowIn u] at z
    exact compose (first _) z)
  have rs := Fintype.card_le_of_injective v vi
  have sz := Fintype.card_le_of_injective q inj
  simp only [Fintype.card_fin] at rs sz
  have tr : t=r := by omega
  refine ⟨by omega,tr,⟨v,vi,?_⟩,?_⟩
  · intro i
    have e := hit (Fin.castLE tl i)
    have ok := (eq i).symm.trans_lt (v i).isLt
    rw [rowIn (show (Fin.castLE tl i).val < t from i.isLt),rowIn ok] at e
    have same : (⟨_,ok⟩ : Fin r) = v i := Fin.ext (eq i).symm
    rw [same] at e
    exact e
  intro lt
  let z : Fin l := ⟨t,lt⟩
  have e := hit z
  rw [rowEnd (show z.val = t from rfl)] at e
  have low : ¬ (q z).val < r := by
    intro u
    subst r
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective vi ⟨_,u⟩
    have e1 : q z = q (Fin.castLE tl i) :=
      Fin.ext ((congrArg Fin.val hi).symm.trans (eq i))
    have bad : t = i.val := congrArg Fin.val (inj e1)
    omega
  by_cases b : (q z).val = r
  · rwa [rowEnd b] at e
  rw [rowOut (by omega)] at e
  exact False.elim (Nat.not_le_of_gt large (embSize e))

#print axioms takeSlots
#print axioms frameSafe
#print axioms frameMatch
end TreeThree.FanCut
end
