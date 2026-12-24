import TreeThree.OpeningSixCover

/-! The minimum first loss at cost t+1 for the Three block,
including its actual allowance. -/
noncomputable section
namespace TreeThree.OpeningSix
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}
open SecondLift (Ext)
open RayShape (bush tip node up chain)
open Second (Top putCancel)
variable {T : Tree 1} {n : Nat}

theorem upper {a d : Nat} (h : 2 ≤ a) (g : 2 ≤ d) :
    ∃ F, Front (stars a d) F ∧ F.card ≤ 6 := by
  let z := stars a d
  have pz := starsThree h g
  obtain ⟨f,sf,hf⟩ := star a h
  obtain ⟨u,su,hu⟩ := star d g
  let key : Fin 3 ⊕ Fin 3 → Set Trio :=
    Sum.elim (fun i => shape (put z 0 (f i))) (fun j => shape (put z 2 (u j)))
  have r : Rule Three 9 := .inr ⟨rfl,rfl⟩
  refine ⟨Finset.univ.image key,?_,Finset.card_image_le.trans (by simp)⟩
  intro v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    cases i with
    | inl i => exact ⟨_,SecondLift.liftAt r pz (pz 0) (sf i).2 (sf i).1,rfl⟩
    | inr i => exact ⟨_,SecondLift.liftAt r pz (pz 2) (su i).2 (su i).1,rfl⟩
  rintro ⟨w,⟨_,e,c⟩,rfl⟩
  obtain ⟨i,B,b,q⟩ := oneSlot e c
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · obtain ⟨k,m⟩ := hf B b
    exact ⟨.inl k,Finset.mem_univ _,(change (z:=z) (i:=0) (sf k) b m).trans q⟩
  · obtain ⟨k,m⟩ := hf B b
    exact ⟨.inl k,Finset.mem_univ _,(swap _).trans
      ((change (z:=z) (i:=1) (sf k) b m).trans q)⟩
  obtain ⟨k,m⟩ := hu B b
  exact ⟨.inr k,Finset.mem_univ _,(change (z:=z) (i:=2) (su k) b m).trans q⟩

theorem sharp (big : 10 ≤ t) (res : t % 3 ≠ 0) :
    (∀ z F, Three z → cost z = t → Front z F → 6 ≤ F.card) ∧
    (∃ z F, Three z ∧ cost z = t ∧ Front z F ∧ F.card = 6) := by
  refine ⟨fun z _ p e => lower p (by rw [e]; exact res),?_⟩
  obtain ⟨a,d,h,g,sz⟩ : ∃ a d, 2 ≤ a ∧ 2 ≤ d ∧ 3+2*a+d = t := by
    by_cases r : t % 3 = 1
    · exact ⟨t/3-1,t/3,by omega,by omega,by omega⟩
    exact ⟨t/3,t/3-1,by omega,by omega,by omega⟩
  have eq := starsCost.trans sz
  obtain ⟨F,c,l⟩ := upper h g
  have p := starsThree h g
  exact ⟨_,_,p,eq,c,le_antisymm l (lower p (by rw [eq];exact res) c)⟩

theorem actual :
    (∀ z F, Three z → cost z = Trio.initial → Front z F → 6 ≤ F.card) ∧
    (∃ z F, Three z ∧ cost z = Trio.initial ∧ Front z F ∧ F.card = 6) :=
  sharp (by decide) (by decide)

#print axioms upper
#print axioms sharp
#print axioms actual
end TreeThree.OpeningSix
end
