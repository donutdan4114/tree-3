import TreeThree.GuardWave

/-! The original split opening, with a fresh choice of one-colour input
at every short-arm setting. No unused turns from the previous setting
need to be discarded. -/
namespace TreeThree.Guard
open TreeResearch GlobalExchange GoucherRuns
open MarkerGrowth (iterate)
open Spine (splitSlot)

noncomputable def rise (x : Nat) := x+1+weak x
noncomputable def q := iterate rise 8 0
noncomputable def L := weak q
noncomputable def K := (L-6)/2
noncomputable def prior := AfterBand.count + weak AfterBand.count
noncomputable def seed := prior + L

private theorem renew (b x t : Nat) (fit : 5+(b+1)+x ≤ t) :
    ∃ xs, TreeLegal t xs ∧
      6+iterate rise b x+weak (iterate rise b x) ≤ t+xs.length ∧
      ∀ T∈xs, ∃ j, 0 < j ∧ j ≤ b+1 ∧ Has splitSlot 0 j T := by
  induction b generalizing x t with
  | zero =>
    obtain ⟨xs,ok,len,form⟩ := block splitSlot 0 1 t x (by omega) (by
      change 4+2*0+1+x+1 ≤ t; omega)
    refine ⟨xs,ok,?_,fun _ h => ⟨1,by omega,by omega,form _ h⟩⟩
    rw [iterate]; omega
  | succ b ih =>
    obtain ⟨xs,ok,len,form⟩ := block splitSlot 0 (b+2) t x (by omega) (by
      change 4+2*0+(b+2)+x+1 ≤ t; omega)
    obtain ⟨ys,good,long,after⟩ := ih (rise x) (t+xs.length) (by unfold rise; omega)
    have full := DecimalExchange.join ok good (by
      intro T ht U hu e
      obtain ⟨j,_,le,y⟩ := after _ hu
      have := booked (by omega) (form T ht) y e
      omega)
    refine ⟨_,full,by rw [List.length_append,iterate]; omega,?_⟩
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact ⟨b+2,by omega,by omega,form T h⟩
    · obtain ⟨j,pos,le,y⟩ := after T h
      exact ⟨j,pos,by omega,y⟩

theorem opening :
    ∃ xs, TreeLegal 8 xs ∧ 6+q+L ≤ 8+xs.length ∧
      ∀ T∈xs, ∃ a b, 0 < a+b ∧ Has splitSlot a b T := by
  have hz : splitSlot.extra=4 := rfl
  obtain ⟨us,uok,ul,uf⟩ := block splitSlot 1 1 8 0 (by decide) (by omega)
  have one := weakGrow 0
  obtain ⟨vs,vok,vl,vf⟩ := block splitSlot 1 0 (8+us.length) 2 (by decide) (by omega)
  have boost := Spine.five
  obtain ⟨xs,xok,xl,xf⟩ := renew 8 0 (8+us.length+vs.length) (by omega)
  change 6+q+L ≤ _ at xl
  have middle := DecimalExchange.join vok xok (by
    intro T ht U hu e
    obtain ⟨b,_,_,hb⟩ := xf U hu
    have := booked (by decide) (vf T ht) hb e
    omega)
  have full := DecimalExchange.join uok middle (by
    intro T ht U hu e
    rcases List.mem_append.mp hu with hv|hs
    · have := booked (by decide) (uf T ht) (vf U hv) e
      omega
    · obtain ⟨b,_,_,hb⟩ := xf U hs
      have := booked (by decide) (uf T ht) hb e
      omega)
  refine ⟨_,full,by simp only [List.length_append]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with hu|h
  · exact ⟨1,1,by decide,uf _ hu⟩
  rcases List.mem_append.mp h with hv|hs
  · exact ⟨1,0,by decide,vf _ hv⟩
  · obtain ⟨b,pos,_,hb⟩ := xf T hs
    exact ⟨0,b,by omega,hb⟩

private theorem lead (n x y : Nat) (h : x ≤ y) :
    iterate weak n x ≤ iterate rise n y := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    have g : weak x ≤ weak y := Spine.mono 0 h
    exact ih _ _ (g.trans (Nat.le_add_left _ _))

theorem roomQ : f 6 ≤ q := by
  have g := weakGrow 0
  have small : 2 ≤ rise 0 := by unfold rise; omega
  have five := Spine.five
  have le : weak 2 ≤ weak (rise 0) := Spine.mono 0 small
  have h : 7 ≤ rise (rise 0) := by unfold rise at *; omega
  exact lead 6 _ _ h

theorem roomL : f 7 ≤ L := by
  have last (n x : Nat) : iterate weak (n+1) x = weak (iterate weak n x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih _
  unfold f
  rw [last]
  exact Spine.mono 0 roomQ

theorem large : 54 ≤ f 6 ∧ f 6 ≤ q ∧ q < L ∧ 2 ≤ K ∧ 2*K+6 ≤ L := by
  have n := Band.startSize
  unfold Spine.N at n
  have h := roomQ
  have r : q < L := weakGrow _
  unfold K
  omega

#print axioms opening
#print axioms roomL
#print axioms large
end TreeThree.Guard
