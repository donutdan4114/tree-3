import TreeThree.OpeningADStart

/-! Pay for three copies of each turn by first exhausting a fixed
sequence of centres. Their signatures exclude all later codes. -/
namespace TreeThree.OpeningAD
open TreeResearch GlobalExchange Small Opening OpeningMark
open NativeBranches (real Enters)
open OpeningHC (D)

/-- Single-centre test. The two counts listed in each row are the
numbers of long and short markers, respectively. -/
def signals : List Centre :=
  [⟨0,7,[],by decide⟩,
   ⟨2,4,[],by decide⟩,⟨1,5,[],by decide⟩,⟨0,6,[],by decide⟩,
   ⟨5,0,[],by decide⟩,⟨4,1,[],by decide⟩,⟨3,2,[],by decide⟩,
   ⟨2,3,[],by decide⟩,⟨1,4,[],by decide⟩,⟨0,5,[],by decide⟩,
   ⟨4,0,[],by decide⟩,⟨3,1,[],by decide⟩,⟨2,2,[],by decide⟩,
   ⟨1,3,[],by decide⟩,⟨0,4,[],by decide⟩,
   ⟨3,0,[],by decide⟩,⟨2,1,[],by decide⟩,⟨1,2,[],by decide⟩]

private def check : Nat → List Centre → Bool
  | _, [] => true
  | n, s::ss =>
    decide (s.xs.length = 0) && decide (2+2*s.a+s.b ≤ n) &&
      decide (3 < s.k ∨ (3 = s.k ∧ 0 < s.a)) &&
      ss.all (fun t => decide (t.k < s.k ∨ t.a < s.a)) && check (n+1) ss

noncomputable def signal (s : Centre) := real (frame [s])

theorem mustMatch {s : Centre} {L : List Centre}
    (cmp : E (signal s) (real (frame L))) : ∃ t ∈ L, Fits s t := by
  obtain ⟨f,_,hit⟩ := frameFits (L:=[s]) (M:=L) (by simp)
    ((NativeBranches.exact ..).mpr cmp)
  exact ⟨_,L.get_mem (f ⟨0,by simp⟩),hit ⟨0,by simp⟩⟩

private theorem legal {n : Nat} {ss : List Centre} (ok : check n ss = true) :
    TreeLegal n (ss.map signal) ∧ ∀ s ∈ ss, ¬ Typical s := by
  induction ss generalizing n with
  | nil => exact ⟨trivial,by simp⟩
  | cons s ss ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨empty,fee⟩,big⟩,none⟩,tail⟩ := ok
    obtain ⟨later,excluded⟩ := ih tail
    refine ⟨⟨?_,?_,later⟩,?_⟩
    · change (frame [s]).nodes.length ≤ n
      rw [frameSize]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,centreSize,
        List.eq_nil_of_length_eq_zero empty]
      omega
    · intro T ht cmp
      obtain ⟨t,h,rfl⟩ := List.mem_map.mp ht
      obtain ⟨u,mem,less⟩ := mustMatch (L:=[t]) cmp
      rw [List.mem_singleton] at mem
      subst u
      have := none t h
      unfold Fits at less
      omega
    · intro t h
      rcases List.mem_cons.mp h with rfl|ht
      · unfold Typical
        omega
      exact excluded t ht

private theorem verified :
    TreeLegal 9 (signals.map signal) ∧ ∀ s ∈ signals, ¬ Typical s :=
  legal (by decide +kernel)

noncomputable def front := (start.map real) ++ (signals.map signal)

theorem frontSize : front.length = 23 := by
  rw [front,List.length_append,List.length_map,List.length_map]
  rfl

theorem safe {d : Nat} {T U : Bi} (h : U ∈ front) : ¬ E U (code d T) := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have mem : u ∈ GoucherShape.pre := List.mem_of_mem_drop hu
    intro e
    exact noPattern mem _ ((NativeBranches.exact ..).mpr e)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  intro e
  obtain ⟨t,ht,cmp⟩ := mustMatch e
  have cap := typical ht
  apply verified.2 s hs
  unfold Fits at cmp
  unfold Typical at *
  omega

theorem frontLegal : TreeLegal 4 front ∧ ∀ T ∈ front, after hit D T := by
  refine ⟨DecimalExchange.join startLegal.1 ?_ ?_,?_⟩
  · rw [List.length_map, show start.length=5 from rfl]
    exact verified.1
  · intro S hs T ht cmp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
    have mem : u ∈ GoucherShape.pre := List.mem_of_mem_drop hu
    exact noPattern mem [s] ((NativeBranches.exact ..).mpr cmp)
  · intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact startLegal.2 _ h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    exact accepts [s] (by simp)

noncomputable def copies (T : Bi) := [code 4 T,code 3 T,code 2 T]

private theorem threeCodes {T S : Bi} (h : S ∈ copies T) : ∃ d ≤ 4, S = code d T := by
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩

private theorem block {t : Nat} {T : Bi} (sz : T.n ≤ t) :
    TreeLegal (3*t+15) (copies T) := by
  have a := budget T 4 (by decide)
  have b := budget T 3 (by decide)
  have c := budget T 2 (by decide)
  refine ⟨by omega,?_,by omega,?_,
    by omega,by simp,trivial⟩
  · intro U hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact decrease (by decide)
    exact decrease (by decide)
  · intro U hu
    rw [List.mem_singleton] at hu
    subst U
    exact decrease (by decide)

theorem replay {t : Nat} {xs : List Bi} (ok : TreeLegal t xs)
    (all : ∀ T ∈ xs, after hit A T) : TreeLegal (3*t+15) (xs.flatMap copies) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    rw [List.flatMap_cons]
    refine DecimalExchange.join (block ok.1) ?_ ?_
    · rw [show (copies T).length=3 from rfl,show 3*t+15+3=3*(t+1)+15 by omega]
      exact ih ok.2.2 (fun S h => all S (.tail _ h))
    · intro U hu V hv e
      obtain ⟨d,_,rfl⟩ := threeCodes hu
      obtain ⟨S,hS,hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨k,_,rfl⟩ := threeCodes hv
      exact ok.2.1 S hS (reflection (all T (.head _)) (all _ (.tail _ hS)) e)

/-- Opening D has a suffix at least three times as long as that of A,
plus the twenty-three turns needed for the construction. -/
theorem transfer : 23 + 3 * score hit A ≤ score hit D := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after hit A)).1
  have h : TreeLegal (4+front.length) (xs.flatMap copies) := by
    rw [frontSize]
    exact replay ok all
  have legal := DecimalExchange.join frontLegal.1 h (by
    intro S hs T ht
    obtain ⟨U,_,hu⟩ := List.mem_flatMap.mp ht
    obtain ⟨_,_,rfl⟩ := threeCodes hu
    exact safe hs)
  have cap := (peakSpec 4 (after hit D)).2 _ legal (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact frontLegal.2 T h
    obtain ⟨U,_,hu⟩ := List.mem_flatMap.mp h
    obtain ⟨d,_,rfl⟩ := threeCodes hu
    exact accepts _ (positiveSlots _ _))
  rw [List.length_append,frontSize,List.length_flatMap] at cap
  have total : (xs.map (fun T => (copies T).length)).sum = 3*xs.length := by
    change (xs.map (fun _ => 3)).sum = _
    rw [List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  change 23 + (xs.map (fun T => (copies T).length)).sum ≤ _ at cap
  rw [total,len] at cap
  exact cap

#print axioms frontLegal
#print axioms replay
#print axioms transfer
end TreeThree.OpeningAD
