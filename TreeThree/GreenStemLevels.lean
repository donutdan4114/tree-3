import TreeThree.SortedPairs

/-! Attaining the descending-stem construction. An entire sorted
pair history at fixed stem a raises the effective budget for stem a−1
from t to F(t). -/
namespace TreeThree.GreenStem
open TreeResearch Sorted

def atStem (a : Nat) (p : Pair) : Triple := (a,p)

theorem layer {t : Nat} {xs : List Pair} (a : Nat) (ok : Pairs t xs) :
    Play (a+t) (xs.map (atStem a)) := by
  constructor
  · induction xs generalizing t with
    | nil => trivial
    | cons p xs ih =>
      refine ⟨?_,?_,ih ⟨ok.1.2.2,fun _ m => ok.2 _ (.tail _ m)⟩⟩
      · have fit := ok.1.1
        change a+p.1+p.2 ≤ a+t
        unfold weight at fit
        omega
      intro y m e
      obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
      exact ok.1.2.1 q h e.2
  intro y m
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  exact ok.2 _ h

theorem levels (a t : Nat) :
    ∃ xs, Play (a+t) xs ∧ (∀ x∈xs, x.1 ≤ a) ∧ a+t+xs.length+1 = iter F (a+1) t := by
  induction a generalizing t with
  | zero =>
    obtain ⟨xs,ok,len⟩ := pairLower t
    refine ⟨_,layer 0 ok,?_,?_⟩
    · intro x m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact Nat.le_refl _
    rw [List.length_map,Nat.zero_add,len]
    rfl
  | succ a ih =>
    obtain ⟨xs,ok,len⟩ := pairLower t
    obtain ⟨ys,leg,lim,sz⟩ := ih (F t)
    let us := xs.map (atStem (a+1))
    have pre : Play (a+1+t) us := layer _ ok
    have eq : a+1+t+us.length = a+F t := by unfold us; rw [List.length_map]; omega
    have post : Play (a+1+t+us.length) ys := eq.symm ▸ leg
    have top (x : Triple) (m : x ∈ us) : x.1 = a+1 := by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      rfl
    refine ⟨us++ys,⟨DecimalExchange.join pre.1 post.1 ?_,?_⟩,?_,?_⟩
    · intro x h y k cmp
      exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq (top _ h).symm) (Nat.le_trans cmp.1 (lim _ k)))
    · intro x h
      exact (List.mem_append.mp h).elim (pre.2 x) (post.2 x)
    · intro x h
      exact (List.mem_append.mp h).elim (fun m => (Nat.le_of_eq (top x m)))
        (fun m => Nat.le.step (lim x m))
    rw [List.length_append,←Nat.add_assoc,eq,sz]
    rfl

theorem triples : ∃ xs, Play 3 xs ∧ xs.length = 422212465065976 := by
  obtain ⟨xs,ok,_,len⟩ := levels 3 0
  have number : iter F 4 0 = 422212465065980 := by decide +kernel
  rw [number] at len
  exact ⟨xs,ok,by omega⟩

#print axioms levels
#print axioms triples
end TreeThree.GreenStem
