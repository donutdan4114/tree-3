import BarCoordinates

namespace BarShadow
open Finset MonomialShadow LexDegree BarCoordinates FourShadow
attribute [-instance] instDecidableEqFin

private theorem firstPrefix (s : Bars d) : (∀ j : Fin (d+3), j<s.a → j∈s.set) ↔ s.a.val=0 := by
  have ab := s.ab; have bc := s.bc
  constructor
  · intro h; by_contra! ne
    let z : Fin (d+3) := ⟨0,by omega⟩
    have zv : z.val=0 := rfl
    have := mem_set.mp (h z (by omega))
    omega
  · intro eq j lt; omega

private theorem secondPrefix (s : Bars d) : (∀ j : Fin (d+3), j<s.b → j∈s.set) ↔ s.b.val=1 := by
  have ab := s.ab; have bc := s.bc
  constructor
  · intro h; by_contra! ne
    let z : Fin (d+3) := ⟨0,by omega⟩
    let o : Fin (d+3) := ⟨1,by omega⟩
    have zv : z.val=0 := rfl; have ov : o.val=1 := rfl
    have m0 := mem_set.mp (h z (by omega))
    have m1 := mem_set.mp (h o (by omega))
    omega
  · intro eq j lt
    exact mem_set.mpr (Or.inl (Fin.ext (by omega)))

private theorem thirdPrefix (s : Bars d) : (∀ j : Fin (d+3), j<s.c → j∈s.set) ↔ s.c.val=2 := by
  have ab := s.ab; have bc := s.bc
  constructor
  · intro h; by_contra! ne
    let z : Fin (d+3) := ⟨0,by omega⟩
    let o : Fin (d+3) := ⟨1,by omega⟩
    let two : Fin (d+3) := ⟨2,by omega⟩
    have zv : z.val=0 := rfl; have ov : o.val=1 := rfl; have tv : two.val=2 := rfl
    have m0 := mem_set.mp (h z (by omega))
    have m1 := mem_set.mp (h o (by omega))
    have m2 := mem_set.mp (h two (by omega))
    omega
  · intro eq j lt; rw [mem_set]; omega

theorem initial_count (s : Bars d) : (initials s.set).card=
    (if s.a.val=0 then 1 else 0)+(if s.b.val=1 then 1 else 0)+(if s.c.val=2 then 1 else 0) := by
  classical
  have sub : initials s.set⊆s.set := fun _ hz => (mem_initials.mp hz).1
  have count : (initials s.set).card=∑ a∈s.set, if a∈initials s.set then 1 else 0 := by
    simp [Finset.sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
  rw [count]
  have pa : s.a∈initials s.set ↔ s.a.val=0 := by rw [mem_initials,firstPrefix]; simp [mem_set]
  have pb : s.b∈initials s.set ↔ s.b.val=1 := by rw [mem_initials,secondPrefix]; simp [mem_set]
  have pc : s.c∈initials s.set ↔ s.c.val=2 := by rw [mem_initials,thirdPrefix]; simp [mem_set]
  change (∑ i∈{s.a,s.b,s.c}, if i∈initials s.set then 1 else 0)=_
  rw [sum_insert (by simp [s.ab.ne,(s.ab.trans s.bc).ne]),sum_insert (by simp [s.bc.ne]),sum_singleton]
  simp only [pa,pb,pc,Nat.add_assoc]

private theorem fin4All (P : Fin 4 → Prop) : (∀ i,P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h _,h _,h _,h _⟩
  · rintro ⟨a,b,c,d⟩ i; rcases fin4 i with rfl|rfl|rfl|rfl <;> assumption

theorem ends_count (x : Exps 4) : (ends x).card=1+
    (if x 3=0 then 1 else 0)+(if x 3=0 ∧ x 2=0 then 1 else 0)+
    (if x 3=0 ∧ x 2=0 ∧ x 1=0 then 1 else 0) := by
  classical
  have univ4 : (univ : Finset (Fin 4))={0,1,2,3} := by
    ext i; simp only [mem_univ,mem_insert,mem_singleton,true_iff]; exact fin4 i
  have e (i : Fin 4) : i∈ends x ↔ ((i<0 → x 0=0) ∧ (i<1 → x 1=0) ∧
      (i<2 → x 2=0) ∧ (i<3 → x 3=0)) := mem_ends.trans (fin4All _)
  have count : (ends x).card=∑ i : Fin 4, if i∈ends x then 1 else 0 := by simp
  rw [count,univ4,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  by_cases c3 : x 3=0 <;> by_cases c2 : x 2=0 <;> by_cases c1 : x 1=0 <;>
    simp [e,c1,c2,c3]

theorem encoding_count (x : Exps 4) (h : degree x=d) :
    (ends x).card=1+(initials (encode x h).set).card := by
  rw [ends_count,initial_count]; simp only [encode]
  by_cases c3 : x 3=0 <;> by_cases c2 : x 2=0 <;> by_cases c1 : x 1=0 <;>
    (repeat' split) <;> omega

#print axioms encoding_count
end BarShadow
