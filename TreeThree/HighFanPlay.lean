import TreeThree.HighFanOrder

/-! Run one block for each descending leaf count. After zero leaves,
remove this frame altogether for one additional block. -/
namespace TreeThree.HighFan
open NativeBranches FundingShapes TreeResearch
open Band (Play)

def Heads (h k b : Nat) (T : Bi) := ∃ i≤b, ∃ S, Below h k S ∧ T=frame h k i S

variable {xs : List Bi} {h k b t n m d : Nat}

private theorem carry (b : Nat) (hist : Spine.Run t xs) (shape : ∀ T∈xs, Below h k T) :
    Spine.Run (t+fee h k b) (xs.map (frame h k b)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    have tail := ih hist.2.2 (fun S hs => shape S (List.mem_cons_of_mem _ hs))
    refine ⟨?_,?_,?_⟩
    · change (frame h k b T).nodes.length ≤ _
      rw [size]
      exact Nat.add_le_add_right hist.1 _
    · intro S hs cmp
      obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hs
      have e := reflect (shape T (by simp)) (shape U (List.mem_cons_of_mem _ hu)) cmp
      exact hist.2.1 U hu e.2
    · rwa [show t+1+fee h k b=t+fee h k b+1 by omega] at tail

def Front (h k b : Nat) (T : Bi) := ∃ S, Below h k S ∧ T=frame h k b S

theorem wrap (fit : fee h k b ≤ t) (p : Play (Below h k) (t-fee h k b) n) :
    Play (Front h k b) t n := by
  obtain ⟨xs,ok,len,shape⟩ := p
  have full := carry b ok shape
  rw [Nat.sub_add_cancel fit] at full
  refine ⟨_,full,by rwa [List.length_map],?_⟩
  intro S hs
  obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hs
  exact ⟨_,shape T ht,rfl⟩

theorem prepend (a : Play (Front h k (b+1)) t n) (r : Play (Heads h k b) (t+n) m) :
    Play (Heads h k (b+1)) t (n+m) := by
  apply Guard.joinPlay a r (fun s => ⟨_,Nat.le_refl _,s⟩)
  · rintro _ ⟨i,le,g⟩
    exact ⟨i,by omega,g⟩
  rintro _ _ ⟨_,x,rfl⟩ ⟨i,le,_,y,rfl⟩ cmp
  have := (reflect x y cmp).1
  omega

theorem release (a : Play (Heads h k b) t n) (r : Play (Below h k) (t+n) m) :
    Play (Below h (k+1)) t (n+m) := by
  apply Guard.joinPlay a r
  · rintro _ ⟨i,_,_,x,rfl⟩
    exact .step i (by omega) x
  · exact fun x => x.raise (by omega)
  rintro _ _ ⟨i,_,_,x,rfl⟩ y
  exact ban x.holds y (by omega)

theorem next (a : Play (Front h 0 b) t n) (r : Play (Below h 0) (t+n) m) :
    Play (Below (h+1) 0) t (n+m) := by
  apply Guard.joinPlay a r
  · rintro _ ⟨_,x,rfl⟩
    exact .step b (by omega) x
  · exact fun x => x.raise (by omega)
  rintro _ _ ⟨_,x,rfl⟩ y
  exact ban x.holds y (by omega)

#print axioms wrap
#print axioms release
end TreeThree.HighFan
