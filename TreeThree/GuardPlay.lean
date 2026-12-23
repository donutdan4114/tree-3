import TreeThree.GuardSafe

/-! A play with one fixed tag is transported at the price of its
vertex overhead. Plays with strictly decreasing tags concatenate. -/
namespace TreeThree.Guard
open NativeBranches FundingShapes Band TreeResearch

def Tagged (p : Tag → Prop) (T : Bi) := ∃ u S, p u ∧ Code u S T

def Safe (T : Bi) := Tagged (fun _ => True) T ∨ Line T

variable {u : Tag} {S T : Bi} {P Q R : Tag → Prop} {A B D : Bi → Prop} {t n m : Nat}

private noncomputable def build (u : Tag) (S : Bi) : Bi := by
  classical
  exact if h : Line S then (total u h).choose else S

private theorem buildSpec (u : Tag) (h : Line S) : Code u S (build u S) := by
  rw [build,dif_pos h]
  exact (total u h).choose_spec

private theorem carry {xs : List Bi} (u : Tag) (hist : Spine.Run t xs)
    (form : ∀ T ∈ xs, Line T) : Spine.Run (t+u.fee) (xs.map (build u)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    have tail := ih hist.2.2 (fun S hs => form S (List.mem_cons_of_mem _ hs))
    have head := buildSpec u (form T (by simp))
    refine ⟨head.cost.trans (Nat.add_le_add_right hist.1 _),?_,?_⟩
    · intro S hs cmp
      obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hs
      have stop := head.compare (buildSpec u (form U (List.mem_cons_of_mem _ hu))) cmp
      exact hist.2.1 U hu (stop.2 rfl)
    · rwa [show t+1+u.fee=t+u.fee+1 by omega] at tail

theorem one (tag : P u) (fit : u.fee ≤ t) (play : Play Line (t-u.fee) n) :
    Play (Tagged P) t n := by
  obtain ⟨xs,ok,len,form⟩ := play
  have full := carry u ok form
  rw [Nat.sub_add_cancel fit] at full
  refine ⟨_,full,by rwa [List.length_map],?_⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
  exact ⟨u,S,tag,buildSpec u (form S hs)⟩

theorem joinPlay (first : Play A t n) (rest : Play B (t+n) m)
    (a : ∀ {T}, A T → D T) (b : ∀ {T}, B T → D T)
    (sep : ∀ {S T}, A S → B T → ¬ Enters S T) : Play D t (n+m) := by
  obtain ⟨xs,ok,len,form⟩ := first
  obtain ⟨ys,good,long,after⟩ := rest
  have full := DecimalExchange.join ok (relax good (by omega))
    (fun S hs T ht => sep (form S hs) (after T ht))
  refine ⟨_,full,by rw [List.length_append]; omega,?_⟩
  intro S hs
  rcases List.mem_append.mp hs with h|h
  · exact a (form S h)
  · exact b (after S h)

theorem widen (sub : ∀ {u}, P u → Q u) (h : Tagged P T) : Tagged Q T :=
  let ⟨u,S,p,c⟩ := h
  ⟨u,S,sub p,c⟩

theorem join (first : Play (Tagged P) t n) (rest : Play (Tagged Q) (t+n) m)
    (a : ∀ {u}, P u → R u) (b : ∀ {u}, Q u → R u)
    (sep : ∀ {u v}, P u → Q v → ¬ u.Leq v) : Play (Tagged R) t (n+m) := by
  apply joinPlay first rest (widen a) (widen b)
  rintro S T ⟨u,U,p,s⟩ ⟨v,V,q,t⟩ cmp
  exact sep p q (s.compare t cmp).1

theorem chain (first : Play (Tagged P) t n) (rest : Play (Tagged Q) (t+n) m)
    (a : ∀ {u}, P u → R u) (b : ∀ {u}, Q u → R u)
    (sep : ∀ {u v}, P u → Q v → ¬ u.Leq v) : Play (Tagged R) t m :=
  (join first rest a b sep).weaken (fun h => h) (Nat.le_add_left _ _)

theorem release (first : Play (Tagged P) t n) (rest : Play Line (t+n) m) :
    Play Safe t (n+m) := by
  apply joinPlay first rest (fun h => Or.inl (widen (fun _ => trivial) h)) Or.inr
  rintro S T ⟨_,_,_,s⟩ h
  exact s.noOrdinary h

#print axioms one
#print axioms join
#print axioms release
end TreeThree.Guard
