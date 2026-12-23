import TreeThree.FanGuardCode

/-! Lifting a play from all narrower widths to one extra class of
guards. The earlier play is available again once the class is dropped. -/
namespace TreeThree.FanGuard
open NativeBranches FundingShapes Band TreeResearch
open Guard (Tag joinPlay)

def Tagged (w : Nat) (p : Tag → Prop) (T : Bi) := ∃ u S, p u ∧ Code w u S T

variable {w : Nat} {u : Tag} {S T : Bi} {P Q R : Tag → Prop} {t n m : Nat}

private noncomputable def build (w : Nat) (u : Tag) (S : Bi) : Bi := by
  classical
  exact if h : Limit w S then (total u h).choose else S

private theorem buildSpec (u : Tag) (h : Limit w S) : Code w u S (build w u S) := by
  rw [build,dif_pos h]
  exact (total u h).choose_spec

private theorem carry {xs : List Bi} (u : Tag) (hist : Spine.Run t xs)
    (form : ∀ T ∈ xs, Limit w T) : Spine.Run (t+fee w u) (xs.map (build w u)) := by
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
    · rwa [show t+1+fee w u=t+fee w u+1 by omega] at tail

theorem one (tag : P u) (fit : fee w u ≤ t) (play : Play (Limit w) (t-fee w u) n) :
    Play (Tagged w P) t n := by
  obtain ⟨xs,ok,len,form⟩ := play
  have full := carry u ok form
  rw [Nat.sub_add_cancel fit] at full
  refine ⟨_,full,by rwa [List.length_map],?_⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
  exact ⟨u,S,tag,buildSpec u (form S hs)⟩

theorem resolve (s : Tagged w P T) : Limit (w+1) T :=
  let ⟨_,_,_,h⟩ := s
  h.target

theorem widen (sub : ∀ {u}, P u → Q u) (h : Tagged w P T) : Tagged w Q T :=
  let ⟨u,S,p,c⟩ := h
  ⟨u,S,sub p,c⟩

theorem join (first : Play (Tagged w P) t n) (rest : Play (Tagged w Q) (t+n) m)
    (a : ∀ {u}, P u → R u) (b : ∀ {u}, Q u → R u)
    (sep : ∀ {u v}, P u → Q v → ¬ u.Leq v) : Play (Tagged w R) t (n+m) := by
  apply joinPlay first rest (widen a) (widen b)
  rintro S T ⟨u,U,p,s⟩ ⟨v,V,q,t⟩ cmp
  exact sep p q (s.compare t cmp).1

theorem chain (first : Play (Tagged w P) t n) (rest : Play (Tagged w Q) (t+n) m)
    (a : ∀ {u}, P u → R u) (b : ∀ {u}, Q u → R u)
    (sep : ∀ {u v}, P u → Q v → ¬ u.Leq v) : Play (Tagged w R) t m :=
  (join first rest a b sep).weaken (fun h => h) (Nat.le_add_left _ _)

theorem release (first : Play (Tagged w P) t n) (rest : Play (Limit w) (t+n) m) :
    Play (Limit (w+1)) t (n+m) := by
  apply joinPlay first rest resolve Limit.raise
  rintro S T ⟨_,_,_,s⟩ h
  exact s.noNarrow h

#print axioms one
#print axioms chain
#print axioms release
end TreeThree.FanGuard
