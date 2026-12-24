import TreeThree.BinaryDelay

/-! Replay an arbitrary bad sequence after recoding each move as a tag
and two unordered payloads. The tag must avoid all guarded forks. -/
noncomputable section
namespace TreeThree.MixReplay
open TreeResearch
open GuardPair (fork)
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open ArmReplay (stemIn stemCancel)

variable {A : Tree 1} {j k s t C : Nat} {p q x y : Trio} {xs : List Trio}
variable {P : Trio → Prop} {R : Trio → Trio → Prop}

def out (A : Tree 1) (p : Trio) (j : Nat) : Trio := ArmReplay.copy A id p 0 j

def Safe (A : Tree 1) (p : Trio) :=
  3 ≤ (p 0).n ∧ ∀ V, ¬ E (fork A V) (p 0)

def Joined (p q : Trio) :=
  E (p 0) (q 0) ∧
    ((E (p 1) (q 1) ∧ E (p 2) (q 2)) ∨ (E (p 1) (q 2) ∧ E (p 2) (q 1)))

theorem reflect (safe : Safe A q) (h : Match (out A p j) (out A q k)) :
    Joined p q := by
  obtain ⟨f,inj,sub⟩ := h
  have align : f 0 = 0 := by
    obtain ⟨a,r⟩ := Finite.surjective_of_injective inj 0
    by_contra ne
    have diff : a ≠ 0 := fun eq => ne ((congrArg f eq.symm).trans r)
    have e := sub a
    simp only [out,ArmReplay.copy,if_neg diff,r,if_true,id_eq] at e
    exact safe.2 _ (ProfileTrees.law.trans (stemIn _ _) e)
  have arm (a) : E (p a) (q (f a)) := by
    have e := sub a
    by_cases hi : a=0
    · subst a
      simpa only [out,ArmReplay.copy,align,if_true,id_eq] using e
    have diff : f a ≠ 0 := fun eq => hi (inj (eq.trans align.symm))
    simp only [out,ArmReplay.copy,if_neg hi,if_neg diff] at e
    exact stemCancel e
  have pair : (f 1 = 1 ∧ f 2 = 2) ∨ (f 1 = 2 ∧ f 2 = 1) := by
    have u := inj.ne (by decide : (1 : Fin 3) ≠ 0)
    have v := inj.ne (by decide : (2 : Fin 3) ≠ 0)
    have w := inj.ne (by decide : (1 : Fin 3) ≠ 2)
    omega
  refine ⟨by simpa only [align] using arm 0,?_⟩
  rcases pair with ⟨u,v⟩|⟨u,v⟩
  · exact Or.inl ⟨by simpa only [u] using arm 1,by simpa only [v] using arm 2⟩
  exact Or.inr ⟨by simpa only [u] using arm 1,by simpa only [v] using arm 2⟩

def block (A : Tree 1) (p : Trio) (k : Nat) := ArmReplay.block A id p 0 k

theorem length (A p k) : (block A p k).length = k := ArmReplay.length _ _ _ _ _

theorem member (h : y ∈ block A p k) : ∃ j < k, y = out A p j :=
  ArmReplay.member h

theorem price (A p j) : cost (out A p j) = cost p + 2*j + 2*A.n + 2 := by
  have e := ArmReplay.price A id p 0 j
  rw [id_eq] at e
  unfold out
  omega

theorem play (bound : cost p ≤ C*s+7)
    (fit : C*s+2*C+2*A.n+9 ≤ t) (le : k ≤ C) : Play t (block A p k) := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    change Play t (out A p k :: block A p k)
    refine ⟨?_,?_,ih (by omega) (by omega)⟩
    · rw [price]
      omega
    intro y m h
    obtain ⟨j,lt,rfl⟩ := member m
    have mono := TrioNext.mono h
    rw [price,price] at mono
    omega


theorem encode (ok : Play s xs) (has : ∀ x ∈ xs, P x)
    (choose : ∀ x, P x → ∃ p, R x p)
    (spec : ∀ x p, R x p → Safe A p ∧ cost p ≤ C * max s (cost x) + 7)
    (back : ∀ x y p q, R x p → R y q → Joined p q → Match x y)
    (fit : C*s+2*C+2*A.n+9 ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = C*xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ p, R x p ∧ ∃ j, y = out A p j := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := choose x (has x List.mem_cons_self)
    have bound := (spec _ _ hp).2
    rw [max_eq_left ok.1] at bound
    have first := play bound fit le_rfl
    have next : ∀ u v, R u v → Safe A v ∧ cost v ≤ C * max (s+1) (cost u) + 7 := by
      intro u v r
      refine ⟨(spec _ _ r).1,(spec _ _ r).2.trans ?_⟩
      exact Nat.add_le_add_right (Nat.mul_le_mul_left C (by omega)) _
    obtain ⟨ys,after,len,seen⟩ := ih (t:=t+(block A p C).length) ok.2.2
      (fun u h => has u (List.mem_cons_of_mem _ h)) next (by rw [length,Nat.mul_succ]; omega)
    refine ⟨_,DecimalExchange.join first after ?_,?_,?_⟩
    · intro a m b n e
      obtain ⟨j,_,rfl⟩ := member m
      obtain ⟨y,l,q,hq,k,rfl⟩ := seen _ n
      exact ok.2.1 y l (back _ _ _ _ hp hq (reflect (spec _ _ hq).1 e))
    · rw [List.length_append,length,len,List.length_cons,Nat.mul_succ,Nat.add_comm]
    intro y m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨j,_,h⟩ := member l
      exact ⟨x,List.mem_cons_self,p,hp,j,h⟩
    obtain ⟨u,h,w⟩ := seen _ r
    exact ⟨u,List.mem_cons_of_mem _ h,w⟩

/-- The two payloads may be permuted. Reflection of this comparison
and a tag avoiding guarded forks suffice for a replay of the suffix. -/
theorem replay {A : Tree 1} {P : Trio → Prop} {R : Trio → Trio → Prop}
    {C s t : Nat} {xs : List Trio} (_pos : 0 < C) (ok : Play s xs) (has : ∀ x ∈ xs, P x)
    (choose : ∀ x, P x → ∃ p, R x p)
    (spec : ∀ x p, R x p → Safe A p ∧ cost p ≤ C * max s (cost x) + 7)
    (back : ∀ x y p q, R x p → R y q → Joined p q → Match x y)
    (fit : C*s+2*C+2*A.n+9 ≤ t) :
    ∃ ys, Play t ys ∧ (∀ y ∈ ys, TrioMore.Three y) ∧ ys.length = C*xs.length ∧
      ∀ y ∈ ys, ∀ V, ¬ E (fork A V) (y 0) := by
  obtain ⟨ys,leg,len,seen⟩ := encode ok has choose spec back fit
  refine ⟨ys,leg,?_,len,?_⟩
  · intro y m
    obtain ⟨x,_,p,h,j,rfl⟩ := seen y m
    exact ArmReplay.allow (c:=id) (x:=p) (i:=0) (spec _ _ h).1.1
  intro y m
  obtain ⟨x,_,p,h,j,rfl⟩ := seen y m
  exact (spec _ _ h).1.2

#print axioms reflect
#print axioms play
#print axioms encode
#print axioms replay
end TreeThree.MixReplay
end
