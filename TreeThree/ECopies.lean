import TreeThree.OpeningFour

/-! Replay a bad sequence in equal blocks. The images may be indexed in
any representation with a map to actual trees. Within a block, sizes
strictly decrease. Between blocks we reflect comparisons. -/
namespace TreeThree.ECopies
open TreeResearch Small GlobalExchange Opening OpeningFour

variable {α : Type}

theorem block (showTree : α → Bi) (x : Nat → α) (c k : Nat)
    (fit : ∀ d < c, (showTree (x d)).n ≤ k)
    (grow : ∀ d e, d < e → e < c → (showTree (x d)).n < (showTree (x e)).n) :
    ∃ ys : List α, TreeLegal k (ys.map showTree) ∧ ys.length = c ∧ ∀ u ∈ ys, ∃ d < c, u = x d := by
  induction c generalizing k with
  | zero => exact ⟨[],trivial,rfl,by simp⟩
  | succ c ih =>
    obtain ⟨ys,leg,len,each⟩ := ih (k+1) (fun d h =>
      (fit d (Nat.lt_succ_of_lt h)).trans (Nat.le_succ _))
      (fun d e a b => grow d e a (Nat.lt_succ_of_lt b))
    refine ⟨x c::ys,⟨fit c (Nat.lt_succ_self _),?_,leg⟩,by rw [List.length_cons,len],?_⟩
    · rintro v m ⟨f⟩
      obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨d,hd,rfl⟩ := each u k
      exact Nat.not_le_of_lt (grow d c hd (Nat.lt_succ_self _))
        (NativeChildren.finiteInjection f.f (fun _ _ => f.inj))
    · intro u m
      rcases List.mem_cons.mp m with rfl|h
      · exact ⟨c,Nat.lt_succ_self _,rfl⟩
      obtain ⟨d,hLt,rfl⟩ := each u h
      exact ⟨d,Nat.lt_succ_of_lt hLt,rfl⟩

def Source (c : Nat) (f : Nat → Bi → α) (xs : List Bi) (y : α) :=
  ∃ T ∈ xs, ∃ d < c, y = f d T

theorem replay {t k c extra : Nat} {P : Game} {xs : List Bi}
    (showTree : α → Bi) (f : Nat → Bi → α)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, P T) (room : c*t + extra ≤ k)
    (fee : ∀ T, P T → ∀ d < c, (showTree (f d T)).n ≤ c*T.n + extra)
    (grow : ∀ T, P T → ∀ d e, d < e → e < c → (showTree (f d T)).n < (showTree (f e T)).n)
    (reflect : ∀ S, P S → ∀ T, P T → ∀ d < c, ∀ e < c,
      E (showTree (f d S)) (showTree (f e T)) → E S T) :
    ∃ ys : List α, TreeLegal k (ys.map showTree) ∧ ys.length = c*xs.length ∧
      ∀ y ∈ ys, Source c f xs y := by
  induction xs generalizing k t with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons S xs ih =>
    have first := all S (.head _)
    have tail : ∀ T ∈ xs, P T := fun _ m => all _ (.tail _ m)
    obtain ⟨bs,hb,lb,eb⟩ := block showTree (fun d => f d S) c k
      (fun d h => (fee S first d h).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_left c ok.1) extra).trans room))
      (grow S first)
    obtain ⟨ys,hy,ly,ey⟩ := ih (k:=k+c) ok.2.2 tail (by rw [Nat.mul_succ]; omega)
    have hy' : TreeLegal (k + (bs.map showTree).length) (ys.map showTree) := by
      rw [List.length_map,lb]; exact hy
    refine ⟨bs++ys,?_,?_,?_⟩
    · rw [List.map_append]
      apply DecimalExchange.join hb hy'
      intro A ma B mb cmp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
      obtain ⟨y,hyy,rfl⟩ := List.mem_map.mp mb
      obtain ⟨d,hd,rfl⟩ := eb x hx
      obtain ⟨T,m,e,he,rfl⟩ := ey y hyy
      exact ok.2.1 T m (reflect S first T (tail T m) d hd e he cmp)
    · rw [List.length_append,lb,ly,List.length_cons,Nat.mul_succ,Nat.add_comm]
    · intro y m
      rcases List.mem_append.mp m with b|l
      · exact ⟨S,.head _,eb y b⟩
      obtain ⟨T,m,a⟩ := ey y l
      exact ⟨T,.tail _ m,a⟩

#print axioms replay
end TreeThree.ECopies
