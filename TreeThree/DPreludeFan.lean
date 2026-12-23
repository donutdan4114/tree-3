import TreeThree.DPreludeFrame

/-! The middle 120 terms are six countdowns of green leaves. Between
countdowns the number of blue leaves decreases by one. -/
namespace TreeThree.DPrelude
open NativeBranches FundingShapes EJPrelude TreeResearch

def tips (b c : Nat) (i : Fin (b+c)) := if i.val < b then leaf B else leaf C

def fan (b c : Nat) := frame (tips b c)

theorem tipsTiny (b c : Nat) (i : Fin (b+c)) : Tiny (tips b c i) := by
  rw [tips]
  split
  · exact .blue
  exact .stem 0 (by decide)

theorem fanSize (b c : Nat) : (fan b c).nodes.length = 5+b+c := by
  have each (i : Fin (b+c)) : (tips b c i).nodes.length = 1 := by rw [tips]; split <;> rfl
  rw [fan,frameSize]
  simp only [each,List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_one]
  omega

variable {b c d e t n : Nat}

theorem fanOrder (cmp : Enters (fan b c) (fan d e)) : b ≤ d ∧ b+c ≤ d+e := by
  obtain ⟨f,inj,sub⟩ := frameMatch (tipsTiny d e) cmp
  refine ⟨?_,NativeChildren.finiteInjection f inj⟩
  let u := Fin.castLE (Nat.le_add_right b c)
  have low (i : Fin b) : (f (u i)).val < d := by
    have h := sub (u i)
    rw [tips,if_pos (show (u i).val < b from i.isLt),tips] at h
    split at h
    · assumption
    · exact (EChain.blue_not_stem _ 0 h).elim
  exact NativeChildren.finiteInjection (fun i => ⟨(f (u i)).val,low i⟩)
    (fun i j eq => Fin.ext (congrArg (Fin.val (n:=b+c)) (inj (u i) (u j)
      (Fin.ext (congrArg (Fin.val (n:=d)) eq)))))

theorem pairStop {X : Bi} (large : 1 < X.nodes.length) :
    ¬Enters (frame (fun _ : Fin 1 => X)) (fan b c) := by
  intro cmp
  obtain ⟨f,_,sub⟩ := frameMatch (tipsTiny b c) cmp
  have small : (tips b c (f 0)).nodes.length = 1 := by rw [tips]; split <;> rfl
  exact (Nat.not_le_of_lt large) ((EChain.mono (sub 0)).trans small.le)

def Run (t n : Nat) (P : Bi → Prop) :=
  ∃ xs : List Bi, Legal Enters (fun T => T.nodes.length) t xs ∧ xs.length=n ∧ ∀ T∈xs, P T

private def Column (b c : Nat) (T : Bi) := ∃ j ≤ c, T=fan b j

private theorem column (b c t : Nat) (fit : 5+b+c ≤ t) : Run t (c+1) (Column b c) := by
  induction c generalizing t with
  | zero =>
    refine ⟨[fan b 0],⟨by dsimp only; rw [fanSize]; omega,by simp,trivial⟩,rfl,?_⟩
    exact fun T h => ⟨0,Nat.le_refl _,List.mem_singleton.mp h⟩
  | succ c ih =>
    obtain ⟨xs,ok,len,shape⟩ := ih (t+1) (by omega)
    refine ⟨fan b (c+1)::xs,⟨by dsimp only; rw [fanSize]; omega,?_,ok⟩,by rw [List.length_cons,len],?_⟩
    · intro T h
      obtain ⟨j,le,rfl⟩ := shape T h
      intro cmp
      have := (fanOrder cmp).2
      omega
    intro T h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,Nat.le_refl _,rfl⟩
    obtain ⟨j,le,rfl⟩ := shape T h
    exact ⟨j,by omega,rfl⟩

def Rows (k : Nat) (T : Bi) := T=M 2 ∨ ∃ b < k, ∃ c, T=fan b c

private theorem attach (b c t : Nat) (fit : 5+b+c ≤ t) (rest : Run (t+(c+1)) n (Rows b)) :
    Run t (c+1+n) (Rows (b+1)) := by
  obtain ⟨xs,ok,len,shape⟩ := column b c t fit
  obtain ⟨ys,post,size,after⟩ := rest
  rw [← len] at post
  have full := DecimalExchange.join ok post (by
    intro S hs T ht
    obtain ⟨j,_,rfl⟩ := shape S hs
    rcases after T ht with rfl|⟨d,lt,e,rfl⟩
    · intro cmp
      have le := EChain.mono cmp
      rw [fanSize,markerSize] at le
      omega
    · intro cmp
      exact Nat.not_le_of_lt lt (fanOrder cmp).1)
  refine ⟨_,full,by rw [List.length_append,len,size],?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨j,_,rfl⟩ := shape T h
    exact .inr ⟨b,by omega,_,rfl⟩
  rcases after T h with h|⟨d,lt,e,rfl⟩
  · exact .inl h
  · exact .inr ⟨d,by omega,e,rfl⟩

theorem rows : Run 10 121 (Rows 6) := by
  have last : Run 130 1 (Rows 0) :=
    ⟨[M 2],⟨by dsimp only; rw [markerSize]; omega,by simp,trivial⟩,rfl,fun _ h => .inl (List.mem_singleton.mp h)⟩
  exact attach 5 0 10 (by decide) (attach 4 2 11 (by decide)
    (attach 3 6 14 (by decide) (attach 2 14 21 (by decide)
      (attach 1 30 36 (by decide) (attach 0 62 67 (by decide) last)))))

#print axioms fanOrder
#print axioms rows
end TreeThree.DPrelude
