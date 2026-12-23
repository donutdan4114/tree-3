import TreeThree.T5Frame

/-! Three counters under one fixed tag. Each green two-vertex arm
consumes such an arm in the target. A blue leaf can only take a blue
leaf. Holding both counts fixed, total arity compares green leaves. -/
namespace TreeThree.T5
open NativeBranches FundingShapes TreeResearch
open DPrelude (Tiny green Run)

def sides (k b c : Nat) :=
  EJ.join (fun _ : Fin k => green 1)
    (EJ.join (fun _ : Fin b => leaf B) (fun _ : Fin c => leaf C))
def fan (z : Bi) (k b c : Nat) := frame z (sides k b c)

variable {k b c l d e t n : Nat} {z : Bi}

theorem sideCases (i : Fin (k+(b+c))) :
    sides k b c i = green 1 ∨ sides k b c i = leaf B ∨ sides k b c i = leaf C := by
  cases i using Fin.addCases with
  | left _ => exact .inl (EJ.join_left ..)
  | right j =>
    rw [sides,EJ.join_right]
    cases j using Fin.addCases with
    | left _ => exact .inr (.inl (EJ.join_left ..))
    | right _ => exact .inr (.inr (EJ.join_right ..))

theorem sideTiny (k b c : Nat) (i : Fin (k+(b+c))) : Tiny (sides k b c i) := by
  rcases sideCases i with h|h|h <;> rw [h]
  · exact .stem 1 (by decide)
  · exact .blue
  exact .stem 0 (by decide)

theorem fanSize (sz : z.nodes.length = 4) (k b c : Nat) :
    (fan z k b c).nodes.length = 5 + 2*k + b + c := by
  have p : (green 1).nodes.length = 2 := rfl
  have q (x : Fin 2) : (leaf x).nodes.length = 1 := rfl
  rw [fan,frameSize sz]
  simp only [sides,List.finRange,List.map_ofFn,List.ofFn_add,List.map_append,
    List.sum_append,Function.comp_def,EJ.join_left,EJ.join_right,p,q,List.ofFn_const,
    List.sum_replicate_nat]
  omega

private def first (i : Fin k) (b c : Nat) := i.castAdd (b+c)
private def second (i : Fin b) (k c : Nat) := Fin.natAdd k (i.castAdd c)

private theorem onFirst (i : Fin k) (b c : Nat) :
    sides k b c (first i b c) = green 1 := EJ.join_left ..

private theorem onSecond (i : Fin b) (k c : Nat) :
    sides k b c (second i k c) = leaf B := by rw [sides,second,EJ.join_right,EJ.join_left]

private theorem needsFirst (i : Fin (k+(b+c))) (h : Enters (green 1) (sides k b c i)) :
    ∃ j : Fin k, i = first j b c := by
  cases i using Fin.addCases with
  | left i => exact ⟨i,rfl⟩
  | right i =>
    rw [sides,EJ.join_right] at h
    cases i using Fin.addCases with
    | left _ =>
      rw [EJ.join_left] at h
      exact ((by decide : ¬2 ≤ 1) (EChain.mono h)).elim
    | right _ =>
      rw [EJ.join_right] at h
      exact ((by decide : ¬2 ≤ 1) (EChain.mono h)).elim

private theorem needsSecond (i : Fin (k+(b+c))) (h : Enters (leaf B) (sides k b c i)) :
    ∃ j : Fin b, i = second j k c := by
  cases i using Fin.addCases with
  | left i =>
    rw [sides,EJ.join_left] at h
    exact (EChain.blue_not_stem _ 1 h).elim
  | right i =>
    rw [sides,EJ.join_right] at h
    cases i using Fin.addCases with
    | left i => exact ⟨i,rfl⟩
    | right _ =>
      rw [EJ.join_right] at h
      exact (EJ.noGreen h).elim

theorem fanOrder (sz : z.nodes.length = 4) (cmp : Enters (fan z k b c) (fan z l d e)) :
    k ≤ l ∧ b ≤ d ∧ k+(b+c) ≤ l+(d+e) := by
  obtain ⟨f,inj,sub⟩ := frameMatch sz (sideTiny l d e) cmp
  refine ⟨?_,?_,NativeChildren.finiteInjection f inj⟩
  · have onto (i : Fin k) : ∃ j : Fin l, f (first i b c) = first j d e := by
      apply needsFirst (f (first i b c))
      have s := sub (first i b c)
      rwa [onFirst] at s
    apply NativeChildren.finiteInjection (fun i => (onto i).choose)
    intro i j eq
    have e1 := (onto i).choose_spec
    rw [eq,←(onto j).choose_spec] at e1
    exact Fin.castAdd_injective _ _ (inj _ _ e1)
  have onto (i : Fin b) : ∃ j : Fin d, f (second i k c) = second j l e := by
    apply needsSecond (f (second i k c))
    have s := sub (second i k c)
    rwa [onSecond] at s
  apply NativeChildren.finiteInjection (fun i => (onto i).choose)
  intro i j eq
  have e1 := (onto i).choose_spec
  rw [eq,←(onto j).choose_spec] at e1
  have v : k + i.val = k + j.val := congrArg Fin.val (inj _ _ e1)
  exact Fin.ext (Nat.add_left_cancel v)

private def Column (z : Bi) (k b c : Nat) (X : Bi) := ∃ j ≤ c, X=fan z k b j

private theorem column (sz : z.nodes.length = 4) (k b c t : Nat) (fit : 5+2*k+b+c ≤ t) :
    Run t (c+1) (Column z k b c) := by
  induction c generalizing t with
  | zero =>
    refine ⟨[fan z k b 0],⟨by dsimp only; rw [fanSize sz]; omega,by simp,trivial⟩,rfl,?_⟩
    exact fun T h => ⟨0,Nat.le_refl _,List.mem_singleton.mp h⟩
  | succ c ih =>
    obtain ⟨xs,ok,len,shape⟩ := ih (t+1) (by omega)
    refine ⟨fan z k b (c+1)::xs,⟨by dsimp only; rw [fanSize sz]; omega,?_,ok⟩,
      by rw [List.length_cons,len],?_⟩
    · intro T h
      obtain ⟨j,le,rfl⟩ := shape T h
      intro cmp
      have := (fanOrder sz cmp).2.2
      omega
    intro T h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,Nat.le_refl _,rfl⟩
    obtain ⟨j,le,rfl⟩ := shape T h
    exact ⟨j,by omega,rfl⟩

def Rows (z : Bi) (k m : Nat) (T : Bi) := ∃ b < m, ∃ c, T = fan z k b c

def span : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,c => c+1 + span m (2*c+2)

theorem rows (sz : z.nodes.length = 4) (k b c t : Nat) (fit : 5+2*k+b+c ≤ t) :
    Run t (span (b+1) c) (Rows z k (b+1)) := by
  induction b generalizing c t with
  | zero =>
    obtain ⟨xs,ok,len,shape⟩ := column sz k 0 c t fit
    refine ⟨xs,ok,by rw [len,span,span,Nat.add_zero],?_⟩
    intro T h
    obtain ⟨j,_,rfl⟩ := shape T h
    exact ⟨0,by decide,j,rfl⟩
  | succ b ih =>
    obtain ⟨xs,ok,len,shape⟩ := column sz k (b+1) c t fit
    obtain ⟨ys,post,size,after⟩ := ih (2*c+2) (t+xs.length) (by omega)
    have full := DecimalExchange.join ok post (by
      intro S hs T ht
      obtain ⟨j,_,rfl⟩ := shape S hs
      obtain ⟨d,lt,e,rfl⟩ := after T ht
      exact fun cmp => Nat.not_le_of_lt lt (fanOrder sz cmp).2.1)
    refine ⟨_,full,by rw [List.length_append,len,size]; rfl,?_⟩
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨j,_,rfl⟩ := shape T h
      exact ⟨b+1,by omega,_,rfl⟩
    obtain ⟨d,lt,e,rfl⟩ := after T h
    exact ⟨d,by omega,e,rfl⟩

def Last (z T : Bi) := ∃ k < 2, ∃ b c, T=fan z k b c

theorem last (sz : z.nodes.length = 4) : Run 10 8589934584 (Last z) := by
  obtain ⟨xs,ok,len,shape⟩ := rows sz 1 3 0 10 (by decide)
  have a : xs.length = 26 := len
  obtain ⟨ys,post,size,after⟩ := rows sz 0 31 0 36 (by decide)
  have b : ys.length = 8589934558 := size
  have late : Legal Enters (fun T => T.nodes.length) (10+xs.length) ys := by rw [a]; exact post
  have full := DecimalExchange.join ok late (by
    intro S hs T ht
    obtain ⟨_,_,_,rfl⟩ := shape S hs
    obtain ⟨_,_,_,rfl⟩ := after T ht
    exact fun cmp => Nat.not_succ_le_zero _ (fanOrder sz cmp).1)
  refine ⟨_,full,by rw [List.length_append,a,b],?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨d,_,e,rfl⟩ := shape T h
    exact ⟨1,by decide,d,e,rfl⟩
  obtain ⟨d,_,e,rfl⟩ := after T h
  exact ⟨0,by decide,d,e,rfl⟩

#print axioms last
end TreeThree.T5
