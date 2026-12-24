import TreeThree.WeakForkStrip

/-! After two unary vertices above a cherry, either of the two
specified forbidden forks excludes a common larger fork. Group
the survivors using at most 32 decreasing ranks. -/
namespace TreeThree.WeakFork
open TreeResearch
open NativeBranches (Enters)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair sizePair embSize)
open MarkerRank (stem unary intoStem)
open BinaryBudget (BinaryCode)
open GreenStem (path branch Run pathSize)
open WeakTree
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

inductive Group : Nat → Mono → Prop
  | path (i : Nat) : Group 0 (GreenStem.path i)
  | one (a b c : Nat) (lo : a ≤ 1) (hi : b ≤ 2) : Group (1+3*a+b) (branch a b c)
  | mix (i b c : Nat) (lo : i ≤ 2) (hi : b ≤ 2) :
      Group (7+3*i+b) (pair (GreenStem.path i) (branch 0 b c))
  | both (b c d f : Nat) (p : b ≤ 1) (q : c ≤ 1) (r : d ≤ 1) (s : f ≤ 1) :
      Group (16+8*b+4*c+2*d+f) (pair (branch 0 b c) (branch 0 d f))

theorem Group.bound (x : Group i X) : i < 32 := by cases x <;> omega

theorem Group.chain (x : Group i X) (y : Group j Y) (eq : i = j) :
    Enters X Y ∨ Enters Y X := by
  cases x <;> cases y <;> try omega
  · rename_i a b
    exact (Nat.le_total a b).imp monoPath monoPath
  · rename_i a b c _ _ d e f _ _
    rcases Nat.le_total c f with le|le
    · exact .inl (branchMono (by omega) (by omega) le)
    exact .inr (branchMono (by omega) (by omega) le)
  · rename_i a b c _ _ d e f _ _
    rcases Nat.le_total c f with le|le
    · exact .inl (monoPair (monoPath (by omega)) (branchMono le_rfl (by omega) le))
    exact .inr (monoPair (monoPath (by omega)) (branchMono le_rfl (by omega) le))
  exact .inl (monoPair (branchMono le_rfl (by omega) (by omega))
    (branchMono le_rfl (by omega) (by omega)))

def FitsGroup (i : Nat) (X : Mono) := ∃ A, Group i A ∧ Same A X

theorem deep (b : Nat) (h : 2 ≤ c) : Enters (path 3) (branch 0 b c) :=
  riseR _ (monoPath h)

theorem boundArm (u : b ≤ c) (h : ¬ Enters (branch 0 1 3) (branch a b c)) : b ≤ 2 := by
  by_contra! large
  exact h (branchMono (Nat.zero_le _) (by omega) (by omega))

theorem cover (h : BinaryCode X) (ban : ¬ Enters tall X)
    (no : ¬ Enters (branch 0 1 3) X) : ∃ i, FitsGroup i X := by
  rcases tallCases h ban with ⟨a,eq⟩|⟨a,b,c,l,u,eq⟩|⟨i,b,c,u,eq⟩|⟨b,c,d,f,u,v,eq⟩
  · exact ⟨_,_,.path a,eq⟩
  · exact ⟨_,_,.one a b c l (boundArm u (fun e => no (compose e eq.1))),eq⟩
  · have lo : i ≤ 2 := by
      by_contra! big
      have e : Enters (branch 0 1 3) (pair (branch 0 b c) (path i)) :=
        monoPair (edgeIn b c) (monoPath big)
      exact no (compose (compose e (swap _ _)) eq.1)
    have hi : b ≤ 2 :=
      boundArm (a:=0) u (fun e => no (compose (inRight _ e) eq.1))
    exact ⟨_,_,.mix i b c lo hi,eq⟩
  have q : c ≤ 1 := by
    by_contra! big
    have e : Enters (branch 0 1 3) (pair (branch 0 d f) (branch 0 b c)) :=
      monoPair (edgeIn d f) (deep b big)
    exact no (compose (compose e (swap _ _)) eq.1)
  have s : f ≤ 1 := by
    by_contra! big
    exact no (compose (monoPair (edgeIn b c) (deep d big)) eq.1)
  exact ⟨_,_,.both b c d f (u.trans q) q (v.trans s) s,eq⟩

theorem second (ok : Run 7 xs) (all : ∀ X ∈ xs, BinaryCode X ∧
    ¬ Enters tall X ∧ ¬ Enters (branch 0 1 3) X) :
    7+xs.length < 844424930131964 := by
  have cap : 7+xs.length+1 ≤ (7+1)*2^32 := by
    apply grouped ok FitsGroup
    · exact fun X m => cover (all X m).1 (all X m).2.1 (all X m).2.2
    · rintro i X ⟨A,g,_⟩
      exact g.bound
    rintro i X Y ⟨A,g,h⟩ ⟨D,v,e⟩
    exact swapBelow h e (g.chain v rfl)
  omega

#print axioms second
end TreeThree.WeakFork
