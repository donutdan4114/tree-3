import TreeThree.EInstances
import TreeThree.EChainSize

/-! Three copies buy the necessary linear time dilation. In one row
we must leave pure zero stars at their original length. The remaining
possible size of such a star pays for the loss of two moves each time. -/
namespace TreeThree.EReplay
open TreeResearch GlobalExchange Small Opening OpeningHC EChain EInstances

theorem short {T : Bi} (p : Pure T) (no : ¬ E smallTarget (code false 0 T)) :
    T.n ≤ 3 := by
  by_contra over
  apply no
  rw [pureChain p]
  obtain ⟨f⟩ := fourTag
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp
    (tagMono (m:=3) (n:=lengthen false 0 (T.n-1)) (by simp [lengthen]; omega))
  exact ⟨g.comp f⟩

private theorem pureStep {T S : Bi} (hs : after hit E₀ S) (ht : after hit E₀ T)
    (s : Pure S) (t : Pure T) (no : ¬ E S T) : T.n < S.n := by
  by_contra over
  apply no
  apply reflection (b:=false) (c:=false) (d:=0) (e:=0) hs ht (by simp) (by decide)
  rw [pureChain s,pureChain t]
  exact (NativeBranches.exact ..).mp (tagMono (by simp [lengthen]; omega))

def Source (b : Bool) (xs : List Bi) (U : Bi) :=
  ∃ T ∈ xs, ∃ d ≤ 2, U = code b d T

private theorem shrink {S T : Bi} (h : T.n < S.n) : ¬ E S T := by
  rintro ⟨e⟩
  exact Nat.not_le_of_lt h (NativeChildren.finiteInjection e.f (fun _ _ => e.inj))

private theorem safe {xs ys : List Bi} {b : Bool} {S : Bi}
    (hs : after hit E₀ S) (all : ∀ T ∈ xs, after hit E₀ T)
    (no : ∀ T ∈ xs, ¬ E S T)
    (orig : ∀ U ∈ ys, Source b xs U) (d : Nat) :
    ∀ U ∈ ys, ¬ E (code b d S) U := by
  intro U hu
  obtain ⟨T,m,e,le,rfl⟩ := orig U hu
  exact fun a => no _ m (reflection hs (all _ m) (fun t _ => t) le a)

private theorem rest {b : Bool} {xs : List Bi} {S U : Bi} (h : Source b xs U) :
    Source b (S::xs) U := by
  obtain ⟨T,hT,a⟩ := h
  exact ⟨T,.tail _ hT,a⟩

theorem replay {t k p : Nat} {b : Bool} {xs : List Bi} (leg : TreeLegal t xs)
    (all : ∀ T ∈ xs, after hit E₀ T)
    (paid : 3*t + 2*p ≤ k+2) (long : b = true → 3*t ≤ k)
    (cap : b = false → ∀ T ∈ xs, Pure T → T.n ≤ p) :
    ∃ ys, TreeLegal k ys ∧ 3*xs.length ≤ ys.length + 2*p ∧ ∀ U ∈ ys, Source b xs U := by
  induction xs generalizing t k p with
  | nil => exact ⟨[],trivial,Nat.zero_le _,by simp⟩
  | cons S xs ih =>
    have hs := all S (.head _)
    have tail : ∀ T ∈ xs, after hit E₀ T := fun _ m => all _ (.tail _ m)
    have sz : S.n ≤ t := leg.1
    by_cases triple : b = true ∨ ¬ Pure S
    · obtain ⟨ys,ok,len,orig⟩ := ih (k:=k+3) (p:=p) leg.2.2 tail (by omega)
        (fun h => by have := long h; omega) (fun h _ m => cap h _ (.tail _ m))
      have room : (code b 2 S).n ≤ k := by
        rcases triple with h|h
        · have := long h
          have := size hs b (d:=2) (by decide)
          omega
        · have := mixedSize hs h b (d:=2) (by decide)
          omega
      have a := strict hs triple (by decide : 0 < 1)
      have c := strict hs triple (by decide : 1 < 2)
      have no := safe hs tail leg.2.1 orig
      refine ⟨code b 2 S :: code b 1 S :: code b 0 S :: ys,
        ⟨room,?_,by omega,?_,by omega,no 0,ok⟩,?_,?_⟩
      · intro U h
        rcases List.mem_cons.mp h with rfl|m
        · exact shrink c
        rcases List.mem_cons.mp m with rfl|m
        · exact shrink (a.trans c)
        exact no 2 _ m
      · intro U h
        rcases List.mem_cons.mp h with rfl|m
        · exact shrink a
        exact no 1 _ m
      · simp only [List.length_cons]; omega
      · intro U h
        simp only [List.mem_cons] at h
        rcases h with rfl|rfl|rfl|h
        · exact ⟨_,.head _,2,by decide,rfl⟩
        · exact ⟨_,.head _,1,by decide,rfl⟩
        · exact ⟨_,.head _,0,by decide,rfl⟩
        exact rest (orig U h)
    · have pure : Pure S := Classical.byContradiction (fun h => triple (.inr h))
      have eq : b = false := by cases b <;> simp_all only [Bool.false_eq_true,not_false_eq_true,
        true_or,not_true_eq_false]
      subst b
      have h := cap rfl S (.head _) pure
      have pos := S.nonempty
      obtain ⟨ys,ok,len,orig⟩ := ih (k:=k+1) (p:=S.n-1) leg.2.2 tail (by omega)
        (by simp) (fun _ T m u => by
          have := pureStep hs (tail T m) pure u (leg.2.1 T m)
          omega)
      refine ⟨code false 0 S :: ys,⟨?_,safe hs tail leg.2.1 orig 0,ok⟩,?_,?_⟩
      · rw [pureSize hs pure]
        omega
      · simp only [List.length_cons]; omega
      · intro U m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,.head _,0,by decide,rfl⟩
        exact rest (orig U m)

#print axioms replay
end TreeThree.EReplay
