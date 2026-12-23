import TreeThree.SafeRamp
import TreeThree.SafeCredit
import TreeThree.SafeMark

/-! Tag 011 is absent from every Low tree. Descend first by the number
of unary ancestors of a tag, then by the number of tag children at the
root, before spending the resulting budget on untagged Low trees. -/
namespace TreeThree.SafeLead
open TreeResearch GlobalExchange
open NativeBranches (real Enters constructorLaw)
open FundingShapes
open EChain (tag)
open DGoal (Safe)
open EJ (into rootChild)
open SafeGrowth (Low)
open SafePair (data represent)
open SafeMark (frame arms frameTag frameLimited frameSize inside)
open HighFan (count)
open Small (E)

private def pole (n : Nat) := stem C n (tag 2)

private theorem sizePole (n : Nat) : (pole n).nodes.length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (unary C (pole n)).nodes.length = _
    rw [unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,ih]
    omega

private theorem poleLe {m n} (le : m ≤ n) : Enters (pole m) (pole n) := by
  induction le with
  | refl => exact EChain.self _
  | @step k _ ih => exact into ih (rootChild (a:=fun _ : Fin 1 => pole k) 0)

private theorem lower (n : Nat) : Enters (tag 2) (pole n) := poleLe (m:=0) (Nat.zero_le n)

private theorem poleSafe (n : Nat) : Safe (real (pole n)) :=
  DModel.safe (into (EJ.hasRoot _) (lower n))
    (DModel.limitedStem (DModel.limitedTag (Nat.le_refl _)) n)

private noncomputable def poles : Nat → List Small.Bi
  | 0 => []
  | k+1 => real (pole (k+2)) :: poles k

private theorem opening (k : Nat) (cap : k ≤ 6) :
    TreeLegal 10 (poles k) ∧ (poles k).length = k ∧
    ∀ T ∈ poles k, Safe T ∧ E (real (pole 2)) T ∧ T.n ≤ k+4 := by
  induction k with
  | zero => exact ⟨trivial,rfl,by simp [poles]⟩
  | succ k ih =>
    obtain ⟨prev,len,h⟩ := ih (by omega)
    have size : (real (pole (k+2))).n = k+5 := sizePole _
    rw [poles]
    refine ⟨⟨by omega,?_,relax prev (by omega)⟩,by rw [List.length_cons,len],?_⟩
    · intro T m
      rintro ⟨e⟩
      have bad : (real (pole (k+2))).n ≤ T.n :=
        NativeChildren.finiteInjection e.f (fun _ _ => e.inj)
      have := (h T m).2.2
      omega
    intro T m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨poleSafe _,(NativeBranches.exact ..).mp (poleLe (by omega)),by omega⟩
    obtain ⟨a,b,c⟩ := h T m
    exact ⟨a,b,by omega⟩

private noncomputable def mark (n : Nat) (T : Small.Bi) := real (frame n (data T))

private theorem safeMark {T : Small.Bi} (h : Low T) (n : Nat) :
    Safe (mark n T) := DModel.safe
  (into (represent h.1).1 (SafeMark.insert n _)) (frameLimited n (represent h.1).2)

private theorem replay {xs : List Small.Bi} {n t k : Nat} (ok : TreeLegal t xs)
    (all : ∀ T∈xs, Low T) (fit : t + 3*n + 1 ≤ k) : TreeLegal k (xs.map (mark n)) := by
  induction xs generalizing t k with
  | nil => trivial
  | cons x xs ih =>
    have a := all x (.head _)
    refine ⟨?_,?_,ih ok.2.2 (fun y m => all y (.tail _ m)) (by omega)⟩
    · change (frame n (data x)).nodes.length ≤ _
      rw [frameSize,data,DModel.size a.1.1.1]
      have := ok.1
      omega
    intro y m e
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    have q : Enters (frame n (data x)) (frame n (data z)) := (NativeBranches.exact ..).mpr e
    exact ok.2.1 z mz (SafeMark.lift a.1 (all z (.tail _ mz)).1 (SafeMark.cancel q))

private theorem noArm {T : Small.Bi} (h : Low T) {x : Bi}
    (hit : Enters (tag 2) x) (big : 3 < x.nodes.length) {n : Nat} (i : Fin (n+1)) :
    ¬ Enters x (arms n (data T) i) := by
  unfold arms
  split
  · exact fun e => inside h (into hit e)
  exact fun e => (Nat.not_le_of_gt big) (EChain.mono e)

private theorem avoidPole {T : Small.Bi} (h : Low T) (n : Nat) :
    ¬ E (real (pole 2)) (mark n T) := by
  intro e
  have q : Enters (unary C (pole 1)) (frame n (data T)) := (NativeBranches.exact ..).mpr e
  rcases (constructorLaw ..).mp q with ⟨_,f,_,sub⟩|⟨i,dive⟩
  · exact noArm h (lower 1) (by rw [sizePole]; decide) (f 0) (sub 0)
  exact noArm h (lower 2) (by rw [sizePole]; decide) i dive

private theorem avoidLarger {S T : Small.Bi} (h : Low T) {m n : Nat} (lt : m < n) :
    ¬ E (mark n S) (mark m T) := by
  intro e
  obtain ⟨i,dive⟩ := NativeBranches.forcedDive C C (arms n (data S)) (arms m (data T))
    (Nat.succ_lt_succ lt) ((NativeBranches.exact ..).mpr e)
  exact noArm h (frameTag (by omega : 0 < n) (data S)) (by rw [frameSize]; omega) i dive

private theorem avoidLow {S T : Small.Bi} (h : Low T) {n : Nat} (pos : 0 < n) :
    ¬ E (mark n S) T := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp (frameTag pos (data S))
  exact h.2 ⟨e.comp f⟩

/-- The six initial stems leave turn 16. Two tags cost seven vertices
and one tag costs four. Finally no tagging cost is needed. -/
theorem triple {a b c : Nat} (pa : a ≤ peak 9 Low) (pb : b ≤ peak (12+a) Low)
    (pc : c ≤ peak (16+a+b) Low) : 6+a+b+c ≤ peak 10 Safe := by
  obtain ⟨xs,okx,hx,lx⟩ := (peakSpec 9 Low).1
  obtain ⟨ys,oky,hy,ly⟩ := (peakSpec (12+a) Low).1
  obtain ⟨zs,okz,hz,lz⟩ := (peakSpec (16+a+b) Low).1
  have xok := replay (n:=2) (k:=16) okx hx (by decide)
  have yok := replay (n:=1) (k:=16+(xs.map (mark 2)).length) oky hy
    (by rw [List.length_map]; omega)
  have both := DecimalExchange.join xok yok (by
    intro X m Y k
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨T,n,rfl⟩ := List.mem_map.mp k
    exact avoidLarger (hy T n) (by decide))
  have marked : ∀ T ∈ xs.map (mark 2) ++ ys.map (mark 1),
      Safe T ∧ ¬ E (real (pole 2)) T ∧ ∀ U, Low U → ¬ E T U := by
    intro T m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨X,k,rfl⟩ := List.mem_map.mp m
      exact ⟨safeMark (hx X k) _,avoidPole (hx X k) _,fun _ g => avoidLow g (by decide)⟩
    obtain ⟨Y,k,rfl⟩ := List.mem_map.mp m
    exact ⟨safeMark (hy Y k) _,avoidPole (hy Y k) _,fun _ g => avoidLow g (by decide)⟩
  obtain ⟨start,len,all⟩ := opening 6 (by decide)
  have prior := DecimalExchange.join start (ys:=xs.map (mark 2) ++ ys.map (mark 1))
    (by rw [len]; exact both) (by
      intro X m Y k
      rintro ⟨e⟩
      obtain ⟨f⟩ := (all X m).2.1
      exact (marked Y k).2.1 ⟨e.comp f⟩)
  have joined := DecimalExchange.join prior (relax okz (by
    simp only [List.length_append,List.length_map,len]
    omega)) (by
      intro X m Y k
      rcases List.mem_append.mp m with m|m
      · rintro ⟨e⟩
        obtain ⟨f⟩ := (all X m).2.1
        obtain ⟨g⟩ := (NativeBranches.exact ..).mp (lower 2)
        exact (hz Y k).2 ⟨e.comp (f.comp g)⟩
      exact (marked X m).2.2 Y (hz Y k))
  have cap := (peakSpec 10 Safe).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · exact (all T m).1
      exact (marked T m).1
    exact (hz T m).1)
  simp only [List.length_append,List.length_map,len] at cap
  omega

theorem lead :
    2+(count-7) + peak (12+(count-7)) Low ≤ peak 10 Safe := by
  have a := SafeSeed.seed.trans (FundingTail.peakMono Low (by decide : 8 ≤ 9))
  have h := triple a (Nat.le_refl _) (Nat.zero_le _)
  omega

#print axioms triple
#print axioms lead
end TreeThree.SafeLead
