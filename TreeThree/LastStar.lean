import TreeThree.PhaseMono

/-! Each of the two one-colour noncomb blocks ends with its least
obstruction, up to renumbering. -/
namespace TreeThree.LastStar
open TreeResearch StandardTree GlobalExchange
open Phase (Best Block)
open BinaryNative (star whole)
open OuterReserveObstruction (forkEdges)
open FinalLines (E)

variable {q s : Nat} {xs : List (Tree q)} {A : Tree q → Prop} {w : Tree q}

private theorem mono {x y : Tree q} (e : Nonempty (Embedding x y)) : x.n ≤ y.n := by
  obtain ⟨f⟩ := e
  exact NativeChildren.finiteInjection f.f (fun _ _ => f.inj)

/-- A least permitted shape affordable at the next unused turn must be
represented. Any representative necessarily ends the block. -/
theorem least (hw : A w) (small : ∀ y, A y → Nonempty (Embedding w y))
    (opt : Best s A xs) (fit : w.n ≤ s + xs.length) :
    ∃ pre x, xs = pre ++ [x] ∧ A x ∧ x.n = w.n ∧ Nonempty (Embedding x w) ∧ Nonempty (Embedding w x) := by
  obtain ⟨play,allowed,len⟩ := opt
  have hit : ∃ x ∈ xs, Nonempty (Embedding x w) := by
    apply Classical.byContradiction
    intro no
    have one : TreeLegal (s+xs.length) [w] := ⟨fit,by simp,trivial⟩
    have longer := DecimalExchange.join play one (by
      intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      exact fun e => no ⟨x,hx,e⟩)
    have cap := (peakSpec s A).2 _ longer (by
      intro y hy
      rcases List.mem_append.mp hy with m|m
      · exact allowed y m
      obtain rfl := List.mem_singleton.mp m
      exact hw)
    rw [List.length_append,len,List.length_cons,List.length_nil] at cap
    omega
  obtain ⟨x,m,e⟩ := hit
  have ax := allowed x m
  have f := small x ax
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp m
  have empty : tail = [] := by
    cases tail with
    | nil => rfl
    | cons y ys =>
      have b := small y (allowed y (List.mem_append_right _ (.tail _ (.head _))))
      obtain ⟨f⟩ := e
      obtain ⟨g⟩ := b
      exact ((splitLegal play).2.1.2.1 y (.head _) ⟨g.comp f⟩).elim
  exact ⟨pre,x,by rw [empty],ax,Nat.le_antisymm (mono e) (mono f),e,f⟩

theorem ofBlock (hw : A w) (small : ∀ y, A y → Nonempty (Embedding w y)) (opt : Block s A xs) :
    ∃ pre x, xs = pre ++ [x] ∧ A x ∧ x.n = w.n ∧ Nonempty (Embedding x w) ∧ Nonempty (Embedding w x) := by
  apply least hw small opt.1
  obtain ⟨y,ys,e,size⟩ := opt.2
  have h := mono (small y (opt.1.2.1 y (by rw [e]; exact .head _)))
  omega

theorem starLeast (y : Tree 1) (out : BinarySplit.high y) : E star y := by
  apply whole.mp
  apply Classical.byContradiction
  exact fun no => out ((BinaryNative.binaryIff _).mpr no)

theorem forkLeast (y : Tree 1) (out : BinarySplit.low y) : E forkEdges y := by
  apply whole.mp
  apply Classical.byContradiction
  exact fun no => out.2 ((OuterReserveIdeal.fullIff y).mpr
    ⟨(BinaryNative.binaryIff _).mp out.1,no⟩)

theorem high {xs : List (Tree 1)} (opt : Block s BinarySplit.high xs) :
    ∃ pre x, xs = pre ++ [x] ∧ BinarySplit.high x ∧ x.n = 4 ∧ E x star ∧ E star x :=
  ofBlock (fun h => (BinaryNative.binaryIff _).mp h (NativeGraft.identity _)) starLeast opt

theorem low {xs : List (Tree 1)} (opt : Block s BinarySplit.low xs) :
    ∃ pre x, xs = pre ++ [x] ∧ BinarySplit.low x ∧ x.n = 5 ∧ E x forkEdges ∧ E forkEdges x := by
  apply ofBlock (w:=forkEdges) _ forkLeast opt
  refine ⟨BinReplay.nativeBinary (BinaryBudget.binaryPair
    (BinaryBudget.binaryStem 1 BinaryBudget.binaryLeaf)
    (BinaryBudget.binaryStem 1 BinaryBudget.binaryLeaf)),?_⟩
  exact fun h => (OuterReserveObstruction.fullClean h).2 (NativeGraft.identity _)

#print axioms high
#print axioms low
end TreeThree.LastStar
