import SortedFans
import CompilerCore
import GlobalExchange
namespace BinaryFunding
open TreeResearch StandardTree GlobalExchange
open NativeBranches (real Enters)
open NativeComb (Mono compose)
open CompilerMarkers (pair)
open BinaryClassification (IsBinary)
open BinaryNative (top)

def binary (T : Tree 1) := IsBinary (top T)
def q (h : Nat) := (h+2)^(8*h)

theorem closed {S T : Tree 1} (cmp : Nonempty (Embedding S T)) (b : binary T) : binary S := by
  apply (BinaryNative.binaryIff _).mpr
  rintro forbidden; obtain ⟨u⟩ := BinaryNative.whole.mp forbidden
  obtain ⟨v⟩ := cmp
  exact (BinaryNative.binaryIff _).mp b (BinaryNative.whole.mpr ⟨v.comp u⟩)

theorem peel (n : Nat) (A B C : Mono) (e : Enters (pair A B) (MarkerRank.stem n C)) : Enters (pair A B) C := by
  induction n with
  | zero => exact e
  | succ n ih =>
    obtain ⟨_,lower⟩ := NativeBranches.forcedDive _ _ _ _ (by decide : 1<2) e
    exact ih lower

noncomputable def variants (A : Mono) : Nat → List (Tree 1)
  | 0 => []
  | n+1 => real (MarkerRank.stem n A)::variants A n

theorem members {A : Mono} {U : Tree 1} {n : Nat} (h : U∈variants A n) :
    ∃ k<n, U=real (MarkerRank.stem k A) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|inside
    · exact ⟨n,by omega,rfl⟩
    · obtain ⟨k,u,rfl⟩ := ih inside; exact ⟨k,by omega,rfl⟩

theorem width (A : Mono) (n : Nat) : (variants A n).length=n := by
  induction n with | zero => rfl | succ n ih => simp [variants,ih]

theorem legal (A : Mono) (n t : Nat) (fits : A.nodes.length+n≤t) : TreeLegal t (variants A n) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,?_,ih (t+1) (by omega)⟩
    · change (MarkerRank.stem n A).nodes.length≤t
      rw [MarkerRank.stemSize]; omega
    · intro U u cmp
      obtain ⟨k,lt,rfl⟩ := members u
      have cap := CompilerMarkers.embSize ((NativeBranches.exact ..).mpr cmp)
      rw [MarkerRank.stemSize,MarkerRank.stemSize] at cap; omega

theorem convert {α : Type} {R : α → α → Prop} {cost : α → Nat} {P : α → Prop} {t : Nat}
    {xs : List α} (h : Legal R cost t xs) (s : ∀ x∈xs, P x) :
    ∃ ys : List {x // P x}, ys.map Subtype.val=xs ∧
      Legal (fun x y => R x.val y.val) (fun x => cost x.val) t ys := by
  induction xs generalizing t with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons x xs ih =>
    obtain ⟨ys,map,good⟩ := ih h.2.2 (fun y hy => s y (List.mem_cons_of_mem _ hy))
    refine ⟨⟨x,s x (by simp)⟩::ys,by simp [map],h.1,?_,good⟩
    intro z hz; exact h.2.1 z.val (map ▸ List.mem_map_of_mem hz)

/-- Replay of every original suffix move, with the actual q distinct unary
variants and their clocks. -/
theorem replay {P : Tree 1} {h : Nat} (big : 64≤h) (bin : binary P) (small : P.n≤h)
    {rest : List (Tree 1)} (play : TreeLegal (h+1) rest) (avoids : ∀ x∈rest, ¬Nonempty (Embedding P x)) :
    ∃ ys : List (Tree 1), TreeLegal (q h*(h+2)) ys ∧ ys.length=q h*rest.length ∧
      ∀ y∈ys, binary y := by
  let c := BinaryCompiler.compile h (top P) bin (by rw [NativeChildren.full]; exact small)
  let Allowed := {x : Tree 1 // ¬Nonempty (Embedding P x)}
  let code (x : Allowed) := c.code (top x.val)
  let block (x : Allowed) := variants (code x) (q h)
  have no (x : Allowed) : ¬Below (top P) (top x.val) := fun e => x.property (BinaryNative.whole.mp e)
  obtain ⟨rs,map,rsok⟩ := convert play avoids
  have whole := CompilerCore.blockReplay (R:=fun x y : Allowed => Nonempty (Embedding x.val y.val))
      (S:=fun x y : Tree 1 => Nonempty (Embedding x y)) (cost:=fun x => x.val.n) (mass:=Tree.n)
      (q h) block (fun x => width ..) (by
        intro x i at_; change x.val.n≤i at at_; apply legal
        have cap := c.size _ (no x)
        rw [NativeChildren.full] at cap
        have bound := Nat.mul_le_mul_right x.val.n (BinaryBudget.unitBound h big)
        have increase := Nat.mul_le_mul_left (q h) at_
        change (code x).nodes.length+q h≤_
        change BinaryBudget.unit h*x.val.n≤q h*x.val.n at bound
        rw [Nat.mul_succ]; dsimp [code]; omega) (by
        intro x y A inA B inB cmp
        obtain ⟨u,_,rfl⟩ := members inA
        obtain ⟨v,_,rfl⟩ := members inB
        have dive := compose (MarkerRank.intoStem u (code x)) ((NativeBranches.exact ..).mpr cmp)
        obtain ⟨a,b,eq⟩ := c.branching (top x.val)
        change Enters (c.code (top x.val)) _ at dive
        rw [eq] at dive
        have reflected := peel v a b (code y) dive
        exact BinaryNative.whole.mp (c.reflects _ _ (no x) (no y) (eq ▸ reflected))) rsok
  have count := congrArg List.length map
  simp only [List.length_map] at count
  refine ⟨rs.flatMap block,whole.1,by rw [whole.2,count],?_⟩
  intro U hu
  obtain ⟨x,_,b⟩ := List.mem_flatMap.mp hu
  obtain ⟨k,_,rfl⟩ := members b
  apply (BinaryNative.binaryIff _).mpr
  exact fun e => BinaryBudget.binaryStem k (c.binary _ (no x)) ((NativeBranches.exact ..).mpr (BinaryNative.whole.mp e))

set_option exponentiation.threshold 1200
private theorem numeric (h : Nat) (large : 64≤h) : q h*(h+2)≤2^(2^h) := by
  have linear (n : Nat) (n0 : 16≤n) : 16*n+9≤2^n := by
    obtain ⟨k,rfl⟩ : ∃ k, n=16+k := ⟨n-16,by omega⟩
    induction k with
    | zero => decide
    | succ k ih => rw [show 16+(k+1)=16+k+1 by omega,Nat.pow_succ]; omega
  have a := linear (h/2) (by omega)
  have upper : 8*h+1≤2^(h/2) := by omega
  have upper' : h≤2^(h/2) := by omega
  have prod := Nat.mul_le_mul upper' upper
  rw [←Nat.pow_add] at prod
  have cap := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h/2+h/2≤h)
  have base : h+2≤2^h := by
    have inc := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h/2≤h)
    omega
  calc q h*(h+2)=(h+2)^(8*h+1) := (Nat.pow_succ ..).symm
    _ ≤ (2^h)^(8*h+1) := Nat.pow_le_pow_left base _
    _ = 2^(h*(8*h+1)) := (Nat.pow_mul ..).symm
    _ ≤ 2^(2^h) := Nat.pow_le_pow_right (by decide) (Nat.le_trans prod cap)

theorem supplyPays {h : Nat} (large : 64≤h) : q h*(h+2)≤SortedSupply.E 12 h := by
  have growth (k x : Nat) : x≤SortedSupply.E k x := by
    induction k generalizing x with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have power : x≤2^x := by induction x with | zero => decide | succ x step => rw [Nat.pow_succ]; have := Nat.pow_pos (n:=x) (by decide : 0<2); omega
      exact Nat.le_trans power (ih _)
  exact Nat.le_trans (numeric h large) (growth 10 (2^(2^h)))

/-- No nonbinary-only continuation of the pre-cut history can pay for replay.
The cutoff is proved against the actual unrestricted native optimum. -/
theorem excludes {s : Nat} {pre tail : List (Tree 1)} {P : Tree 1}
    (play : TreeLegal s (pre++P::tail)) (longest : (pre++P::tail).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, ¬binary T) (bin : binary P) (large : 64≤s+pre.length)
    {warm : List (Tree 1)} (competitor : TreeLegal s (pre++warm)) (outside : ∀ T∈warm, ¬binary T) :
    s+pre.length+warm.length<q (s+pre.length)*(s+pre.length+2) := by
  let h := s+pre.length
  have after := (splitLegal (xs:=pre) (ys:=P::tail) play).2.1
  obtain ⟨ys,legal,len,all⟩ := replay large bin after.1 after.2.2 after.2.1
  apply Nat.lt_of_not_ge; intro pays
  have ysfit : TreeLegal (s+(pre++warm).length) ys := relax legal (by simp only [List.length_append]; omega)
  have better := DecimalExchange.join competitor ysfit (by
    intro U hu V hv emb; have b := closed emb (all _ hv)
    exact (List.mem_append.mp hu).elim (fun z => first U z b) (fun z => outside U z b))
  have cap := (peakSpec s (fun _ : Tree 1 => True)).2 _ better (fun _ _ => trivial)
  have qpos : 1≤q (s+pre.length) := by unfold q; exact Nat.pow_pos (by omega)
  have funded := Nat.mul_le_mul_right (s+pre.length+2) qpos
  have enough := Nat.mul_le_mul_right tail.length qpos
  simp only [Nat.one_mul] at funded enough
  simp only [List.length_append,List.length_cons,len] at longest cap
  omega

theorem hit {s : Nat} {pre tail : List (Tree 1)} {P : Tree 1}
    (play : TreeLegal s (pre++P::tail)) (longest : (pre++P::tail).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, ¬binary T) (bin : binary P) (large : 2^999≤s+pre.length)
    {Q : Mono} (sz : Q.nodes.length=3) (b : BinaryBudget.BinaryCode Q) (edge : Enters SortedFans.edgeTree Q) :
    ∃ cut∈pre, SortedFans.Ideal Q cut := by
  apply Classical.byContradiction; intro no
  obtain ⟨warm,legal,clock,all⟩ := SortedFans.funded sz b edge _ large
  have prior := (splitLegal (xs:=pre) (ys:=P::tail) play).1
  have extend := DecimalExchange.join prior legal (by
    intro X hx Y hy; rintro ⟨emb⟩
    exact no ⟨X,hx,SortedFans.downward emb (all Y hy).1⟩)
  have base : 64≤s+pre.length := by omega
  have limit := excludes play longest first bin base extend (fun X hx => (all X hx).2)
  have pay := supplyPays base
  omega

theorem bothHits {s : Nat} {pre tail : List (Tree 1)} {P : Tree 1}
    (play : TreeLegal s (pre++P::tail)) (longest : (pre++P::tail).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, ¬binary T) (bin : binary P) (large : 2^999≤s+pre.length) :
    (∃ cut∈pre, SortedFans.Ideal SortedFans.cherry cut) ∧ (∃ cut∈pre, SortedFans.Ideal SortedFans.path3 cut) :=
  ⟨hit play longest first bin large SortedFans.cherrySize SortedFans.binaryCherry SortedFans.edgeCherry,
   hit play longest first bin large SortedFans.path3Size SortedFans.binaryPath SortedFans.edgePath⟩

#print axioms bothHits
end BinaryFunding
