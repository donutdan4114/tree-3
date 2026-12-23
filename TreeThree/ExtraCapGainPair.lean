import TreeThree.ExtraCapGainRoot

/-! The second gain has a separate comb block for each spare unit of
allowance. The first arm is the old noncomb, with a decreasing number
of unary ancestors. -/
namespace TreeThree.ExtraCap.Gain
open TreeResearch GlobalExchange
open NativeComb (Mono compose ident)
open NativeBranches (Enters real)
open CompilerMarkers (embSize enterChild pair pairKids pairLaw sizePair)
open BinarySplit (low)
open CombLevels (Full)
open FinalLines (E comp)
open NativeAddresses (present)
open MarkerRank (stem intoStem stemSize)
open Cascade (close)

noncomputable def box (X : Tree 1) (k : Nat) (Y : Tree 1) :=
  real (pair (stem k (present X)) (present Y))

theorem boxSize (X : Tree 1) (k : Nat) (Y : Tree 1) :
    (box X k Y).n = X.n + k + 1 + Y.n := by
  change (pair (stem k (present X)) (present Y)).nodes.length = _
  rw [sizePair,stemSize,NativeAddresses.size,NativeAddresses.size]; omega

variable {X Y Z : Tree 1} {k l : Nat}

private theorem first (a b : Mono) : Enters a (pair a b) :=
  enterChild a (pairKids a b) 0 (ident _)

private theorem second (a b : Mono) : Enters b (pair a b) :=
  enterChild b (pairKids a b) 1 (ident _)

theorem contains (X : Tree 1) (k : Nat) (Y : Tree 1) : E X (box X k Y) :=
  comp (BinReplay.forward X) ((NativeBranches.exact ..).mp (compose (intoStem k _) (first _ _)))

theorem inside (x : low X) (y : Full Y) (k : Nat) : low (box X k Y) := by
  refine ⟨BinReplay.nativeBinary (BinaryBudget.binaryPair
    (BinaryBudget.binaryStem k (BinReplay.codeBinary x.1))
    (BinReplay.codeBinary (BinarySplit.binaryOfFull y))),?_⟩
  exact fun h => x.2 (OuterReserveIdeal.downward _ _ (contains ..) h)

theorem priority (x : low X) (z : Full Z) (e : E (box X k Y) (box X l Z)) :
    k ≤ l ∧ (k = l → E Y Z) := by
  have no : ¬ E X Z := fun h => x.2 (OuterReserveIdeal.downward _ _ h z)
  have miss : ¬ Enters (stem k (present X)) (present Z) :=
    fun h => no (BinReplay.see (compose (intoStem k _) h))
  rcases (pairLaw ..).mp ((NativeBranches.exact ..).mpr e) with ⟨p,q⟩|⟨p,_⟩|p|p
  · have sz := embSize p
    rw [stemSize,stemSize] at sz
    exact ⟨by omega,fun _ => BinReplay.see q⟩
  · exact (miss p).elim
  · have sz := embSize p
    rw [sizePair,stemSize,stemSize] at sz
    exact ⟨by omega,fun e => by omega⟩
  exact (miss (compose (first _ _) p)).elim

theorem same (X : Tree 1) (k : Nat) (Y Z : Tree 1)
    (e : E (box X k Y) (box X k Z)) : E Y Z := by
  rcases (pairLaw ..).mp ((NativeBranches.exact ..).mpr e) with ⟨_,h⟩|⟨a,b⟩|p|p
  · exact BinReplay.see h
  · exact BinReplay.see (compose b a)
  · have sz := embSize p
    rw [sizePair] at sz
    omega
  exact BinReplay.see (compose (second _ _) p)

def gain : Nat → Nat → Nat
  | 0, s => s
  | k+1, s => gain k (close s + 1)

theorem enough (k s : Nat) : k+s ≤ gain k s := by
  induction k generalizing s with
  | zero => simp [gain]
  | succ k ih =>
    rw [gain]
    have := ih (close s + 1)
    have := ClockMath.closeLarge s
    omega

theorem nest (x : low X) {t : Nat} (sz : X.n ≤ t) (k s : Nat) :
    ∃ xs, TreeLegal (t+k+s) xs ∧ t+k+s+xs.length = t+gain k s ∧
      ∀ y∈xs, ∃ i<k, ∃ z, Full z ∧ y = box X i z := by
  induction k generalizing s with
  | zero => exact ⟨[],trivial,by simp [gain],by simp⟩
  | succ k ih =>
    obtain ⟨words,ok,_,len⟩ := Layers.blocks 0 (Layers.top s+1) s
    let ys := words.map CombLevels.tree
    have allow (y) (m : y∈ys) : Full y := by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
      exact ⟨w,CombLevels.canonical w⟩
    have lenY : s + ys.length = close s := by rw [show ys.length = words.length from List.length_map _]; exact len
    have play : TreeLegal (t+(k+1)+s) (ys.map (box X k)) := by
      rw [show t+(k+1)+s = s+(t+k+1) by omega]
      apply DecimalExchange.additiveReplay (f:=box X k) (same X k) _ ok
      intro y; rw [boxSize]; omega
    obtain ⟨zs,tail,num,match_⟩ := ih (close s+1)
    have clock : t+(k+1)+s+(ys.map (box X k)).length = t+k+(close s+1) := by
      rw [List.length_map]; omega
    refine ⟨_,DecimalExchange.join play (ys:=zs) (by rw [clock]; exact tail) ?_,?_,?_⟩
    · intro y m z h e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨i,lt,v,f,rfl⟩ := match_ z h
      exact Nat.not_le_of_gt lt (priority x f e).1
    · rw [List.length_append,←Nat.add_assoc,clock,num,gain]
    intro y m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
      exact ⟨k,by omega,u,allow _ h,rfl⟩
    obtain ⟨i,h,z,f,rfl⟩ := match_ y m
    exact ⟨i,by omega,z,f,rfl⟩

theorem moreLow {t : Nat} (fit : 5 ≤ t) (k s : Nat) :
    LowFork.finish t + gain k s ≤ LowFork.finish (t+k+s) := by
  obtain ⟨xs,ok,adm,len⟩ := (peakSpec t low).1
  cases xs with
  | nil =>
    let w := real NativeComb.leaf
    have inside : low (LowFork.code w) := LowFork.inside (BinReplay.nativeBinary BinaryBudget.binaryLeaf)
    have play : TreeLegal t [LowFork.code w] := by
      refine ⟨?_,by simp,trivial⟩
      rw [LowFork.size]; exact fit
    have h := (peakSpec t low).2 _ play (List.forall_mem_cons.mpr ⟨inside,by simp⟩)
    rw [←len] at h; contradiction
  | cons X xs =>
    have x := adm X (.head _)
    obtain ⟨ys,g,num,items⟩ := nest x ok.1 k s
    have joined := DecimalExchange.join g (ys:=X::xs) (relax ok (by omega)) (by
      intro y m z h e
      obtain ⟨i,_,u,_,rfl⟩ := items y m
      rcases List.mem_cons.mp h with rfl|h
      · have size := ProfileTrees.mono e
        rw [boxSize] at size
        omega
      exact ok.2.1 z h (comp (contains X i u) e))
    have cap := (peakSpec (t+k+s) low).2 _ joined (by
      intro y m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨i,_,u,f,rfl⟩ := items y m
        exact inside x f _
      exact adm _ m)
    rw [List.length_append,len] at cap
    unfold LowFork.finish; omega

#print axioms moreLow
end TreeThree.ExtraCap.Gain
