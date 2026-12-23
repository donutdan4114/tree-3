import TreeThree.BoostNext

/-! Use arbitrary terminal tags, with an extra four-way marker available
above an arbitrarily long chain of three-way markers. -/
namespace TreeThree.DiagonalNext
open NativeBranches (graft real Enters constructorLaw)
open FundingShapes
open EChain (tag)
open DGoal (Safe)
open DModel (Limited limitedTag limitedNode)
open EJ (Has into rootChild)
open SafePair (data represent)
open SafeGrowth (Low)
open Small (E)


open SafeMark (forkSize forkLimited left right lift)
variable {i j h m k : Nat} {X Y A B : Small.Bi} {x y a b t u : Bi}

def spike (k : Nat) (x : Bi) := graft C (fun _ : Fin k => x)
def mark : Nat → Bi
  | 0 => tag 2
  | i+1 => spike 3 (spike 1 (mark i))
def H := spike 4 (mark 0)
def R := spike 4 H

theorem spikeSize (k : Nat) (x : Bi) :
    (spike k x).nodes.length = k*x.nodes.length + 1 := by
  rw [spike,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_const,List.sum_replicate_nat]
  omega

theorem contains {k : Nat} (pos : 0 < k) (t : Bi) : Enters t (spike k t) :=
  rootChild (a:=fun _ : Fin k => t) ⟨0,pos⟩

theorem earlier (i : Nat) : Enters (mark i) (mark (i+1)) :=
  into (contains (by decide : 0 < 1) _) (contains (by decide : 0 < 3) _)

theorem restricted (k : Nat) (ht : Limited t) : Limited (spike k t) :=
  limitedNode (fun _ => ht)

theorem limited (i : Nat) : Limited (mark i) := by
  induction i with
  | zero => exact limitedTag (Nat.le_refl _)
  | succ i ih => exact restricted _ (restricted _ ih)

theorem noSmall (low : m < k) {f : Fin m → Bi}
    (each : ∀ i, ¬ Enters (spike k t) (f i)) : ¬ Enters (spike k t) (graft C f) := by
  intro cmp
  obtain ⟨j,dive⟩ := NativeBranches.forcedDive _ _ _ _ low cmp
  exact each j dive

theorem noH (i : Nat) : ¬ Enters H (mark i) := by
  induction i with
  | zero =>
    intro cmp
    have le := EChain.mono cmp
    rw [H,spikeSize] at le
    omega
  | succ i ih =>
    rw [mark,spike,spike]
    exact noSmall (by decide : 3 < 4) (fun _ => noSmall (by decide : 1 < 4) (fun _ => ih))

def arms (t : Bi) (n : Nat) (x : Bi) (i : Fin (n+1)) : Bi := if i = Fin.last n then x else t

def frame (t : Bi) (n : Nat) (x : Bi) := graft C (arms t n x)

theorem frameArity (n : Nat) (x : Bi) :
    (StandardTree.branches (BinaryNative.top (real (frame t n x)))).length = n+1 :=
  Capacity.graftLength C (arms t n x)

theorem frameSize (n : Nat) (x : Bi) :
    (frame t n x).nodes.length = x.nodes.length + n*t.nodes.length + 1 := by
  rw [frame,GoucherSize.sizeGraft]
  rw [List.finRange,List.map_ofFn,List.ofFn_succ']
  simp only [Function.comp_def,arms,
    Fin.castSucc_ne_last,if_false,if_true,List.concat_eq_append,List.sum_append,
    List.ofFn_const,List.sum_replicate_nat,List.sum_cons,List.sum_nil]
  omega

theorem frameLimited (ht : Limited t) (n : Nat) {x : Bi} (h : Limited x) : Limited (frame t n x) := by
  apply limitedNode
  intro i
  unfold arms
  split
  · exact h
  exact ht

theorem frameTag {n : Nat} (pos : 0 < n) (x : Bi) : Enters (t) (frame t n x) := by
  have e := rootChild (a:=arms t n x) (Fin.castSucc (⟨0,pos⟩ : Fin n))
  rw [arms,if_neg (Fin.castSucc_ne_last _)] at e
  exact e

theorem insert (n : Nat) (x : Bi) : Enters x (frame t n x) := by
  have e := rootChild (a:=arms t n x) (Fin.last n)
  rw [arms,if_pos rfl] at e
  exact e

theorem cancel {n : Nat} {x y : Bi} (e : Enters (frame t n x) (frame t n y)) :
    Enters x y := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have hx := sub (Fin.last n)
    simp only [arms,if_true] at hx
    split at hx
    · exact hx
    next moved =>
      obtain ⟨j,eq⟩ := Finite.surjective_of_injective (f:=f) (fun {_ _} => inj _ _) (Fin.last n)
      have hj := sub j
      have ne : j ≠ Fin.last n := by rintro rfl; exact moved eq
      rw [eq,arms,if_neg ne,arms,if_pos rfl] at hj
      exact into hx hj
  · change Enters (frame t n x) (arms t n y i) at dive
    rw [arms] at dive
    split at dive
    · exact into (insert n x) dive
    next ne =>
      have pos : 0 < n := by omega
      have size := EChain.mono dive
      rw [frameSize] at size
      have := Nat.le_mul_of_pos_left t.nodes.length pos
      omega



theorem tagged (m : Nat) (t x : Bi) : Enters (spike m t) (frame t m x) := by
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,Fin.castSucc,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=m+1)) e),?_⟩
  intro i
  rw [arms,if_neg (Fin.castSucc_ne_last _)]
  exact EChain.self _

theorem noFork (big : 2 < k) (l : ¬Enters (spike k t) x)
    (r : ¬Enters (spike k t) y) : ¬Enters (spike k t) (fork C x y) := by
  intro e
  obtain ⟨i,dive⟩ := NativeBranches.forcedDive _ _ _ _ big e
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact l dive
  exact r dive

theorem noFrame (big : 2 ≤ k) (no : ¬ Enters u t) (abs : ¬ Enters (spike k u) x)
    (m : Nat) : ¬ Enters (spike k u) (frame t m x) := by
  have sub {j : Fin (m+1)} (e : Enters u (arms t m x j)) : j = Fin.last m := by
    by_contra ne
    rw [arms,if_neg ne] at e
    exact no e
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨i,dive⟩
  · have same := (sub (hit ⟨0,by omega⟩)).trans (sub (hit ⟨1,by omega⟩)).symm
    have := congrArg Fin.val (inj _ _ same)
    contradiction
  have eq := sub (into (contains (by omega : 0 < k) _) dive)
  change Enters (spike k u) (arms t m x i) at dive
  rw [arms,if_pos eq] at dive
  exact abs dive

noncomputable def box (t : Bi) (m : Nat) (X A : Small.Bi) :=
  real (fork C (frame t m (data X)) (data A))

theorem fee (hx : Safe X) (ha : Safe A) :
    (box t m X A).n = X.n + A.n + (m*t.nodes.length + 2) := by
  change (fork C (frame t m (data X)) (data A)).nodes.length = _
  rw [forkSize,frameSize,data,data,DModel.size hx.1.1,DModel.size ha.1.1]
  omega

theorem good (ht : Limited t) (hx : Safe X) (ha : Safe A) : Safe (box t m X A) :=
  DModel.safe (into (represent ha).1 (right _ _))
    (forkLimited (frameLimited ht _ (represent hx).2) (represent ha).2)

theorem nativeOrder (free : ¬ Enters (spike m t) b)
    (e : Enters (fork C (frame t m x) a) (fork C (frame t m y) b)) :
    Enters x y ∧ (x.nodes.length = y.nodes.length → Enters a b) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have l := sub 0
    have r := sub 1
    have first : f 0 = 0 := by
      rcases EJPrelude.twoCases (f 0) with h|h
      · exact h
      rw [h] at l
      exact (free (into (tagged _ _ x) l)).elim
    have next : f 1 = 1 := by
      rcases EJPrelude.twoCases (f 1) with h|h
      · have := inj _ _ (first.trans h.symm)
        contradiction
      exact h
    rw [first] at l
    rw [next] at r
    exact ⟨cancel l,fun _ => r⟩
  rcases EJPrelude.twoCases i with rfl|rfl
  · change Enters (fork C (frame t m x) a) (frame t m y) at dive
    refine ⟨cancel (into (left _ _) dive),?_⟩
    intro eq
    have le := EChain.mono dive
    rw [forkSize,frameSize,frameSize] at le
    omega
  exact (free (into (tagged _ _ x) (into (left _ _) dive))).elim

theorem order (hx : Safe X) (hy : Safe Y) (ha : Safe A) (hb : Safe B)
    (free : ¬ Enters (spike m t) (data B)) (e : E (box t m X A) (box t m Y B)) : E X Y ∧ (X=Y → E A B) := by
  obtain ⟨l,r⟩ := nativeOrder (x:=data X) (y:=data Y) (a:=data A) free
    ((NativeBranches.exact ..).mpr e)
  exact ⟨lift hx hy l,fun eq => lift ha hb (r (by rw [eq]))⟩


end TreeThree.DiagonalNext
