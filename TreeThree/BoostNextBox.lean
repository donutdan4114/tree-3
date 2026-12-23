import TreeThree.SafeBoost

/-! At level h, the frame has 2h+1 tags. Its root separates it
from level h, but remains safe at level h+1. -/
namespace TreeThree.BoostNext
open NativeBranches (graft real Enters constructorLaw)
open FundingShapes
open EChain (tag)
open DGoal (Safe)
open EJ (into rootChild)
open SafePair (data represent)
open SafeGrowth (Low)
open SafeMark (frame frameSize frameLimited forkLimited forkSize arms left insert lift cancel)
open Small (E)

def width (h : Nat) := 2*h+1
def price (h : Nat) := 3*width h + 2
def signal (h : Nat) := graft C (fun _ : Fin (width h) => tag 2)

def Q := graft C (fun _ : Fin 3 => signal 0)

def Clear (T : Small.Bi) := Safe T ∧ ¬ E (real Q) T

def stage : Nat → Small.Bi → Prop
  | 0 => Low
  | h+1 => fun T => Clear T ∧ ¬ E (real (signal (h+1))) T

variable {i h : Nat} {X Y A B : Small.Bi} {x y a b : Bi}

theorem safe (hx : stage h X) : Safe X := by
  cases h with
  | zero => exact hx.1
  | succ _ => exact hx.1.1

theorem hasTag (h : Nat) : Enters (tag 2) (signal h) :=
  rootChild (a:=fun _ : Fin (width h) => tag 2) ⟨0,Nat.succ_pos _⟩

theorem rootQ : Enters (signal 0) Q :=
  rootChild (a:=fun _ : Fin 3 => signal 0) 0

theorem clear (hx : stage h X) : Clear X := by
  cases h with
  | zero =>
    refine ⟨hx.1,?_⟩
    rintro ⟨f⟩
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp (into (hasTag 0) rootQ)
    exact hx.2 ⟨f.comp g⟩
  | succ _ => exact hx.1

theorem noQ (hx : Clear X) : ¬ Enters Q (data X) := by
  intro e
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨g⟩ := (DModel.original hx.1.1.1).2
  exact hx.2 ⟨g.comp f⟩

theorem tagged (h : Nat) (x : Bi) : Enters (signal h) (frame (width h) x) := by
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,Fin.castSucc,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=width h+1)) e),?_⟩
  intro i
  rw [arms,if_neg (Fin.castSucc_ne_last _)]
  exact EChain.self _

theorem free (hx : stage h X) : ¬ E (real (signal h)) X := by
  cases h with
  | zero =>
    rintro ⟨f⟩
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp (hasTag 0)
    exact hx.2 ⟨f.comp g⟩
  | succ _ => exact hx.2

theorem forbidden (hx : stage h X) : ¬ Enters (signal h) (data X) := by
  intro e
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨g⟩ := (DModel.original (safe hx).1.1).2
  exact free hx ⟨g.comp f⟩

theorem increase (le : i ≤ h) (hx : stage i X) : stage h X := by
  cases h with
  | zero =>
    rw [show i = 0 by omega] at hx
    exact hx
  | succ h =>
    refine ⟨clear hx,?_⟩
    have e : Enters (signal i) (signal (h+1)) := by
      have c : width i ≤ width (h+1) := by unfold width; omega
      exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.castLE c,
        fun _ _ e => Fin.ext (congrArg (Fin.val (n:=width (h+1))) e),fun _ => EChain.self _⟩)
    rintro ⟨f⟩
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp e
    exact free hx ⟨f.comp g⟩

private theorem noSmall {m : Nat} (low : m < width h) {f : Fin m → Bi}
    (each : ∀ i, ¬ Enters (signal h) (f i)) : ¬ Enters (signal h) (graft C f) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,g,inj,_⟩|⟨j,dive⟩
  · exact Nat.not_le_of_lt low (NativeChildren.finiteInjection g inj)
  exact each j dive

private theorem signalSize (h : Nat) : 3 < (signal h).nodes.length := by
  have cmp : Enters (frame (2*h) (tag 2)) (signal h) := by
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,id,fun _ _ e => e,?_⟩
    intro i
    simp only [arms,ite_self]
    exact EChain.self _
  have le := EChain.mono cmp
  rw [frameSize,EChain.tagSize] at le
  omega

private theorem sub {j : Fin (i+1)} (e : Enters (signal 0) (arms i x j)) :
    j = Fin.last i := by
  rw [arms] at e
  split at e
  · assumption
  have le := EChain.mono e
  rw [EChain.tagSize] at le
  exact (Nat.not_le_of_lt (signalSize _) le).elim

private theorem noInside (hx : Clear X) (m : Nat) : ¬ Enters Q (frame m (data X)) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨i,dive⟩
  · have same := (sub (hit 0)).trans (sub (hit 1)).symm
    exact (by decide : (0 : Fin 3) ≠ 1) (inj _ _ same)
  have eq := sub (into rootQ dive)
  change Enters Q (arms m (data X) i) at dive
  rw [arms,if_pos eq] at dive
  exact noQ hx dive

theorem noFork (l : ¬Enters Q x) (r : ¬Enters Q y) : ¬ Enters Q (fork C x y) := by
  intro e
  obtain ⟨i,dive⟩ := NativeBranches.forcedDive _ _ _ _ (by decide : 2 < 3) e
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact l dive
  exact r dive

private theorem noFrame (hx : stage (h+1) X) :
    ¬ Enters (signal (h+1)) (frame (width h) (data X)) := by
  apply noSmall (by unfold width; omega)
  intro i
  rw [arms]
  split
  · exact forbidden hx
  intro e
  have le := EChain.mono e
  rw [EChain.tagSize] at le
  exact Nat.not_le_of_lt (signalSize _) le

noncomputable def box (h : Nat) (X A : Small.Bi) :=
  real (fork C (frame (width h) (data X)) (data A))

theorem fee (hx : stage (h+1) X) (ha : stage h A) :
    (box h X A).n = X.n + A.n + price h := by
  change (fork C (frame (width h) (data X)) (data A)).nodes.length = _
  rw [forkSize,frameSize,data,data,DModel.size (safe hx).1.1,DModel.size (safe ha).1.1]
  unfold price
  omega

theorem good (hx : stage (h+1) X) (ha : stage h A) : stage (h+1) (box h X A) := by
  refine ⟨⟨DModel.safe (into (represent (safe ha)).1 (SafeMark.right _ _))
    (forkLimited (frameLimited _ (represent (safe hx)).2) (represent (safe ha)).2),?_⟩,?_⟩
  · exact fun e => noFork (noInside (clear hx) _) (noQ (clear ha)) ((NativeBranches.exact ..).mpr e)
  intro e
  apply noSmall (h:=h+1) (m:=2) (by unfold width; omega)
    (f:=fun i => if i.val=0 then frame (width h) (data X) else data A) _ ((NativeBranches.exact ..).mpr e)
  intro i
  dsimp only
  split
  · exact noFrame hx
  exact forbidden (increase (Nat.le_succ _) ha)

theorem nativeOrder (free : ¬ Enters (signal h) b)
    (e : Enters (fork C (frame (width h) x) a) (fork C (frame (width h) y) b)) :
    Enters x y ∧ (x.nodes.length = y.nodes.length → Enters a b) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have l := sub 0
    have r := sub 1
    have first : f 0 = 0 := by
      rcases EJPrelude.twoCases (f 0) with h|h
      · exact h
      rw [h] at l
      exact (free (into (tagged _ x) l)).elim
    have next : f 1 = 1 := by
      rcases EJPrelude.twoCases (f 1) with h|h
      · have := inj _ _ (first.trans h.symm)
        contradiction
      exact h
    rw [first] at l
    rw [next] at r
    exact ⟨cancel l,fun _ => r⟩
  rcases EJPrelude.twoCases i with rfl|rfl
  · change Enters (fork C (frame (width h) x) a) (frame (width h) y) at dive
    refine ⟨cancel (into (left _ _) dive),?_⟩
    intro eq
    have le := EChain.mono dive
    rw [forkSize,frameSize,frameSize] at le
    omega
  exact (free (into (tagged _ x) (into (left _ _) dive))).elim

theorem order (hx : stage (h+1) X) (hy : stage (h+1) Y) (ha : stage h A) (hb : stage h B)
    (e : E (box h X A) (box h Y B)) : E X Y ∧ (X=Y → E A B) := by
  obtain ⟨l,r⟩ := nativeOrder (x:=data X) (y:=data Y) (a:=data A) (forbidden hb)
    ((NativeBranches.exact ..).mpr e)
  exact ⟨lift (safe hx) (safe hy) l,fun eq => lift (safe ha) (safe hb) (r (by rw [eq]))⟩

#print axioms good
#print axioms order
end TreeThree.BoostNext
