import TreeThree.LadderReflect

/-! Replay any D-sequence excluding a sufficiently small low pattern,
starting after the common preliminary sequence. -/
namespace TreeThree.Ladder
open NativeBranches FundingShapes
open DModel (Obj raw Limited view)
open Small (E)
open EChain (tag)
open TreeResearch GlobalExchange

private theorem subTag {X Y : Bi}
    (h : Alphabet.fits (Patterns.realize X) (Patterns.realize Y) = true) :
    Enters X Y := by
  rw [Patterns.realize_eq,Patterns.realize_eq] at h
  exact (NativeBranches.exact ..).mpr (Alphabet.fits_iff.mp h)

theorem initial (x : Obj) (no : ¬ Enters (tag 2) (raw x)) : Limited (raw x) := by
  induction x with
  | bare => exact DModel.limitedTag (k:=0) (by decide)
  | blue X free =>
    refine ⟨DModel.clean _,?_,fun e => no (EJ.into ?_ e),fun e => no (EJ.into ?_ e)⟩
    · intro e
      obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
      exact free (EJ.into (EJ.hasRoot _) dive)
    · exact subTag (by decide +kernel)
    exact subTag (by decide +kernel)
  | one xs ih =>
    apply DModel.limitedNode
    intro i
    exact ih i (fun e => no (EJ.into e (EJ.rootChild (a:=fun j => raw (xs j)) i)))

def seed : Scheme where
  r := tag 2
  v := tag 2
  fee := 1
  code := raw
  hit := EJ.hasRoot _
  safe := DModel.limitedTag (by decide)
  cost x := by simp
  avoid _ e := e
  good := initial
  reflects _ _ _ _ e := e

theorem embedCopies {u t c extra : Nat} {P : Opening.Game} (f : Nat → Small.Bi → Small.Bi)
    (room : c*t + extra ≤ u)
    (fee : ∀ T, P T → ∀ d < c, (f d T).n ≤ c*T.n + extra)
    (grow : ∀ T, P T → ∀ d e, d < e → e < c → (f d T).n < (f e T).n)
    (reflect : ∀ S, P S → ∀ T, P T → ∀ d < c, ∀ e < c,
      E (f d S) (f e T) → E S T)
    (good : ∀ T, P T → ∀ d < c, DGoal.Safe (f d T)) :
    c * peak t P ≤ peak u DGoal.Safe := by
  obtain ⟨xs,ok,allow,len⟩ := (peakSpec t P).1
  obtain ⟨ys,leg,size,src⟩ := ECopies.replay id f ok allow room fee grow reflect
  rw [List.map_id] at leg
  have h := (peakSpec u DGoal.Safe).2 _ leg (by
    intro Y m
    obtain ⟨T,hT,d,hd,rfl⟩ := src Y m
    exact good T (allow T hT) d hd)
  rw [size,len] at h
  exact h

variable [Width]

noncomputable def stage : Nat → Scheme
  | 0 => seed
  | k+1 => next (stage k)

def obstruction : Nat → Bi
  | 0 => tag 2
  | k+1 => fan (width+2) (obstruction k)

theorem stageR (k : Nat) : (stage k).r = obstruction k := by
  induction k with
  | zero => rfl
  | succ k ih => change fan (width+2) (stage k).r = fan (width+2) (obstruction k); rw [ih]

def bill : Nat → Nat × Nat
  | 0 => (3,1)
  | k+1 => (1+(width+4)*(bill k).1,(bill k).2 + (1+(width+3)*((bill k).1+1)))

theorem total (k : Nat) :
    ((stage k).v.nodes.length,(stage k).fee) = bill k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((fan (width+4) (stage k).v).nodes.length,(stage k).fee+charge (stage k).v) = _
    rw [bill,←ih,fanSize]
    rfl

noncomputable def image (s : Scheme) (d : Nat) (T : Small.Bi) :=
  real (stem C d (build s (view T)))

private theorem peel (s : Scheme) (x : Obj) (Y : Bi) (e : Nat)
    (h : Enters (build s x) (stem C e Y)) : Enters (build s x) Y := by
  induction e with
  | zero => exact h
  | succ e ih =>
    apply ih
    rw [FundingShapes.stem] at h
    cases x <;> rw [build] at h ⊢ <;>
      exact (forcedDive _ _ _ _ (arity _ _ _) h).choose_spec

theorem replay {k u t c : Nat} {P : Opening.Game} (cash : (bill (k+1)).2 ≤ c)
    (room : c*t + c ≤ u)
    (admitD : ∀ T, P T → Opening.after Small.hit OpeningHC.D T)
    (avoid : ∀ T, P T → ¬ Enters (obstruction (k+1)) (raw (view T))) :
    c*peak t P ≤ peak u DGoal.Safe := by
  let s := stage k
  have good {T} (h : P T) : Pass s (view T) := by
    change ¬ Enters (stage (k+1)).r _
    rw [stageR]
    exact avoid _ h
  have size (d T) : (image s d T).n = (build s (view T)).nodes.length + d :=
    EJ.padded _ _
  refine embedCopies (image s) room ?_ ?_ ?_ ?_
  · intro T h d le
    have cap : s.fee + charge s.v ≤ c := by
      rw [←total] at cash
      exact cash
    have b := buildCost s (view T)
    rw [DModel.size (admitD _ h)] at b
    rw [size]
    exact Nat.add_le_add (b.trans (Nat.mul_le_mul_right _ cap)) le.le
  · intro T _ d e lt _
    rw [size,size]
    omega
  · intro S hs T ht d _ e _ cmp
    have bare := peel s (view S) (build s (view T)) e
      (EJ.into (EJ.embedStem _ d) ((NativeBranches.exact ..).mpr cmp))
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp (reflect s _ _ (good hs) (good ht) bare)
    obtain ⟨f⟩ := (DModel.original (admitD S hs)).1
    obtain ⟨u⟩ := (DModel.original (admitD T ht)).2
    exact ⟨u.comp (g.comp f)⟩
  intro T h d _
  exact DModel.safe (EJ.into (EJ.into s.hit (marked s (view T))) (EJ.embedStem _ d))
    (DModel.limitedStem (protect s _ (good h)).1 d)

#print axioms replay
end TreeThree.Ladder
