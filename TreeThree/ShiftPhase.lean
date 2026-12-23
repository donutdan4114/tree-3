import TreeThree.RowShift
import TreeThree.SafeBoost
import TreeThree.Ternary
import TreeThree.ClockMath
import TreeThree.LowFork

/-! A fixed opening already contains a pure blue witness. Thus
the pure green game can be separated even at a shifted starting turn.
The pruning and warmup argument adapts MultiGlobal.oversized. -/
namespace TreeThree.ShiftPhase
open TreeResearch GlobalExchange MultiOrder
open StandardTree (Permit)
open Small (Bi E hit)
open MustPlay (remaining)
open OpeningLift (anyTree)
open FundingShapes (B C unary leaf)
open NativeBranches (real Enters)
open DGoal (Safe)
open Seven (permit)

variable {p Y p' Y' : Bi} {w v : FundingShapes.Bi} {t : Nat}

private def pad := [T5.high (EChain.tag 2),T5.pair (EChain.tag 2) (leaf B),
  T5.pair (EChain.tag 2) (leaf C)]

private theorem funding : 124 ≤ peak 5 Safe := by
  have ready : TreeLegal 5 (pad.map real) ∧
      ∀ T ∈ pad.map real, Safe T ∧ E (real (EChain.tag 2)) T := by
    unfold pad
    simp only [List.map_cons,List.map_nil,←Patterns.realize_eq]
    have checks := OpeningOffset.checked (q:=OpeningHC.D) (t:=5)
      (front:=pad.map Patterns.realize) (by decide +kernel)
    refine ⟨checks.1,fun T h => ⟨⟨⟨checks.2 T h,?_⟩,?_⟩,?_⟩⟩
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> unfold E <;> rw [←Alphabet.fits_iff] <;> decide +kernel
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 8 SafeGrowth.Low).1
  have joined := DecimalExchange.join ready.1 ok (by
    intro X m T k e
    exact (all T k).2 (ProfileTrees.law.trans (ready.2 X m).2 e))
  have b := (peakSpec 5 Safe).2 _ joined (fun T h =>
    (List.mem_append.mp h).elim (fun m => (ready.2 T m).1) (fun m => (all T m).1))
  have z := SafeBoost.baseSize.trans SafeSeed.seed
  rw [List.length_append,len] at b
  omega

private theorem setup {a z y : FundingShapes.Bi} {q : Bi} (r : SixClass.Row p (real (unary B y)) z)
    (s : T5.Setup p q a z y) (side : p = DGoal.F ∨ p = DGoal.L)
    (other : q = DGoal.F ∨ q = DGoal.L) :
    124 ≤ peak 4 (permit hit p (real (unary B y)) z 0 0) := by
  have inc {T : Bi} (h : Safe T) {X : Bi} (f : X = DGoal.F ∨ X = DGoal.L) : ¬ E X T :=
    f.elim (fun e => e.symm ▸ h.1.2) (fun e => e.symm ▸ h.2)
  have no {T : Bi} (h : Safe T) : ¬ E (real z) T := fun e =>
    inc h other (ProfileTrees.law.trans s.require e)
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 5 Safe).1
  have play : TreeLegal 4 (real z :: xs) := ⟨s.size.le,fun X m => no (all X m),ok⟩
  have cap := (peakSpec 4 (permit hit p (real (unary B y)) z 0 0)).2 _ play (by
    intro T m
    rcases List.mem_cons.mp m with rfl|m
    · have b : (real z).n=4 := s.size
      have e : (real (unary B y)).n = 5 := s.long
      have f := SixClass.doubleSize s.size
      have g := (Seven.valid r 0 0).2
      refine ⟨⟨⟨(T5.readyAt s s.tag (EChain.self z)).1,?_⟩,?_⟩,?_⟩
      all_goals intro cmp; have := ProfileTrees.mono cmp; omega
    have h := all _ m
    have pull {A} (cmp : Enters z A) : ¬ E (real A) T := fun e =>
      no h (ProfileTrees.law.trans ((NativeBranches.exact ..).mp cmp) e)
    exact ⟨⟨⟨⟨h.1.1,inc h side⟩,pull s.contains⟩,
      pull (EJ.into (SevenArms.up z) (SevenArms.up _))⟩,pull (MixedOrder.main _)⟩)
  have := funding
  rw [List.length_cons,len] at cap
  omega

theorem capital (r : Shift.Order p Y w) (large : 4 ≤ t) :
    128 ≤ t+peak t (permit hit p Y (unary B w) 0 0) := by
  have h : 124 ≤ peak 4 (permit hit p Y (unary B w) 0 0) := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact setup SixClass.chains T5.chain (.inl rfl) (.inr rfl)
    exact setup SixClass.stars T5.stars (.inr rfl) (.inl rfl)
  exact Nat.add_le_add large (h.trans (FundingTail.peakMono _ large))

variable {front pre rest : List Bi} {S y : Bi}

private theorem doubling (ok : TreeLegal t pre) (allowed : Permit (remaining hit front) pre)
    (mark : remaining hit front S) (survives : ∀ X ∈ pre, ¬ E X S) (big : t+pre.length≤S.n) :
    2*(t+pre.length) ≤ t+peak t (remaining hit front) := by
  classical
  obtain ⟨v,hv⟩ := Classical.not_forall.mp mark.1
  obtain ⟨xs,play,len,all⟩ := MarkedPruning.descending (c := S.colour v) ⟨v,rfl⟩ _ big
  have good := DecimalExchange.join ok play (by
    intro x hx y hy e
    exact survives x hx (ProfileTrees.law.trans e (all y hy).2.2))
  have bound := (peakSpec t (remaining hit front)).2 _ good (by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact allowed x a
    obtain ⟨u,hu⟩ := (all x b).2.1
    exact ⟨fun m => hv (hu.symm.trans (m u)),fun X mem e =>
      mark.2 X mem (ProfileTrees.law.trans e (all x b).2.2)⟩)
  rw [List.length_append,len] at bound
  omega

private theorem early {W : Nat} (fund : 128 ≤ W)
    (post : TreeLegal (t+pre.length) (y::rest)) (pureY : Only 1 y)
    (avoidsB : ∀ T ∈ rest, ¬ E OpeningHC.D.1 T)
    (doubled : 2*(t+pre.length) ≤ W) :
    t+(pre++y::rest).length ≤ W+peak W (fun _ : Tree 1 => True) := by
  classical
  let j := t+pre.length
  let J := max 64 j
  have hi : 64≤J := Nat.le_max_left ..
  have upper : j≤J := Nat.le_max_right ..
  have colours : 2≤J := by omega
  have pay : 2*J≤W := by dsimp [J,j]; omega
  let p (k : Fin 2) : Bi := if k=1 then y else OpeningHC.D.1
  have pure (k : Fin 2) (v : Fin (p k).n) : (p k).colour v=k := by
    rcases OpeningMark.bit k with rfl|rfl
    · have a : Only 0 OpeningHC.D.1 := by unfold Only; decide +kernel
      exact a v
    exact pureY v
  have dims (k : Fin 2) : (p k).n≤J := by
    rcases OpeningMark.bit k with rfl|rfl
    · exact colours
    exact post.1.trans upper
  have avoids : ∀ T∈rest, ∀ k, ¬ E (p k) T := by
    intro T ht k
    rcases OpeningMark.bit k with rfl|rfl
    · exact avoidsB T ht
    exact post.2.1 T ht
  have target := MultiWarmup.pays (q := 2) (j := j) (e := W-(1+MultiCode.ar J+4)) hi upper colours
    (by dsimp [MultiCode.ar]; omega)
  obtain ⟨rs,legal,clock,witness⟩ := MultiWarmup.warmupTo hi pay target
  obtain ⟨ys,ok,len,omits⟩ := MultiWarmup.replay hi p pure dims rest post.2.2 avoids
  have combined := DecimalExchange.join legal (relax ok clock) (by
    intro a ha b hb cmp
    obtain ⟨f⟩ := witness a ha
    obtain ⟨g⟩ := cmp
    exact omits b hb ⟨g.comp f⟩)
  have cap := (peakSpec W (fun _ : Tree 1 => True)).2 _ combined (fun _ _ => trivial)
  have qpos : 1≤MultiWarmup.multiplier 2 J := Nat.pow_pos (by dsimp [MultiCode.ar]; omega)
  have c1 := Nat.mul_le_mul_right (j+2) qpos
  have c2 := Nat.mul_le_mul_right rest.length qpos
  simp only [Nat.one_mul] at c1 c2
  simp only [List.length_append,List.length_cons] at cap ⊢
  dsimp [j] at c1 clock
  omega


private theorem separate (ready : SixClass.Prefix.Ready front)
    (avoid : OpeningHC.D.1 ∈ front) (fund : 128 ≤ t + peak t (remaining hit front)) :
    peak t (remaining anyTree front) = peak t (remaining hit front) +
      peak (t+peak t (remaining hit front)) (fun _ : Tree 1 => True) := by
  have out : Outside (remaining anyTree front) (Only 1) = remaining hit front := by
    funext T
    exact propext ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨trivial,h.2⟩,h.1⟩⟩
  have ins : Inside (remaining anyTree front) (Only 1) = Inside anyTree (Only 1) := by
    funext T
    exact propext ⟨fun h => ⟨trivial,h.2⟩,fun h => ⟨⟨trivial,fun X m e =>
      ready.marked _ m (ideal _ _ _ e h.2)⟩,h.2⟩⟩
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,all,len⟩ := (peakSpec t (remaining anyTree front)).1
    obtain ⟨pre,tail,rfl,before,first⟩ := GlobalExchange.splitAt (Only 1) xs
    rw [←len]
    by_cases cheap : ∀ X ∈ tail, ¬Only 1 X → X.n≤t+pre.length
    · have cap := affordableHistory _ _ (ideal 1) pre tail ok all before cheap
      rw [out,ins] at cap
      exact cap.trans (Nat.add_le_add_left (purePeak (1 : Fin 2) _).le _)
    obtain ⟨S,k⟩ := Classical.not_forall.mp cheap
    obtain ⟨late,k⟩ := Classical.not_imp.mp k
    obtain ⟨mark,big⟩ := Classical.not_imp.mp k
    rcases first with rfl|⟨y,rest,rfl,pureY⟩
    · contradiction
    obtain ⟨prior,post,cross⟩ := splitLegal ok
    have dbl := doubling (front:=front) prior
      (fun x m => ⟨before _ m,(all x (List.mem_append_left _ m)).2⟩)
      (S:=S) ⟨mark,(all S (List.mem_append_right _ late)).2⟩
      (fun X m => cross X m S late) (by omega)
    have high := early fund post pureY
      (fun T m => (all T (List.mem_append_right _ (.tail _ m))).2 _ avoid) dbl
    omega
  obtain ⟨xs,hx,mx,lx⟩ := (peakSpec t (remaining hit front)).1
  obtain ⟨ys,hy,my,ly⟩ := (peakSpec (t+xs.length) (Inside (remaining anyTree front) (Only 1))).1
  have good := DecimalExchange.join hx hy (fun x m y n e =>
    (mx x m).1 (ideal 1 x y e (my y n).2))
  have cap := (peakSpec t (remaining anyTree front)).2 _ good (by
    intro T m
    rcases List.mem_append.mp m with a|b
    · exact ⟨trivial,(mx T a).2⟩
    exact (my T b).1)
  rw [ins] at ly
  have eq := ly.trans (purePeak (1 : Fin 2) _)
  rw [List.length_append,eq,lx] at cap
  exact cap

theorem phase (r : Shift.Order p Y w) (large : 4 ≤ t) :
    peak t (permit anyTree p Y (unary B w) 0 0) = peak t (permit hit p Y (unary B w) 0 0) +
      peak (t+peak t (permit hit p Y (unary B w) 0 0)) (fun _ : Tree 1 => True) := by
  have fund := capital r large
  rw [←SevenClocks.remaining] at fund
  have h := separate (SevenClocks.ready r.row 0 0) (List.mem_append_left _ (.head _)) fund
  rw [SevenClocks.remaining,SevenClocks.remaining] at h
  exact h

theorem full (r : Shift.Order p Y w) (s : Shift.Order p' Y' v) (large : 4 ≤ t)
    (h : peak t (permit hit p Y (unary B w) 0 0) + 4 ≤
      peak (t+1) (permit hit p' Y' (unary B v) 0 0)) :
    peak t (permit anyTree p Y (unary B w) 0 0) + 4 ≤
      peak (t+1) (permit anyTree p' Y' (unary B v) 0 0) := by
  rw [phase r large,phase s (by omega)]
  rw [Nat.add_right_comm _ _ 4]
  exact Nat.add_le_add h (FundingTail.peakMono _ (by omega))

/-- The later one-colour start can replay the entire earlier one-colour
game as nonbinary moves, leaving binary noncombs and then combs. -/
theorem amplify {s u : Nat} (pos : 1 ≤ s) (gap : s+3 ≤ u) :
    Cascade.close (ClockMath.binary (u + peak s (fun _ : Tree 1 => True))) ≤
      u + peak u (fun _ : Tree 1 => True) := by
  have f := Ternary.floor (s:=s+3) (by omega)
  rw [GoucherRuns.weak,show s+3-4+1=s by omega] at f
  have g : u + peak s (fun _ : Tree 1 => True) ≤ Ternary.finish u :=
    Nat.add_le_add_left (f.trans (FundingTail.peakMono _ gap)) _
  have h : ClockMath.binary (Ternary.finish u) ≤ LowFork.finish (Ternary.finish u) :=
    ClockMath.budget ClockMath.closeMono (fun _ => Nat.le_add_right _ _)
      (fun k _ => LowFork.step k) _
  exact (ClockMath.closeMono ((ClockMath.binaryMono g).trans h)).trans (Ternary.onward u)

theorem amplified (r : Shift.Order p Y w) (s : Shift.Order p' Y' v) (large : 4 ≤ t)
    (h : peak t (permit hit p Y (unary B w) 0 0) + 4 ≤
      peak (t+1) (permit hit p' Y' (unary B v) 0 0)) :
    Cascade.close (ClockMath.binary (t+peak t (permit anyTree p Y (unary B w) 0 0)+5)) ≤
      t+1+peak (t+1) (permit anyTree p' Y' (unary B v) 0 0) := by
  rw [phase r large,phase s (by omega)]
  let x := t+peak t (permit hit p Y (unary B w) 0 0)
  let y := t+1+peak (t+1) (permit hit p' Y' (unary B v) 0 0)
  have paid : x+5 ≤ y := by unfold x y; omega
  rw [← Nat.add_assoc,← Nat.add_assoc (t+1)]
  exact (ClockMath.closeMono (ClockMath.binaryMono
     (show x+peak x (fun _ : Tree 1 => True)+5 ≤ y+peak x (fun _ : Tree 1 => True) by omega))).trans
    (amplify (by unfold x; omega) (by omega))

theorem exponential (r : Shift.Order p Y w) (s : Shift.Order p' Y' v) (large : 4 ≤ t)
    (h : peak t (permit hit p Y (unary B w) 0 0) + 4 ≤
      peak (t+1) (permit hit p' Y' (unary B v) 0 0)) :
    2^(peak t (permit anyTree p Y (unary B w) 0 0)) ≤
      peak (t+1) (permit anyTree p' Y' (unary B v) 0 0) := by
  let m := peak t (permit anyTree p Y (unary B w) 0 0)
  have upper := amplified r s large h
  have power := (MarkerGrowth.closePow (t:=t+m+5) (by omega)).trans
    ((ClockMath.closeMono (ClockMath.binaryLarge _).1).trans upper)
  have a : 2^(t+1) ≤ 2^(t+m+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^m ≤ 2^(t+m+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have c : t+1 < 2^(t+1) := Nat.lt_two_pow_self
  rw [show t+m+5=t+m+4+1 from rfl,Nat.pow_succ] at power
  exact b.trans (by omega)

#print axioms amplified
#print axioms exponential
#print axioms phase
#print axioms full

end TreeThree.ShiftPhase
