import TreeThree.HighFanPower

/-! Five high frames recover the complete preceding bound as input. -/
namespace TreeThree.HighFan
open GoucherRuns
open Guard (q L)
open Band (Play bottomPlay bottomGood Stack includeTop)

noncomputable def prior := FanGuard.count + weak FanGuard.count
noncomputable def depth := weak 8
noncomputable def result := power depth prior
noncomputable def length := 2*weak 4 + (2*L + (FanGuard.length + (2*weak FanGuard.count +
  (2*weak prior + 2*weak result))))

variable {h t x : Nat}

theorem sizes : 256 ≤ depth ∧ depth ≤ prior ∧ FanGuard.depth ≤ prior := by
  have a : 256 ≤ depth := Spine.weakExp 8 (by decide)
  have b : depth ≤ f 6 / 6 := Spine.seed
  have c := Guard.roomQ
  have d := FanGuard.sizes.2.2.1
  unfold prior FanGuard.count
  omega

theorem tiny (fit : x+4+h+3 ≤ t) :
    Play (Front h 0 0) t (2*weak x) := by
  have eq : fee h 0 0 = h+3 := by simp [fee]
  exact wrap (by omega) ((bottomPlay x _ (by omega)).weaken
    (fun a => .base (FanGuard.fromLine (w:=0) (bottomGood.1 a))) (Nat.le_refl _))

theorem recover (fit : 25+h+3 ≤ t) : Play (Front h 0 0) t (2*L) := by
  have eq : fee h 0 0 = h+3 := by simp [fee]
  have p := (BandTail.singles 16 4 (t-fee h 0 0) (by omega)).top (Nat.le_refl _)
  exact wrap (by omega) (p.weaken
    (fun a => .base (FanGuard.fromLine (w:=0) (Stack.line bottomGood (includeTop a))))
    (Nat.mul_le_mul_left 2 FanGuard.restart))

theorem replay (fit : 6+q+L+h+3 ≤ t) : Play (Front h 0 0) t FanGuard.length := by
  have eq : fee h 0 0 = h+3 := by simp [fee]
  exact wrap (by omega) ((FanGuard.finish (t:=t-fee h 0 0) (by omega)).weaken
    Below.base (Nat.le_refl _))

theorem finish (fit : 15+depth ≤ t) : Play (Below (depth+5) 0) t length := by
  obtain ⟨lo,le,_⟩ := sizes
  have g : 16 ≤ weak 4 := Spine.weakExp 4 (by decide)
  have a : q < L := weakGrow q
  have one := tiny (h:=depth+4) (x:=4) (t:=t) (by omega)
  have two := recover (h:=depth+3) (t:=t+2*weak 4) (by omega)
  have three := replay (h:=depth+2) (t:=t+2*weak 4+2*L) (by omega)
  have four := tiny (h:=depth+1) (x:=FanGuard.count) (t:=t+2*weak 4+2*L+FanGuard.length)
    (by unfold FanGuard.count; omega)
  have five := tiny (h:=depth) (x:=prior)
    (t:=t+2*weak 4+2*L+FanGuard.length+2*weak FanGuard.count)
    (by unfold prior FanGuard.count; omega)
  have main := powerPlay (t:=t+2*weak 4+2*L+FanGuard.length+2*weak FanGuard.count+2*weak prior)
    (by omega) le (by omega)
  exact next one (next two (next three (next four (next five main))))

#print axioms finish
end TreeThree.HighFan
