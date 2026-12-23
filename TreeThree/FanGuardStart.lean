import TreeThree.FanGuardPower

/-! Recover the opening credit using only twenty-five vertices of
initial budget. The remainder buys fan width. -/
namespace TreeThree.FanGuard
open GoucherRuns Band
open MarkerGrowth (iterate)
open Guard (q L K rise Tag)

noncomputable def depth := (q+L-29)/2
noncomputable def prior := Guard.count + weak Guard.count
noncomputable def result := power depth prior
noncomputable def length := 2*L + (Guard.length + (2*weak Guard.count +
  (2*weak prior + 2*weak result)))

private theorem catchUp (n x y : Nat) (lo : 4 ≤ y) (le : x ≤ y) :
    weak (iterate rise n x) ≤ iterate weak (2*n+1) y := by
  induction n generalizing x y with
  | zero => exact Spine.mono 0 le
  | succ n ih =>
    have a : weak x ≤ weak y := Spine.mono 0 le
    have b : weak 4 ≤ weak y := Spine.mono 0 lo
    have c := weakGrow y
    have d : 16 ≤ weak 4 := Spine.weakExp 4 (by decide)
    have e := Spine.four (weak y) (by omega)
    have h : rise x ≤ weak (weak y) := by unfold rise; omega
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
    exact ih (rise x) (weak (weak y)) (by omega) h

theorem restart : L ≤ iterate weak 17 4 := catchUp 8 0 4 (by decide) (by decide)

theorem sizes : K+15 ≤ depth ∧ 2*depth + 29 ≤ q+L ∧ depth ≤ L ∧
    20 ≤ prior ∧ depth ≤ prior := by
  obtain ⟨a,b,c,d,e⟩ := Guard.large
  unfold prior Guard.count depth K at *
  omega

variable {w t n x : Nat}

/-- Two guards with no extra unary vertices. -/
private theorem wrap (fit : 2*(w+2) ≤ t)
    (play : Play (Limit w) (t-2*(w+2)) n) :
    Play (Tagged w (fun _ => True)) t n := by
  let u : Tag := ⟨2,fun _ => 0,0,by decide,fun _ => Nat.le_refl _⟩
  have eq : fee w u = 2*(w+2) := by simp [fee,u]
  exact one (u:=u) trivial (by rw [eq]; exact fit) (by rw [eq]; exact play)

private theorem tiny (fit : 2*(w+2)+x+4 ≤ t) :
    Play (Tagged w (fun _ => True)) t (2*weak x) :=
  wrap (by omega) ((bottomPlay x _ (by omega)).weaken
    (fun h => fromLine (bottomGood.1 h)) (Nat.le_refl _))

private theorem start (fit : 2*(w+2)+25 ≤ t) :
    Play (Tagged w (fun _ => True)) t (2*L) := by
  have p := (BandTail.singles 16 4 (t-2*(w+2)) (by omega)).top (Nat.le_refl _)
  exact wrap (by omega) (p.weaken (fun h => fromLine (Stack.line bottomGood (includeTop h)))
    (Nat.mul_le_mul_left 2 restart))

private theorem replay (fit : 2*(w+1+2)+6+q+L ≤ t) :
    Play (Tagged (w+1) (fun _ => True)) t Guard.length :=
  wrap (by omega) ((Guard.finish (t:=t-2*(w+1+2)) (by omega)).weaken fromSafe (Nat.le_refl _))

theorem finish (fit : 6+q+L ≤ t) : Play (Limit (depth+4)) t length := by
  obtain ⟨_,b,c,lo,dep⟩ := sizes
  obtain ⟨g,h,i,_,_⟩ := Guard.large
  have first := start (w:=depth+3) (t:=t) (by omega)
  have second := replay (w:=depth+1) (t:=t+2*L) (by omega)
  have third := tiny (w:=depth+1) (x:=Guard.count) (t:=t+2*L+Guard.length)
    (by unfold Guard.count; omega)
  have fourth := tiny (w:=depth) (x:=prior) (t:=t+2*L+Guard.length+2*weak Guard.count)
    (by unfold prior Guard.count; omega)
  have main := powerPlay (t:=t+2*L+Guard.length+2*weak Guard.count+2*weak prior) lo dep (by omega)
  exact release first (release second (release third (release fourth main)))

#print axioms restart
#print axioms sizes
#print axioms finish
end TreeThree.FanGuard
