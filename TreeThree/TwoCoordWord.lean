import TreeThree.TwoCoordDrain

/-! The sequence of coordinates that set a new minimum determines
every move of an optimal two-coordinate history. -/
namespace TreeThree.TwoCoord
open OrdinaryQuadrant

def inc (b : Bool) (u : Cell) : Cell :=
  if b then (u.1+1,u.2) else (u.1,u.2+1)

def arm (b : Bool) (u : Cell) (i : Nat) : Cell :=
  if b then (u.1,u.2+i) else (u.1+i,u.2)

def counts : List Bool → Cell
  | [] => (0,0)
  | b::bs => inc b (counts bs)

def walk (t : Nat) : List Bool → List Cell
  | [] => []
  | b::bs => line (arm b (counts bs)) (t+1) ++ walk (2*t+2) bs

def history (bs : List Bool) := counts bs :: walk 2 bs

theorem incSum (b : Bool) (u : Cell) :
    (inc b u).1+(inc b u).2 = u.1+u.2+1 := by
  cases b <;> simp [inc] <;> omega

theorem countSum (bs : List Bool) : (counts bs).1+(counts bs).2=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [counts,incSum,ih,List.length_cons]

theorem armOrder (b : Bool) (u : Cell) (i j : Nat) :
    below (arm b u i) (arm b u j) ↔ i ≤ j := by
  cases b <;> simp [arm,below]

private theorem shorter {p r w : Nat} {x : Cell} {xs : List Cell}
    (st : Tight p r w [] (x::xs)) :
    ∃ b u ys, (p,r) = inc b u ∧
      x::xs = line (arm b u) (w-(p+r)+1) ++ ys ∧
      Tight u.1 u.2 (w+(w-(p+r)+1)) [] ys := by
  have hit : x.1<p ∨ x.2<r := by
    simpa using st.cover x (.head _)
  have sel := (cutEq st.play st.cover st.clock st.eq hit).2
  let t := w-(p+r)
  have select : ∃ b u, (p,r) = inc b u ∧ x = arm b u t := by
    rcases sel with ⟨a,c⟩|⟨a,c⟩
    · exact ⟨true,(x.1,r),by simp [inc,a],Prod.ext rfl c⟩
    exact ⟨false,(p,x.2),by simp [inc,a],Prod.ext c rfl⟩
  obtain ⟨b,u,eq,rfl⟩ := select
  have sum : p+r = u.1+u.2+1 := by
    simpa only [←eq] using incSum b u
  have clock := st.clock
  have cov : Covered u.1 u.2 (line (arm b u) t) xs := by
    intro z hz
    have old : z.1<p ∨ z.2<r := by simpa using st.cover z (.tail _ hz)
    have avoid := st.play.2.1 z hz
    by_cases low : z.1<u.1 ∨ z.2<u.2
    · exact low.elim Or.inl (fun a => Or.inr (Or.inl a))
    right
    right
    apply lineMem.mpr
    cases b <;> simp [inc,arm,below] at eq avoid ⊢
    · exact ⟨z.1-u.1,by omega,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    exact ⟨z.2-u.2,by omega,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  have st' : Tight u.1 u.2 (w+1) (line (arm b u) t) xs := by
    refine ⟨st.play.2.2,cov,by omega,?_⟩
    have e := st.eq
    rw [List.length_cons,List.length_nil,Nat.add_zero,sum,Nat.pow_succ,Nat.mul_assoc] at e
    simp only [Nat.add_zero] at e
    rw [lineLength,show w+1+t-(u.1+u.2)+2 = 2*(w-(u.1+u.2+1)+2) by unfold t; omega]
    omega
  obtain ⟨ys,rfl,next⟩ := drain (fun i j => (armOrder b u i j).mpr) st'
  exact ⟨b,u,ys,eq,rfl,by rw [show w+(w-(p+r)+1)=w+1+t by unfold t; omega]; exact next⟩

theorem decode {p r w : Nat} {xs : List Cell} (st : Tight p r w [] xs) :
    ∃ bs, counts bs=(p,r) ∧ xs = walk (w-(p+r)) bs := by
  cases xs with
  | nil =>
    have h := st.empty.1
    exact ⟨[],by rw [show p=0 by omega,show r=0 by omega]; rfl,rfl⟩
  | cons x xs =>
    obtain ⟨b,u,ys,eq,parts,tail⟩ := shorter st
    have sum : p+r=u.1+u.2+1 := by simpa only [←eq] using incSum b u
    have clock := st.clock
    obtain ⟨bs,c,e⟩ := decode tail
    have changeClock : w+(w-(p+r)+1)-(u.1+u.2)=2*(w-(p+r))+2 := by omega
    rw [changeClock] at e
    exact ⟨b::bs,by rw [counts,c,eq],by rw [parts,walk,c,e]⟩
termination_by p+r
decreasing_by omega

/-- Every optimal history is obtained by reading a binary word. -/
theorem classify {d : Nat} {xs : List Cell} (play : Play (d+1) xs)
    (eq : d+1+xs.length+2=2^(d+2)) :
    ∃ bs, bs.length = d ∧ xs = history bs := by
  cases xs with
  | nil =>
    rw [List.length_nil,Nat.pow_succ,Nat.pow_succ] at eq
    have h := linearPow d
    omega
  | cons x xs =>
    have fit := play.1
    unfold weight at fit
    have cov : Covered x.1 x.2 [] xs := by
      intro y hy
      have h := play.2.1 _ hy
      simp [below] at h
      simp
      omega
    have cl : x.1+x.2+2 ≤ d+1+1 := by omega
    have upper := coverUpper play.2.2 cov cl
    rw [List.length_cons] at eq
    simp only [List.length_nil,Nat.add_zero] at upper
    let j := d-(x.1+x.2)
    have shift : d+2 = x.1+x.2+(j+2) := by unfold j; omega
    have mul : 2^(x.1+x.2)*2^(j+2) ≤ 2^(x.1+x.2)*(d+1+1-(x.1+x.2)+2) := by
      rw [← Nat.pow_add,←shift]
      exact Nat.le_trans (by omega : _ ≤ d+2+xs.length+2) upper
    have le := Nat.le_of_mul_le_mul_left mul (Nat.two_pow_pos _)
    rw [Nat.pow_succ,Nat.pow_succ] at le
    have h := linearPow j
    have size : x.1+x.2=d := by omega
    have st : Tight x.1 x.2 (d+1+1) [] xs := by
      refine ⟨play.2.2,cov,cl,?_⟩
      rw [size,List.length_nil,Nat.add_zero,show d+1+1-d+2=4 by omega]
      rw [Nat.pow_succ,Nat.pow_succ] at eq
      omega
    obtain ⟨bs,c,e⟩ := decode st
    rw [size,show d+1+1-d=2 by omega] at e
    exact ⟨bs,by rw [←countSum,c]; exact size,by rw [history,c,e]⟩

#print axioms classify
end TreeThree.TwoCoord
