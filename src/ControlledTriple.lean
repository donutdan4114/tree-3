import OrdinaryQuadrant
import Exchange
import CombReplay
namespace ControlledTriple
open TreeResearch
open CombReplay (tower)
abbrev Triple := Nat × OrdinaryQuadrant.Cell
def degree (x : Triple) := x.1+x.2.1+x.2.2
def below (x y : Triple) := x.1≤y.1 ∧ OrdinaryQuadrant.below x.2 y.2
abbrev Play (c : Nat) := Legal below (fun x => c+degree x)

private theorem layer {e : Nat} {xs : List OrdinaryQuadrant.Cell}
    (h : OrdinaryQuadrant.Play (e+1) xs) (c k : Nat) :
    Play c (c+k+e) (xs.map (Prod.mk k)) := by
  induction xs generalizing e with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨fit,bad,tail⟩ := h
    refine ⟨by dsimp [degree,OrdinaryQuadrant.weight] at *; omega,?_,?_⟩
    · intro y hy cmp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact bad z hz cmp.2
    · exact ih tail

private theorem levels (k n c e : Nat) (phase : e+2=tower n) :
    ∃ xs, Play c (c+k+e) xs ∧ (∀ x∈xs, x.1≤k) ∧ c+k+e+xs.length+3=c+tower (n+k+1) := by
  induction k generalizing n e with
  | zero =>
    obtain ⟨⟨ys,h,clock⟩,_⟩ := OrdinaryQuadrant.exactClock (e+1)
    have next : 2^(e+1+1)=tower (n+1) := by change 2^(e+2)=2^(tower n); rw [phase]
    refine ⟨ys.map (Prod.mk 0),layer h c 0,?_,?_⟩
    · rintro x hx; obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx; simp
    · rw [List.length_map,Nat.add_zero n]; rw [next] at clock; omega
  | succ k ih =>
    obtain ⟨⟨ys,h,clock⟩,_⟩ := OrdinaryQuadrant.exactClock (e+1)
    have next : 2^(e+1+1)=tower (n+1) := by change 2^(e+2)=2^(tower n); rw [phase]
    let e' := e+1+ys.length
    have phase' : e'+2=tower (n+1) := clock.trans next
    obtain ⟨zs,hz,small,last⟩ := ih (n+1) e' phase'
    let front := ys.map (Prod.mk (k+1))
    have len : front.length=ys.length := List.length_map ..
    have size (x : Triple) (hx : x∈front) : x.1=k+1 := by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
    refine ⟨front++zs,DecimalExchange.join (layer h c (k+1)) ?_ ?_,?_,?_⟩
    · change Play c (c+(k+1)+e+front.length) zs
      simpa [len,e',Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz
    · intro x hx z hmem cmp
      have := size x hx; have := small z hmem; have := cmp.1; omega
    · intro x hx
      rcases List.mem_append.mp hx with hf|hs
      · exact Nat.le_of_eq (size x hf)
      · have := small x hs; omega
    · rw [List.length_append,len,show n+(k+1)+1=(n+1)+k+1 by omega]
      dsimp [e'] at last; omega

/-- An attaining candidate in the ordinary three-coordinate game at every budget. -/
theorem candidate (c d : Nat) :
    ∃ xs, Play c (c+d) xs ∧ c+d+xs.length+3=c+tower (d+1) := by
  obtain ⟨xs,h,_,clock⟩ := levels d 0 c 0 rfl
  exact ⟨xs,h,by simpa using clock⟩

abbrev Quad := Triple × Nat
def sum (x : Quad) := degree x.1+x.2
def le4 (x y : Quad) := below x.1 y.1 ∧ x.2≤y.2
def lift : Nat → List Triple → List Quad
  | _,[] => []
  | d,x::xs => (x,d-degree x)::lift (d+1) xs

theorem lengthLift (d : Nat) (xs : List Triple) : (lift d xs).length=xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [lift,ih]

private theorem member {d : Nat} {xs : List Triple} {y : Quad} (h : y∈lift d xs) :
    y.1∈xs ∧ d≤sum y := by
  induction xs generalizing d with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|rest
    · exact ⟨by simp,by dsimp [sum]; omega⟩
    · obtain ⟨mem,small⟩ := ih rest
      exact ⟨List.mem_cons_of_mem _ mem,by omega⟩

def Graded : Nat → List Quad → Prop
  | _,[] => True
  | d,x::xs => sum x=d ∧ Graded (d+1) xs

theorem liftAntichain {c d : Nat} {xs : List Triple} (h : Play c (c+d) xs) :
    Graded d (lift d xs) ∧ (lift d xs).Pairwise (fun x y => ¬le4 x y ∧ ¬le4 y x) := by
  induction xs generalizing d with
  | nil => exact ⟨trivial,.nil⟩
  | cons x xs ih =>
    have size : c+degree x≤c+d := h.1
    have eq : sum (x,d-degree x)=d := by dsimp [sum]; omega
    obtain ⟨gr,pw⟩ := ih (d:=d+1) h.2.2
    refine ⟨⟨eq,gr⟩,List.pairwise_cons.mpr ⟨?_,pw⟩⟩
    intro y mem
    obtain ⟨orig,big⟩ := member mem
    refine ⟨fun le => h.2.1 _ orig le.1,?_⟩
    rintro ⟨⟨a,bb,cc⟩,extra⟩
    dsimp [sum,degree] at big eq extra
    dsimp at a bb cc
    omega

/-- The exact missing upper bound. It quantifies over one component in four
coordinates, with degree growing by exactly one. -/
def AntichainBound := ∀ d (ys : List Quad), 0<d → Graded d ys →
  ys.Pairwise (fun x y => ¬le4 x y ∧ ¬le4 y x) → d+ys.length+3≤tower (d+1)

theorem exactGivenAntichains (sharp : AntichainBound) (c d : Nat) :
    (∃ xs, Play c (c+d) xs ∧ c+d+xs.length+3=c+tower (d+1)) ∧
    (∀ xs, Play c (c+d) xs → c+d+xs.length+3≤c+tower (d+1)) := by
  refine ⟨candidate _ _,?_⟩
  intro xs h
  cases d with
  | zero =>
    have small : xs.length≤1 := by
      cases xs with
      | nil => simp
      | cons x xs =>
        have size : c+degree x≤c+0 := h.1
        have zero : x=(0,0,0) := by
          obtain ⟨i,j,k⟩ := x
          dsimp [degree] at size
          congr 1 <;> first | omega | (congr 1 <;> omega)
        cases xs with
        | nil => simp
        | cons y ys =>
          obtain rfl := zero
          exact False.elim (h.2.1 _ (by simp) (show below (0,0,0) y from
            ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩))
    have base : tower (0+1)=4 := rfl
    omega
  | succ d =>
    obtain ⟨gr,ac⟩ := liftAntichain h
    have bound := sharp _ _ (by omega : 0<d+1) gr ac
    rw [lengthLift] at bound
    omega

#print axioms exactGivenAntichains
#print axioms candidate
#print axioms liftAntichain
end ControlledTriple
