import TreeThree.MarkerProduct
import TreeThree.MarkerGrowth
import TreeThree.Bootstrap

/-! Build an arithmetic hierarchy of histories. The length of a bad
history becomes the depth of the next construction. -/
namespace TreeThree.MarkerLift
open NativeBranches NativeComb TreeResearch
open MarkerProduct MarkerGrowth
open CombReplay (tower)

theorem construct {ms : List Mono} {n : Nat} (h : Good n ms) :
    Plan ms (2*(n+6)) (L ms.length n) := by
  induction ms generalizing n with
  | nil =>
    intro t _
    obtain ⟨xs,ok,len,safe⟩ := plain t
    refine ⟨xs,ok,len,fun T ht => ⟨fun Y _ => safe T ht Y,?_⟩⟩
    intro X ys e
    contradiction
  | cons X ms ih =>
    intro t ht
    rw [List.length_cons,L]
    split
    · have p := fallback ms h.1 (t-n-5)
      rw [show n+5+(t-n-5) = t by omega] at p
      exact p
    · let k := (t-n-6)/2
      let l := t-n-6-k
      have hk : 2*(n+1+6) ≤ k := by unfold k; omega
      have hl : 2*(n+1+6) ≤ l := by unfold l k; omega
      have p := product h.1 h.2.1 (ih h.2.2) (fun x hx =>
        Nat.le_trans (by omega : 1 ≤ 4*x+2) (big _ _ _ hx)) k l hk hl
      rw [show n+k+6+l=t by unfold l k; omega] at p
      exact p

/-- A 254-turn start for the history supplying the first markers. -/
def S := Bootstrap.initial 19

def start : Nat → Nat
  | 0 => 254
  | i+1 => 6*(start i+6)

def depthFrom (seed : Nat) : Nat → Nat
  | 0 => seed
  | i+1 => L (depthFrom seed i) (start i) (start (i+1))

def depth := depthFrom (S-255)

theorem history (i : Nat) : ∃ ms, Good (start i) ms ∧ ms.length=depth i := by
  induction i with
  | zero =>
    obtain ⟨xs,ok,len⟩ := Cascade.full 19 254 (by decide)
    refine ⟨xs,physical.mp ok,?_⟩
    rw [depth,depthFrom,S,Bootstrap.initial,←len]
    omega
  | succ i ih =>
    obtain ⟨ms,h,len⟩ := ih
    obtain ⟨xs,ok,lx,_⟩ := construct h (start (i+1)) (by rw [start]; omega)
    rw [len] at lx
    exact ⟨xs,ok,lx⟩

theorem depthPos (i : Nat) : 0 < depth i := by
  cases i with
  | zero =>
    have := TowerResidues.grow 250
    have := Bootstrap.beats 19
    rw [depth,depthFrom,S]
    omega
  | succ i =>
    rw [depth,depthFrom]
    exact positive _ _ _ (by rw [start]; omega)

theorem growth (i : Nat) : G (depth i) (start (i+1)) < depth (i+1) :=
  dominates _ _ _ (Nat.le_refl _)

private theorem startBound (i : Nat) : start i + 8 ≤ 2^(3*i+9) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [start,show 3*(i+1)+9=3*i+9+3 by omega,Nat.pow_add]
    omega

local notation "rounds" => ((tower 249-12)/3)

private theorem room {i t : Nat} (h : 3*(i+1)+9 ≤ t) :
    6*(start i+6) ≤ 2^t := by
  have lo := Nat.le_trans (startBound (i+1)) (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [start] at lo
  omega

private theorem budget {t k s : Nat} (fin : t+1=k) (cash : tower k+3 < s)
    (big : 12 ≤ t+2) : 6*(start ((tower t-12)/3)+6) ≤ s := by
  have base := TowerResidues.grow t
  have pow := room (i:=(tower t-12)/3) (t:=tower t) (by omega)
  rw [←fin] at cash
  change 2^(tower t)+3 < s at cash
  omega

theorem funded : 6*(start rounds+6) ≤ S :=
  budget (t:=249) (k:=250) (s:=S) (by decide) (Bootstrap.beats 19) (by decide)

def gain := L (depth rounds) (start rounds) S

private theorem beats (d n t : Nat) (h : 6*(n+6) ≤ t) : G d t < L d n t :=
  dominates d n t h

theorem gainLarge : G (depth rounds) S < gain := beats (depth rounds) _ _ funded

theorem marked : ∃ X xs, Good S xs ∧ xs.length = gain ∧ ∀ T ∈ xs, Enters (Marker.flag X) T := by
  obtain ⟨ms,h,len⟩ := history rounds
  obtain ⟨xs,ok,lx,mark⟩ := construct h S (Nat.le_trans (by omega) funded)
  rw [len] at lx
  have pos := depthPos rounds
  cases ms with
  | nil => simp at len; omega
  | cons X ms => exact ⟨X,xs,ok,lx,fun T ht => (mark T ht).2 X ms rfl⟩

#print axioms construct
#print axioms growth
#print axioms gainLarge
#print axioms marked
end TreeThree.MarkerLift
