import TreeThree.GoucherShape
import TreeThree.MarkerGrowth
import TreeThree.BinReplay

/-! Iteration of the one-colour maximum. The position i starts at 1,
so the weak function at argument x begins at vertex budget x+1. -/
namespace TreeThree.GoucherRuns
open TreeResearch GlobalExchange
open NativeComb (Mono)
open NativeBranches (real Enters)
open NativeAddresses (present)
open GoucherShape
open MarkerGrowth (iterate)

noncomputable def weak (x : Nat) := peak (x+1) (fun _ : Tree 1 => True)
noncomputable def f (m : Nat) := iterate weak m 7
noncomputable def benchmark := iterate f 5 8

theorem weakGrow (x : Nat) : x < weak x := by
  obtain ⟨xs,play,_,len⟩ := Layers.layer 0 (x+1)
  have cap := (peakSpec (x+1) (fun _ : Tree 1 => True)).2 _ play (fun _ _ => trivial)
  rw [List.length_map] at cap
  rw [MarkerGrowth.stepZero] at len
  unfold weak
  omega

theorem iterGrow (g : Nat → Nat) (big : ∀ x, x < g x) (k x : Nat) :
    x+k ≤ iterate g k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [iterate]
    have := ih (g x)
    have := big x
    omega

theorem fGrow (m : Nat) : m < f m := by
  have := iterGrow weak weakGrow m 7
  unfold f
  omega

theorem more {a b x : Nat} (h : a < b) : iterate f a x < iterate f b x := by
  induction a generalizing b x with
  | zero =>
    have := iterGrow f fGrow b x
    rw [iterate]; omega
  | succ a ih =>
    cases b with
    | zero => contradiction
    | succ b =>
      rw [iterate,iterate]
      exact ih (Nat.lt_of_succ_lt_succ h)

structure Slot where
  build : Nat → Nat → Mono → FundingShapes.Bi
  extra : Nat
  size : ∀ a b X, (build a b X).nodes.length = extra+2*a+b+X.nodes.length
  mark : ∀ {a b X}, 0 < a+b → FundingTail.hasB (real (build a b X))
  order : ∀ {a b c d X Y}, 0 < a+b → Enters (build a b X) (build c d Y) →
    a ≤ c ∧ a+b ≤ c+d ∧ (a=c → b=d → Enters X Y)

def Has (z : Slot) (a b : Nat) (T : Tree 2) := ∃ X, T=real (z.build a b X)

theorem booked {z : Slot} {a b c d : Nat} {T U : Tree 2}
    (pos : 0 < a+b) (x : Has z a b T) (y : Has z c d U)
    (e : Nonempty (Embedding T U)) : a ≤ c ∧ a+b ≤ c+d := by
  obtain ⟨X,rfl⟩ := x
  obtain ⟨Y,rfl⟩ := y
  have h := z.order pos ((NativeBranches.exact ..).mpr e)
  exact ⟨h.1,h.2.1⟩

theorem block (z : Slot) (a b t x : Nat) (pos : 0 < a+b) (fit : z.extra+2*a+b+x+1 ≤ t) :
    ∃ xs, TreeLegal t xs ∧ xs.length = weak x ∧ ∀ T∈xs, Has z a b T := by
  obtain ⟨us,ok,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  let paint := fun U : Tree 1 => real (z.build a b (present U))
  have run : ∀ {ys : List (Tree 1)} {s u : Nat},
      TreeLegal s ys → z.extra+2*a+b+s ≤ u → TreeLegal u (ys.map paint) := by
    intro ys
    induction ys with
    | nil => exact fun _ _ => trivial
    | cons X ys ih =>
      intro s u play cost
      refine ⟨?_,?_,ih play.2.2 (by omega)⟩
      · change (z.build a b (present X)).nodes.length ≤ u
        rw [z.size,NativeAddresses.size]
        have := play.1
        omega
      · intro Y hy cmp
        obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hy
        exact play.2.1 V hv (BinReplay.see ((z.order pos ((NativeBranches.exact ..).mpr cmp)).2.2 rfl rfl))
  refine ⟨us.map paint,run ok (by omega),by rw [List.length_map,len]; rfl,?_⟩
  intro Y hy
  obtain ⟨V,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨present V,rfl⟩

theorem inner (z : Slot) (a m t x : Nat) (pos : 0 < m)
    (fit : z.extra+2*a+m+x+1 ≤ t) :
    ∃ xs, TreeLegal t xs ∧ iterate weak m x ≤ xs.length ∧
      ∀ T∈xs, ∃ b, 0 < b ∧ b ≤ m ∧ Has z a b T := by
  induction m generalizing t x with
  | zero => contradiction
  | succ m ih =>
    obtain ⟨us,ok,len,form⟩ := block z a (m+1) t x (by omega) fit
    rw [iterate]
    by_cases hm : 0 < m
    · obtain ⟨ys,play,low,after⟩ := ih (t+us.length) (weak x) hm (by omega)
      refine ⟨us++ys,DecimalExchange.join ok play ?_,by rw [List.length_append]; omega,?_⟩
      · intro T ht U hu e
        obtain ⟨b,_,hb,y⟩ := after _ hu
        have := booked (by omega) (form T ht) y e
        omega
      · intro T ht
        rcases List.mem_append.mp ht with h|h
        · exact ⟨m+1,by omega,Nat.le_refl _,form T h⟩
        · obtain ⟨b,bp,hb,y⟩ := after T h
          exact ⟨b,bp,by omega,y⟩
    · obtain rfl := Nat.eq_zero_of_not_pos hm
      exact ⟨us,ok,len.ge,fun T h => ⟨1,by decide,Nat.le_refl _,form T h⟩⟩

theorem outer (z : Slot) (k m t : Nat) (pos : 0 < m)
    (fit : z.extra+2*k+m+8 ≤ t) :
    ∃ xs, TreeLegal t xs ∧ iterate f (k+1) m ≤ xs.length ∧
      ∀ T∈xs, ∃ a b, a ≤ k ∧ 0 < b ∧ Has z a b T := by
  induction k generalizing t m with
  | zero =>
    obtain ⟨xs,ok,len,form⟩ := inner z 0 m t 7 pos (by omega)
    refine ⟨xs,ok,len,?_⟩
    intro T h
    obtain ⟨b,bp,_,at_⟩ := form T h
    exact ⟨0,b,Nat.le_refl _,bp,at_⟩
  | succ k ih =>
    obtain ⟨us,ok,len,form⟩ := inner z (k+1) m t 7 pos (by omega)
    change f m ≤ us.length at len
    have more := fGrow m
    obtain ⟨ys,play,low,after⟩ := ih (f m) (t+us.length) (by omega) (by omega)
    rw [iterate]
    refine ⟨us++ys,DecimalExchange.join ok play ?_,by rw [List.length_append]; omega,?_⟩
    · intro T ht U hu e
      obtain ⟨b,bp,_,x⟩ := form T ht
      obtain ⟨c,d,hc,_,y⟩ := after U hu
      have := booked (by omega) x y e
      omega
    · intro T ht
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨b,bp,_,x⟩ := form T h
        exact ⟨k+1,b,Nat.le_refl _,bp,x⟩
      · obtain ⟨c,d,hc,dp,y⟩ := after T h
        exact ⟨c,d,by omega,dp,y⟩

#print axioms outer
end TreeThree.GoucherRuns
