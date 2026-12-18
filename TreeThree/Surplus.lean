import TreeThree.Goucher

/-!
The four early blocks reach turn 21. This admits nine short markers
alongside one long marker. The following stage can then afford f(9)+11
short markers. After the two-colour play, use the remaining colour for
a complete weak-tree history.
-/
namespace TreeThree.Surplus
open TreeResearch GlobalExchange FundingTail GoucherShape GoucherRuns GoucherStart
open NativeBranches (real)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

noncomputable def R := f (f 9 + 10)
noncomputable def S := iterate f (R+3) 8

private theorem next (n : Nat) : f (n+1) = weak (f n) := by
  have last (k x : Nat) : iterate weak (k+1) x = weak (iterate weak k x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => exact ih (weak x)
  exact last n 7

private theorem rises {m n : Nat} (h : m < n) : f m < f n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [next]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt|rfl
    · exact Nat.lt_trans (ih lt) (weakGrow _)
    · exact weakGrow _

theorem strict : Goucher.improved < S := by
  have nine : f 8 < f 9 := rises (by decide)
  have larger : reserve < R := rises (show f 8 < f 9+10 by omega)
  exact more (show reserve+1 < R+3 by omega)

/-- The final weak iteration at the second stage pays for two vertices
per long marker of the following stage. -/
private theorem payment : 2*R ≤ f (f 9+11) := by
  have start := fGrow 9
  have size : 7 + (f 9 + 10) ≤ R := iterGrow weak weakGrow _ _
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top (R+1)+1) (R+1)
  have cap := (peakSpec (R+1) (fun _ : Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  have big := MarkerGrowth.big 0 0 (R+1) (by omega)
  rw [MarkerGrowth.L,Cascade.close] at big
  rw [show f (f 9 + 11) = weak R from next (f 9+10)]
  unfold weak
  omega

private theorem crowns : ∃ xs, TreeLegal 9 xs ∧ 2*R + 12 ≤ xs.length ∧
    ∀ T∈xs, ∃ a b, 0 < a+b ∧ Has deep a b T := by
  obtain ⟨us,ok,len,form⟩ := early
  obtain ⟨vs,vok,vlen,vf⟩ := stage deep 1 9 (9+us.length) (by decide) (by
    change 2+2*1+9+8 ≤ _; omega)
  obtain ⟨ws,wok,wlen,wf⟩ := stage deep 0 (f 9+11) (9+us.length+vs.length) (by omega) (by
    change 2+2*0+(f 9+11)+8 ≤ _; omega)
  have tail := DecimalExchange.join vok wok (by
    intro T ht U hu e
    obtain ⟨b,_,x⟩ := vf T ht
    obtain ⟨c,_,y⟩ := wf U hu
    have := booked (by omega) x y e
    omega)
  have low : ∀ T∈vs++ws, Level deep 1 T := by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨b,_,x⟩ := vf T h
      exact ⟨1,b,by decide,by omega,x⟩
    · obtain ⟨b,bp,x⟩ := wf T h
      exact ⟨0,b,by decide,by omega,x⟩
  have joined := DecimalExchange.join ok tail (by
    intro T ht U hu e
    obtain ⟨a,b,high,x⟩ := form T ht
    obtain ⟨c,d,le,_,y⟩ := low U hu
    have := booked (by omega) x y e
    omega)
  refine ⟨_,joined,?_,?_⟩
  · rw [List.length_append,List.length_append]
    have := payment
    omega
  · intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨a,b,high,x⟩ := form T h
      exact ⟨a,b,by omega,x⟩
    · obtain ⟨a,b,_,bp,x⟩ := low T h
      exact ⟨a,b,bp,x⟩

theorem colour : S + 21 ≤ W := by
  obtain ⟨xs,ok,count,form⟩ := crowns
  have fit : shallow.extra+2*(R+2)+8+8 ≤ 9+xs.length := by
    change 1+2*(R+2)+8+8 ≤ _
    omega
  obtain ⟨ys,play,longer,all⟩ := outer shallow (R+2) 8 (9+xs.length) (by decide) fit
  have post := DecimalExchange.join ok play (by
    intro T ht U hu e
    obtain ⟨a,b,pos,X,rfl⟩ := form T ht
    obtain ⟨c,d,_,_,Y,rfl⟩ := all U hu
    exact GoucherReflect.separated pos ((NativeBranches.exact ..).mpr e))
  have full := DecimalExchange.join GoucherPre.initial
    (show TreeLegal (2+(pre.map real).length) (xs++ys) from post) (by
      intro T ht U hu e
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp hu with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form U h
        exact GoucherPre.avoidCrown hP ((NativeBranches.exact ..).mpr e)
      · obtain ⟨c,d,_,_,Y,rfl⟩ := all U h
        exact GoucherPre.avoidBody hP ((NativeBranches.exact ..).mpr e))
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB hP
    rcases List.mem_append.mp h with hx|hy
    · obtain ⟨a,b,pos,X,rfl⟩ := form T hx
      exact deep.mark pos
    · obtain ⟨a,b,_,bp,X,rfl⟩ := all T hy
      exact shallow.mark (by omega))
  have size : (pre.map real).length=7 := rfl
  rw [List.length_append,List.length_append,size] at cap
  change S ≤ ys.length at longer
  unfold W
  omega

theorem lower : S + 20 + weak (S + 20) ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := FundingTail.protect (fun _ => True)
  have room := colour
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True)
    (show S+20+1 ≤ W from room)
  unfold weak
  omega

theorem comparison : Goucher.improved < S ∧ S + 20 + weak (S + 20) ≤ TREE 3 :=
  ⟨strict, lower⟩

#print axioms strict
#print axioms colour
#print axioms lower
#print axioms comparison
end TreeThree.Surplus
