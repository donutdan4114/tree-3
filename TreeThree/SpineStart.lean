import TreeThree.Surplus

/-!
Four vertices of overhead still permit a start at turn eight. Two
blocks use a long arm, then a seven-short-arm block brings the budget
to nineteen, enough for six iterations beginning at seven.
-/
namespace TreeThree.Spine
open TreeResearch GlobalExchange GoucherRuns

theorem five : 5 ≤ weak 2 := by
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 2 3
  have cap := (peakSpec 3 (fun _ : Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  rw [show Layers.run 0 2 3 = 8 by rfl] at len
  change 5 ≤ peak 3 (fun _ : Tree 1 => True)
  omega

theorem four (n : Nat) (h : 11 ≤ n) : 4*n+6 ≤ weak n := by
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top (n+1)+1) (n+1)
  have cap := (peakSpec (n+1) (fun _ : Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  have big := MarkerGrowth.big 0 0 (n+1) (by omega)
  rw [MarkerGrowth.L,Cascade.close] at big
  unfold weak
  omega

theorem opening (z : Slot) (hz : z.extra = 4) :
    ∃ xs, TreeLegal 8 xs ∧ f 6 ≤ xs.length ∧ ∀ T∈xs, ∃ a b, 0 < a+b ∧ Has z a b T := by
  obtain ⟨us,uok,ul,uf⟩ := block z 1 1 8 0 (by decide) (by omega)
  have rise := weakGrow 0
  obtain ⟨vs,vok,vl,vf⟩ := block z 1 0 (8+us.length) 2 (by decide) (by omega)
  have boost := five
  obtain ⟨ws,wok,wl,wf⟩ := block z 0 7 (8+us.length+vs.length) 2 (by decide) (by omega)
  obtain ⟨xs,xok,xl,xf⟩ := inner z 0 6 (8+us.length+vs.length+ws.length) 7
    (by decide) (by omega)
  change f 6 ≤ xs.length at xl
  have tail := DecimalExchange.join wok xok (by
    intro T ht U hu e
    obtain ⟨b,_,le,hb⟩ := xf U hu
    have := booked (by decide) (wf T ht) hb e
    omega)
  have short : ∀ T∈ws++xs, ∃ b, 0 < b ∧ Has z 0 b T := by
    intro T ht
    rcases List.mem_append.mp ht with hw|hx
    · exact ⟨7,by decide,wf _ hw⟩
    · obtain ⟨b,pos,_,hb⟩ := xf _ hx
      exact ⟨b,pos,hb⟩
  have middle := DecimalExchange.join vok tail (by
    intro T ht U hu e
    obtain ⟨b,_,hb⟩ := short U hu
    have := booked (by decide) (vf T ht) hb e
    omega)
  have full := DecimalExchange.join uok middle (by
    intro T ht U hu e
    rcases List.mem_append.mp hu with hv|hs
    · have := booked (by decide) (uf T ht) (vf U hv) e
      omega
    · obtain ⟨b,_,hb⟩ := short U hs
      have := booked (by decide) (uf T ht) hb e
      omega)
  refine ⟨_,full,by simp only [List.length_append]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with hu|h
  · exact ⟨1,1,by decide,uf _ hu⟩
  rcases List.mem_append.mp h with hv|hs
  · exact ⟨1,0,by decide,vf _ hv⟩
  obtain ⟨b,pos,hb⟩ := short T hs
  exact ⟨0,b,by omega,hb⟩

#print axioms four
#print axioms opening
end TreeThree.Spine
