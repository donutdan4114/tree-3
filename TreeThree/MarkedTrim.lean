import TreeThree.JointBridge

/-! Interpolate a marked triple at every cost from the common minimum
to the current allowance, then play the results in decreasing order. -/
namespace TreeThree.MarkedTrim
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Play Match cost)
open TrioMore (Three)
open JointPack (Marked)
open StarWarm (B J)
open UnaryWarm (bSize jSize)
variable {k s : Nat} {x y : Trio}

theorem chain (top : Three x) (base : Three y) (e : Match y x)
    (lo : cost y ≤ s) (hi : s ≤ cost x) :
    ∃ z zs, Play s (z::zs) ∧ cost z = s ∧ (z::zs).length + cost y = s+1 ∧
      ∀ w ∈ z::zs, Three w ∧ Match y w ∧ Match w x ∧ cost w ≤ s := by
  induction s,lo using Nat.le_induction with
  | base =>
    refine ⟨y,[],⟨le_rfl,by simp,trivial⟩,rfl,by simp [Nat.add_comm],?_⟩
    intro w m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨base,TrioNext.law.refl _,e,le_rfl⟩
  | succ s _ ih =>
    obtain ⟨z,zs,play,p,len,all⟩ := ih (by omega)
    obtain ⟨a,b,c,_⟩ := all z List.mem_cons_self
    obtain ⟨u,⟨g,h,r⟩,w⟩ := Second.between (b:=9) (.inr ⟨rfl,rfl⟩) a top c (by omega)
    refine ⟨u,z::zs,⟨by omega,?_,relax play (by omega)⟩,by omega,?_,?_⟩
    · intro v m f
      have := (all v m).2.2.2
      have := TrioNext.mono f
      omega
    · rw [List.length_cons]
      omega
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨g,TrioNext.law.trans b h,w,by omega⟩
    obtain ⟨l,t,z',sz⟩ := all v m
    exact ⟨l,t,z',by omega⟩

theorem reserve (hk : 6 ≤ k) (big : 3*k+9 ≤ s) (large : s < cost x) (mark : Marked k x) :
    ∃ ws, Play s ws ∧ ws.length + (3*k+8) = s ∧
      ∀ w ∈ ws, Three w ∧ Marked k w ∧ Match w x := by
  have arms (i) : ∃ T : Tree 1, (E (B k) T ∨ E (J k) T) ∧ T.n = k+3 ∧ E T (x i) := by
    rcases mark i with h|h
    · exact ⟨B k,.inl (ProfileTrees.law.refl _),bSize _,h⟩
    exact ⟨J k,.inr (ProfileTrees.law.refl _),jSize _,h⟩
  choose y facts using arms
  have a : Three y := by intro i; rw [(facts i).2.1]; omega
  have b : Three x := fun i => (a i).trans (ProfileTrees.mono (facts i).2.2)
  have e : Match y x := ⟨id,Function.injective_id,fun i => (facts i).2.2⟩
  have m : Marked k y := fun i => (facts i).1
  have p : cost y = 3*k+9 := by
    rw [cost,(facts 0).2.1,(facts 1).2.1,(facts 2).2.1]
    omega
  obtain ⟨z,zs,play,_,len,all⟩ := chain b a e (by omega : cost y ≤ s) large.le
  refine ⟨z::zs,play,by omega,?_⟩
  intro w h
  obtain ⟨three,l,r,_⟩ := all w h
  exact ⟨three,m.map l,r⟩

#print axioms chain
#print axioms reserve
end TreeThree.MarkedTrim
