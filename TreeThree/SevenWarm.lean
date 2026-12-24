import TreeThree.SevenWarmRows

/-! Two possible beginnings for the long preliminary play. The spine
case goes straight to the common rows and the path case inserts
one more upper marker before them. -/
noncomputable section
namespace TreeThree.SevenWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush chain bushSize)
open QuadPhase (Trio Play Match cost)
open StarWarm (A B X J opening graft high price smallNo more leaves)
open SevenPath (pair split pairSize splitSize pairHigh splitHigh noPairSplit)
open SevenTarget (Good)
open MixedWarm (Kit)
variable {k : Nat} {C P Q D N : Tree 1} {F : Tree 1 → Tree 1}

private theorem addFirst (p : Kit k C N D F)
    (zp : ¬ E (bush (k+3)) P) (zq : ¬ E (bush (k+3)) Q)
    {ws : List Trio} (ok : Play (3*k+8+2) ws) (len : 2^(1000*Trio.initial) ≤ ws.length)
    (tags : ∀ x ∈ ws, Tagged k C P Q P x ∨ Tagged k C P Q Q x) :
    ∃ ys, Play (3*k+8) ys ∧ 2^(1000*Trio.initial) ≤ ys.length ∧
      ∀ y ∈ ys, Good k C P Q y := by
  let z := bush (k+3)
  have head : Tagged k C P Q z ![z,C,A k] :=
    tagged (more (by omega)) (.inl (ProfileTrees.law.refl _)) p.mh
      (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) p.bm (smaller k)
  refine ⟨opening k :: ![z,C,A k] :: ws,⟨?_,?_,?_,?_,ok⟩,?_,?_⟩
  · change (A k).n+(B k).n+(B k).n ≤ _
    rw [A,B,bushSize,bushSize]
    omega
  · intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact head.first
    exact (tags x m).elim Tagged.first Tagged.first
  · change z.n+C.n+(A k).n ≤ _
    unfold z; rw [A,bushSize,bushSize,p.ms]
    omega
  · intro x m
    exact (tags x m).elim (fun h => head.separate h zp) (fun h => head.separate h zq)
  · rw [List.length_cons,List.length_cons]
    omega
  intro y m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨(StarWarm.openingGood k).1,.inl ⟨1,2,by decide,
      ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact head.safe
  exact (tags _ m).elim Tagged.safe Tagged.safe

theorem simple (hk : 6 ≤ k) (p : Kit k C N D F) :
    let R := graft (k+1) (chain 1)
    ∃ ys, Play (3*k+8) ys ∧ 2^(1000*Trio.initial) ≤ ys.length ∧
      ∀ y ∈ ys, Good k C R R y := by
  intro R
  have miss : ¬ E (bush (k+3)) R :=
    StarWarm.noLarger (k:=k+1) (smallNo (by rw [RayShape.chainSize]; omega))
  obtain ⟨ws,ok,len,tags⟩ := rows hk p (show E (B k) R from high _ _) R
  have eq : R.n+2*k+6 = 3*k+8+2 := by unfold R; rw [price,RayShape.chainSize]; omega
  rw [eq] at ok
  exact addFirst p miss miss ok len fun _ m => .inr (tags _ m)

private theorem noPair (hk : 6 ≤ k) : ¬ E (bush (k+3)) (pair k) := by
  let f : Fin (k+2) → Tree 1 := Fin.cons (chain 1) (StarWarm.arms k (chain 1))
  intro e
  rcases RayShape.project e with ⟨p,inj,_⟩|⟨j,g⟩
  · have le : k+3 ≤ k+2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  have lt : (f j).n < k+3+1 := by
    cases j using Fin.cases with
    | zero => change (chain 1).n < _; rw [RayShape.chainSize]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => change (chain 1).n < _; rw [RayShape.chainSize]; omega
      | succ _ => change RayShape.tip.n < _; rw [RayShape.tipSize]; omega
  exact smallNo lt g

theorem extra (hk : 6 ≤ k) (p : Kit k C N D F) :
    ∃ ys, Play (3*k+8) ys ∧ 2^(1000*Trio.initial) ≤ ys.length ∧
      ∀ y ∈ ys, Good k C (pair k) (split k) y := by
  have miss : ¬ E (bush (k+3)) (split k) :=
    StarWarm.noLarger (k:=k+1) (smallNo (by rw [bushSize]; omega))
  obtain ⟨ws,ok,len,tags⟩ := rows hk p (splitHigh k) (pair k)
  have eq : (split k).n+2*k+6 = 3*k+8+2+1 := by rw [splitSize]; omega
  rw [eq] at ok
  have head : Tagged k C (pair k) (split k) (pair k) ![pair k,C,A k] :=
    tagged (pairHigh _) (.inr (.inl (ProfileTrees.law.refl _))) p.mh
      (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) p.bm (smaller k)
  apply addFirst p (noPair hk) miss (ws:=![pair k,C,A k]::ws)
  · refine ⟨?_,fun x m => head.separate (tags _ m) (noPairSplit (by omega)),ok⟩
    change (pair k).n+C.n+(A k).n ≤ _
    rw [pairSize,p.ms,A,bushSize]
    omega
  · rw [List.length_cons]
    omega
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact .inl head
  exact .inr (tags _ m)

private theorem choose (hk : 6 ≤ k) (choice : C = X k ∨ C = J k) :
    ∃ N D F, Kit k C N D F := by
  rcases choice with rfl|rfl
  · exact ⟨_,_,_,MixedWarm.kitX hk⟩
  exact ⟨_,_,_,MixedWarm.kitY hk⟩

private theorem package
    (h : ∃ ys, Play (3*(leaves-1)+8) ys ∧ 2^(1000*Trio.initial) ≤ ys.length ∧
      ∀ y ∈ ys, Good (leaves-1) C P Q y) :
    PrefixReplay.Warm (Good (leaves-1) C P Q) := by
  obtain ⟨ys,ok,len,good⟩ := h
  refine ⟨ys,ok,?_,len,good⟩
  intro x m i
  have a : 3 ≤ (A (leaves-1)).n := by rw [A,bushSize]; decide
  exact a.trans (ProfileTrees.mono ((good x m).1 i))

theorem spine (choice : C = X (leaves-1) ∨ C = J (leaves-1)) :
    PrefixReplay.Warm (Good (leaves-1) C
      (graft leaves (chain 1)) (graft leaves (chain 1))) := by
  have hk : 6 ≤ leaves-1 := by decide
  obtain ⟨_,_,_,p⟩ := choose hk choice
  exact package (simple hk p)

theorem path (choice : C = X (leaves-1) ∨ C = J (leaves-1)) :
    PrefixReplay.Warm (Good (leaves-1) C (pair (leaves-1)) (split (leaves-1))) := by
  have hk : 6 ≤ leaves-1 := by decide
  obtain ⟨_,_,_,p⟩ := choose hk choice
  exact package (extra hk p)

#print axioms simple
#print axioms extra
#print axioms spine
#print axioms path
end TreeThree.SevenWarm
end
