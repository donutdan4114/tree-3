import TreeThree.ExtraCapForest

/-! Domination under sum contexts and a fixed terminal root.
The green unary cut at the outer level exposes exactly the same bag
recurrence at budget n after the one-unit root charge. -/
namespace TreeThree.ExtraCap
open TreeResearch Upper Trim

theorem right (a b : Code) (n : Nat) :
    Trim.bound b n ≤ Trim.bound (.sum a b) n := by
  induction b using Trim.wf.induction generalizing n with
  | h b ih =>
    apply bound_le_iff.mpr
    refine ⟨Trim.base ..,?_⟩
    intro s mem
    have m : (.sum a s.1,.sum .empty s.2) ∈ cuts (.sum a b) n := by
      rw [cuts]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩))
    exact (ih s.1 ⟨n,s,mem,rfl⟩ _).trans (Trim.step m)

/-- Preserve a whole future game in the right component of a sum. -/
theorem shift {a b n k} (play : Sequence a n k) :
    Trim.bound b (n+k) ≤ Trim.bound (.sum a b) n := by
  induction k generalizing a n with
  | zero => exact right ..
  | succ k ih =>
    obtain ⟨xs,ok,valid,len⟩ := play
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨s,m,⟨r,reflect,rep⟩,_⟩ := Trim.descent (valid x (.head _)) ok.1
      obtain ⟨ys,leg,all,sz,_⟩ := Upper.lift ok.2.2 reflect
        (fun y h => rep y (valid y (.tail _ h)) (ok.2.1 y h))
      have mem : (.sum s.1 b,.sum s.2 .empty) ∈ cuts (.sum a b) n := by
        rw [cuts]
        exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))
      rw [show n+(k+1) = n+1+k by omega]
      exact (ih (a:=s.1) ⟨ys,leg,all,sz.trans (Nat.succ.inj len)⟩).trans (Trim.step mem)

theorem product (b : Code) (n : Nat) :
    Trim.bound b n ≤ Trim.bound (.prod .unit b) n := by
  induction b using Trim.wf.induction generalizing n with
  | h b ih =>
    apply bound_le_iff.mpr
    refine ⟨Trim.base ..,?_⟩
    intro s mem
    have m : (.sum (.prod .empty b) (.prod .unit s.1),.prod .unit s.2) ∈
        cuts (.prod .unit b) n := by
      rw [cuts]
      exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨(.empty,.unit),by rw [cuts]; exact .head _,
          List.mem_map.mpr ⟨s,mem,rfl⟩⟩⟩
    exact ((ih s.1 ⟨n,s,mem,rfl⟩ _).trans (right (.prod .empty b) _ _)).trans (Trim.step m)

theorem terminal {a b n} {s : Split} (m : s ∈ cuts b n) :
    Trim.bound (.tree a [s.1]) (n+1+1) ≤ Trim.bound (.tree a [b]) (n+1) := by
  apply Trim.step (s:=(.tree a [s.1],.tree a [b]))
  rw [cuts]
  refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨[],Joint.nil_mem ..,List.mem_map.mpr ⟨_,?_,rfl⟩⟩⟩
  exact root_cases.mpr (.inr ⟨[],b,[],s,rfl,rfl,by simpa using m,rfl⟩)

theorem wrap (a b : Code) (n : Nat) :
    Trim.bound b n + 1 ≤ Trim.bound (.tree a [b]) (n+1) := by
  induction b using Trim.wf.induction generalizing n with
  | h b ih =>
    have base := Trim.base (.tree a [b]) (n+1)
    suffices Trim.bound b n ≤ Trim.bound (.tree a [b]) (n+1) - 1 by omega
    apply bound_le_iff.mpr
    refine ⟨by omega,?_⟩
    intro s mem
    have := (ih s.1 ⟨n,s,mem,rfl⟩ (n+1)).trans (terminal (a:=a) mem)
    omega

/-- One green root costs one.  Its first unary cut closes off new root
matches, leaving a sum of old terminals and a bag of surviving arms. -/
theorem rootOne {a x n} (vx : Valid (.tree .unit [a]) x)
    (cheap : cost x ≤ n) :
    ∃ b ys, Covers (.tree .unit [a]) (.tree b ys) x ∧
      Trim.bound (.sum a (.prod .unit (.bag (.tree b ys)))) (n+1) + 1 ≤
        Trim.bound (.tree .unit [a]) (n+1) := by
  obtain ⟨s,m,r,_⟩ := Trim.descent vx cheap
  obtain ⟨b,ys,eq⟩ := treeShape m
  refine ⟨b,ys,eq ▸ r,?_⟩
  let label := Code.sum a (.prod .unit (.bag s.1))
  have k : (.tree .empty [label],.tree .unit [a]) ∈ cuts (.tree .unit [a]) (n+1) := by
    rw [cuts]
    refine List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨[s],?_,List.mem_map.mpr ⟨_,?_,rfl⟩⟩⟩
    · exact Joint.cons_mem.mpr ⟨n,by have := vx.tree_pos; omega,by omega,by simpa using m,Joint.nil_mem ..⟩
    exact root_cases.mpr (.inl ⟨(.empty,.unit),by rw [cuts]; exact .head _,rfl⟩)
  rw [←eq]
  exact (wrap _ _ _).trans (Trim.step k)

#print axioms shift
#print axioms rootOne
end TreeThree.ExtraCap
