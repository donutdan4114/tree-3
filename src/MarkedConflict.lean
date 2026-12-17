import MarkedLocations
namespace MarkedConflict
open MarkedLocations NativeCharts MarkedSpines
def Aligned (xs : List Site) := ∀ p∈xs, ∀ q∈xs, Compatible p q

theorem unwrap {i j : Nat} {p q : Site} (h : Compatible (under i p) (under j q)) :
    i=j ∧ Compatible p q := by
  obtain ⟨a,b,h⟩ := h
  rcases h with h|h
  · obtain ⟨eq,sub⟩ := List.cons_prefix_cons.mp h
    exact ⟨eq,a,b,Or.inl sub⟩
  · obtain ⟨eq,sub⟩ := List.cons_prefix_cons.mp h
    exact ⟨eq.symm,a,b,Or.inr sub⟩

theorem oneChild (i : Nat) (ss : List (List Site)) (live : 0<(forest i ss).length)
    (align : Aligned (forest i ss)) : ∃ a∈ss, 0<a.length ∧
      a.length=(forest i ss).length ∧ Aligned a := by
  induction ss generalizing i with
  | nil => contradiction
  | cons a as ih =>
    cases a with
    | nil =>
      have eq : forest i ([]::as)=forest (i+1) as := rfl
      rw [eq] at live align ⊢
      obtain ⟨u,hu,r⟩ := ih _ live align
      exact ⟨u,List.mem_cons_of_mem _ hu,r⟩
    | cons p ps =>
      let xs := p::ps
      have mem {u : Site} (h : u∈xs) : under i u∈forest i (xs::as) :=
        List.mem_append_left _ (List.mem_map_of_mem h)
      have later : forest (i+1) as=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u hu
        have cmp := align (under i p) (mem List.mem_cons_self) u (List.mem_append_right _ hu)
        obtain ⟨j,z,_,rfl⟩ := forestMem.mp hu
        have := (unwrap cmp).1; omega
      exact ⟨xs,List.mem_cons_self,by simp [xs],by simp [forest,later,xs],
        fun x hx y hy => (unwrap (align _ (mem hx) _ (mem hy))).2⟩

theorem toChain {v L : Nat} (threshold : v≤L) (f : Form)
    (live : 0<(hot L f).length) (align : Aligned (hot L f)) : RunChain v (hot L f).length f := by
  cases f with
  | node k l e kids =>
    rw [hot] at live align ⊢
    have lead : (atNode L k l e)=if L<k then [([],0)] else [] := by
      have lowL : ¬L<l := by
        intro high
        have yes := List.mem_append_left (forest 0 (kids.map (hot L))) (inRoot.mpr (Or.inr (Or.inl ⟨rfl,high⟩)) :
          (([],1) : Site)∈atNode L k l e)
        exact (by decide : (1:Fin 3)≠0) (align _ yes _ yes).1
      have lowE : ¬L<e := by
        intro high
        have yes := List.mem_append_left (forest 0 (kids.map (hot L))) (inRoot.mpr (Or.inr (Or.inr ⟨rfl,high⟩)) :
          (([],2) : Site)∈atNode L k l e)
        exact (by decide : (2:Fin 3)≠0) (align _ yes _ yes).1
      simp [atNode,lowL,lowE]
    by_cases has : 0<(forest 0 (kids.map (hot L))).length
    · obtain ⟨a,mem,yes,size,aligned⟩ := oneChild _ _ has
        (fun p hp q hq => align _ (List.mem_append_right _ hp) _ (List.mem_append_right _ hq))
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      have rest := toChain threshold g yes aligned
      rw [List.length_append,←size,lead]
      by_cases root : L<k
      · simp only [root,if_pos,List.length_cons,List.length_nil]
        rw [Nat.add_comm]; exact RunChain.take (by omega) hg rest
      · simpa [root] using RunChain.skip (k:=k) (l:=l) (e:=e) hg rest
    · have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos has)
      rw [empty,List.append_nil,lead] at live ⊢
      by_cases root : L<k
      · simp only [root,if_pos,List.length_cons,List.length_nil]
        exact RunChain.last (by omega)
      · simp [root] at live
termination_by sizeOf f
decreasing_by decreasing_tactic

theorem third {xs : List Site} (dist : xs.Nodup) (many : 2<xs.length) (p q : Site) :
    ∃ z∈xs, z≠p ∧ z≠q := by
  classical
  apply Classical.byContradiction; intro no
  have into : ∀ x∈xs, x∈[p,q] := by
    intro x hx
    by_cases a : x=p; simp [a]
    by_cases b : x=q; simp [b]
    exact (no ⟨x,hx,a,b⟩).elim
  have := NativeChildren.count dist into
  simp at this; omega

theorem triple {L v : Nat} (thresh : v≤L) (f : Form) (wf : WellFormed f) (s : CombLevels.Word)
    (fee : CombLevels.weight s≤v)
    (survives : ¬FinalLines.E (CombLevels.tree s) (NativeBranches.real (build f)))
    (many : max 2 (CombLevels.forks s)<(hot L f).length) :
    ∃ p∈hot L f, ∃ q∈hot L f, ∃ z∈hot L f,
      p≠q ∧ p≠z ∧ q≠z ∧ Conflict p q := by
  classical
  let xs := hot L f
  have more : 2<xs.length := by dsimp [xs]; omega
  have nd := nodup L f
  have pair : ∃ p∈xs, ∃ q∈xs, p≠q ∧ Conflict p q := by
    apply Classical.byContradiction; intro no
    have align : Aligned xs := by
      intro p hp q hq
      by_cases eq : p=q
      · subst q
        obtain ⟨z,hz,diff,_⟩ := third nd more p p
        have both : Compatible p z := Classical.byContradiction (fun nc => no ⟨p,hp,z,hz,Ne.symm diff,nc⟩)
        exact ⟨both.1,both.1,Or.inl (List.prefix_refl _)⟩
      · exact Classical.byContradiction (fun nc => no ⟨p,hp,q,hq,eq,nc⟩)
    have chain := toChain thresh f (by dsimp [xs] at more; omega) align
    have limit := cap chain wf fee survives; omega
  obtain ⟨p,hp,q,hq,ne,bad⟩ := pair
  obtain ⟨z,hz,a,b⟩ := third nd more p q
  exact ⟨p,hp,q,hq,z,hz,ne,Ne.symm a,Ne.symm b,bad⟩
#print axioms triple
end MarkedConflict
