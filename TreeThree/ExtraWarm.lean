import TreeThree.UnaryWarm

/-! Reuse the unary preliminary play with one extra parent on the last arm
of rows seven and eight. In every row two slots now miss D. -/
noncomputable section
namespace TreeThree.ExtraWarm
open TreeResearch
open ProfileTrees (E)
open StarWarm (A B J opening leaves noSmall)
open QuadPhase (Trio cost Play)
open UnaryWarm
variable {k n s : Nat} {T : Tree 1} {x : Trio}
variable {ns : List Nat} {active : Tree 1 → Prop}

def Good (k : Nat) (x : Trio) := UnaryCube.Good k x ∧
  ∃ i j, i ≠ j ∧ ¬ E (x i) (D k) ∧ ¬ E (x j) (D k)

private theorem miss (hk : 6 ≤ k) : ¬ E (B k) (D k) ∧ ¬ E (J k) (D k) :=
  (quietA k).graft (by omega : 2+1 < k+1)

private def Rows (k s : Nat) (ns : List Nat) (active : Tree 1 → Prop) :=
  ∃ ws, Play s ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
    ∀ y ∈ ws, Good k y ∧ ∃ n ∈ ns, Tally k y n ∧ n < 8 ∧
      (n = 2 → ∃ T, active T ∧ y = pair k T)

private theorem Rows.fresh (tail : Rows k (s+1) ns active) (tag : Tally k x n)
    (i j : Fin 3) (ne : i ≠ j) (a : ¬ E (x i) (D k)) (b : ¬ E (x j) (D k))
    (small : n < 8) (unique : n ∉ ns) (reg : n ≠ 2) (fit : cost x ≤ s) :
    Rows k s (n::ns) active := by
  obtain ⟨ws,ok,len,all⟩ := tail
  refine ⟨x::ws,⟨fit,?_,ok⟩,len.trans (Nat.le_succ _),?_⟩
  · intro y m e
    obtain ⟨_,l,mem,g,_⟩ := all y m
    exact unique ((tag.same g e).symm ▸ mem)
  intro y m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨⟨tag.good,i,j,ne,a,b⟩,n,List.mem_cons_self,tag,small,fun h => (reg h).elim⟩
  obtain ⟨g,l,mem,h⟩ := all y m
  exact ⟨g,l,List.mem_cons_of_mem _ mem,h⟩

private theorem Rows.add (tail : Rows k (s+1) ns active) (hk : 6 ≤ k)
    (code : Mark k T 0) (fit : cost (pair k T) ≤ s) (ban : ∀ V, active V → ¬ E T V) :
    Rows k s (2::ns) (fun V => V = T ∨ active V) := by
  obtain ⟨ws,ok,len,all⟩ := tail
  have tag : Tally k (pair k T) 2 := tally (markJ hk) (markJ hk) code
  refine ⟨pair k T::ws,⟨fit,?_,ok⟩,len.trans (Nat.le_succ _),?_⟩
  · intro y m e
    obtain ⟨_,l,_,g,_,shape⟩ := all y m
    obtain ⟨U,a,rfl⟩ := shape (tag.same g e).symm
    exact ban U a (lastCancel e)
  intro y m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨⟨tag.good,0,1,by decide,(miss hk).2,(miss hk).2⟩,2,List.mem_cons_self,
      tag,by decide,fun _ => ⟨T,.inl rfl,rfl⟩⟩
  obtain ⟨a,l,mem,g,lt,shape⟩ := all y m
  refine ⟨a,l,List.mem_cons_of_mem _ mem,g,lt,?_⟩
  intro eq
  obtain ⟨V,h,rfl⟩ := shape eq
  exact ⟨V,.inr h,rfl⟩

private theorem beginRows (hk : 6 ≤ k) : Rows k (3*k+8+9) [2] (branch k) := by
  obtain ⟨ws,ok,len,all⟩ := UnaryWarm.start hk
  refine ⟨ws,ok,len,?_⟩
  intro y m
  refine ⟨?_,all y m⟩
  obtain ⟨n,mem,h,_,shape⟩ := all y m
  obtain ⟨_,_,rfl⟩ := shape (List.mem_singleton.mp mem)
  exact ⟨h.good,0,1,by decide,(miss hk).2,(miss hk).2⟩

theorem warm (hk : 6 ≤ k) :
    ∃ ws, Play (3*k+8) ws ∧ (∀ x ∈ ws, TrioMore.Three x) ∧
      2^(1000*Trio.initial) ≤ ws.length ∧ ∀ x ∈ ws, Good k x := by
  obtain ⟨b,j⟩ := miss hk
  have r : ¬ E (R k) (D k) := noSmall (by rw [rSize,dSize]; omega)
  have h := beginRows hk
  have h := h.fresh (tally (markJ hk) (markD hk) (markR hk)) 0 2 (by decide) j r
    (by decide) (by decide) (by decide) (by rw [cost3,jSize,dSize,rSize]; omega)
  have h := h.fresh (tally (markB hk) (markD hk) (markR hk)) 0 2 (by decide) b r
    (by decide) (by decide) (by decide) (by rw [cost3,bSize,dSize,rSize]; omega)
  have h := h.add hk (markQ hk) (by rw [pair,cost3,jSize,qSize]; omega)
    (by rintro _ ⟨V,m,rfl⟩; exact qz m)
  have h := h.add hk (markP hk) (by rw [pair,cost3,jSize,pSize]; omega)
    (by rintro _ (rfl|⟨V,m,rfl⟩); exact pq k; exact pz m)
  have h := h.add hk (markR hk) (by rw [pair,cost3,jSize,rSize]; omega)
    (by rintro _ (rfl|rfl|⟨V,m,rfl⟩); exact rp k; exact rq k; exact rz m)
  have h := h.fresh (tally (markB hk) (markJ hk) (markD hk)) 0 1 (by decide) b j
    (by decide) (by decide) (by decide) (by rw [cost3,bSize,jSize,dSize]; omega)
  have h := h.fresh (tally (markJ hk) (markJ hk) (markJ hk)) 0 1 (by decide) j j
    (by decide) (by decide) (by decide) (by rw [cost3,jSize]; omega)
  have h := h.fresh (tally (markB hk) (markJ hk) (markJ hk)) 0 1 (by decide) b j
    (by decide) (by decide) (by decide) (by rw [cost3,bSize,jSize]; omega)
  obtain ⟨ws,ok,len,all⟩ := h
  have stay : ∀ x ∈ opening k :: ws, Good k x := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨initial k,1,2,by decide,b,b⟩
    exact (all x m).1
  refine ⟨opening k :: ws,⟨?_,?_,ok⟩,?_,len.trans (Nat.le_succ _),stay⟩
  · rw [opening,cost3,aSize,bSize]
    omega
  · intro y m
    obtain ⟨_,_,_,tag,lt,_⟩ := all y m
    exact tag.start lt
  intro x m i
  have ge : 3 ≤ (A k).n := by rw [aSize]; omega
  exact ge.trans (ProfileTrees.mono ((stay x m).1.1 i))

theorem actual : PrefixReplay.Warm (Good (leaves-1)) := warm (by decide : 6 ≤ leaves-1)

#print axioms warm
#print axioms actual
end TreeThree.ExtraWarm
end
