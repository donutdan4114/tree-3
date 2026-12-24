import TreeThree.UnaryWarmMark

/-! The only repeated sum corresponds to two elongated arms
with a varying third arm. In this case cancel the common pair. -/
noncomputable section
namespace TreeThree.UnaryWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (node tip tipIn child up upIn bush bushSize upSize tipSize project align)
open StarWarm (A B J X opening graft price smallNo noSmall high mapped more leaves)
open QuadPhase (Trio cost Play Match)
open UnaryCube (Good)
variable {k i j n s : Nat} {T U V W : Tree 1} {x y : Trio}

variable {ns : List Nat} {active : Tree 1 → Prop}

def pair (k : Nat) (T : Tree 1) : Trio := ![J k,J k,T]

def Run (k s : Nat) (ns : List Nat) (active : Tree 1 → Prop) :=
    ∃ ws, Play s ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ y ∈ ws, ∃ n ∈ ns, Tally k y n ∧ n < 8 ∧ (n = 2 → ∃ T, active T ∧ y = pair k T)

theorem Run.fresh (tail : Run k (s+1) ns active) (tag : Tally k x n)
    (small : n < 8) (unique : n ∉ ns) (reg : n ≠ 2) (fit : cost x ≤ s) :
    Run k s (n::ns) active := by
  obtain ⟨ws,ok,len,all⟩ := tail
  refine ⟨x::ws,⟨fit,?_,ok⟩,len.trans (Nat.le_succ _),?_⟩
  · intro y m e
    obtain ⟨l,mem,g,_⟩ := all y m
    exact unique ((tag.same g e).symm ▸ mem)
  intro y m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨n,List.mem_cons_self,tag,small,fun h => (reg h).elim⟩
  obtain ⟨l,mem,g⟩ := all y m
  exact ⟨l,List.mem_cons_of_mem _ mem,g⟩

theorem Run.add (tail : Run k (s+1) ns active) (hk : 6 ≤ k)
    (code : Mark k T 0) (fit : cost (pair k T) ≤ s) (ban : ∀ V, active V → ¬ E T V) :
    Run k s (2::ns) (fun V => V = T ∨ active V) := by
  obtain ⟨ws,ok,len,all⟩ := tail
  have tag : Tally k (pair k T) 2 := tally (markJ hk) (markJ hk) code
  refine ⟨pair k T::ws,⟨fit,?_,ok⟩,len.trans (Nat.le_succ _),?_⟩
  · intro y m e
    obtain ⟨l,_,g,_,shape⟩ := all y m
    obtain ⟨U,a,rfl⟩ := shape (tag.same g e).symm
    exact ban U a (lastCancel e)
  intro y m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨2,List.mem_cons_self,tag,by decide,fun _ => ⟨T,.inl rfl,rfl⟩⟩
  obtain ⟨l,mem,g,lt,shape⟩ := all y m
  refine ⟨l,List.mem_cons_of_mem _ mem,g,lt,?_⟩
  intro eq
  obtain ⟨V,h,rfl⟩ := shape eq
  exact ⟨V,.inr h,rfl⟩

def branch (k : Nat) (T : Tree 1) := ∃ V, ¬ E (A k) V ∧ T = Z k V

theorem cost3 (T U V) : cost ![T,U,V] = T.n+U.n+V.n := rfl

theorem start (hk : 6 ≤ k) : Run k (3*k+8+9) [2] (branch k) := by
  obtain ⟨us,ok,len,low⟩ := StarWarm.payload
  let f (V : Tree 1) := pair k (Z k V)
  have play : Play (3*k+8+9) (us.map f) := by
    refine mapped (i:=3*k+10) (f:=f) (fun h => zCancel (lastCancel h)) ?_ ok (by omega)
    intro V
    rw [show f V = ![J k,J k,Z k V] from rfl,cost3,jSize,zSize]
    omega
  refine ⟨_,play,by rw [List.length_map]; exact len,?_⟩
  intro y m
  obtain ⟨V,l,rfl⟩ := List.mem_map.mp m
  have miss : ¬ E (A k) V := fun e =>
    (low _ l).2 (ProfileTrees.law.trans (more (by omega : 7 ≤ k+1)) e)
  exact ⟨2,List.mem_cons_self,tally (markJ hk) (markJ hk) (markZ hk miss),
    by decide,fun _ => ⟨_,⟨V,miss,rfl⟩,rfl⟩⟩

theorem rows (hk : 6 ≤ k) :
    ∃ ns active, Run k (3*k+8+1) ns active := by
  have h := start hk
  have h := h.fresh (tally (markJ hk) (markD hk) (markD hk))
    (by decide) (by decide) (by decide) (by rw [cost3,jSize,dSize]; omega)
  have h := h.fresh (tally (markB hk) (markD hk) (markD hk))
    (by decide) (by decide) (by decide) (by rw [cost3,bSize,dSize]; omega)
  have h := h.add hk (markQ hk) (by rw [pair,cost3,jSize,qSize]; omega)
    (by rintro _ ⟨V,m,rfl⟩; exact qz m)
  have h := h.add hk (markP hk) (by rw [pair,cost3,jSize,pSize]; omega)
    (by rintro _ (rfl|⟨V,m,rfl⟩); exact pq k; exact pz m)
  have h := h.add hk (markR hk) (by rw [pair,cost3,jSize,rSize]; omega)
    (by rintro _ (rfl|rfl|⟨V,m,rfl⟩); exact rp k; exact rq k; exact rz m)
  have h := h.fresh (tally (markB hk) (markJ hk) (markD hk))
    (by decide) (by decide) (by decide) (by rw [cost3,bSize,jSize,dSize]; omega)
  have h := h.fresh (tally (markJ hk) (markJ hk) (markJ hk))
    (by decide) (by decide) (by decide) (by rw [cost3,jSize]; omega)
  have h := h.fresh (tally (markB hk) (markJ hk) (markJ hk))
    (by decide) (by decide) (by decide) (by rw [cost3,bSize,jSize]; omega)
  exact ⟨_,_,h⟩

theorem initial (k) : Good k (opening k) := by
  refine ⟨?_,.inl ⟨1,2,by decide,ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ProfileTrees.law.refl _
  · exact StarWarm.fitsA _
  exact StarWarm.fitsA _

theorem warm (hk : 6 ≤ k) :
    ∃ ws, Play (3*k+8) ws ∧ (∀ x ∈ ws, TrioMore.Three x) ∧
      2^(1000*Trio.initial) ≤ ws.length ∧ ∀ x ∈ ws, Good k x := by
  obtain ⟨_,_,ws,ok,len,all⟩ := rows hk
  have stay : ∀ x ∈ opening k :: ws, Good k x := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact initial k
    obtain ⟨_,_,tag,_⟩ := all x m
    exact tag.good
  refine ⟨opening k :: ws,⟨?_,?_,ok⟩,?_,len.trans (Nat.le_succ _),stay⟩
  · rw [opening,cost3,aSize,bSize]
    omega
  · intro y m
    obtain ⟨_,_,tag,lt,_⟩ := all y m
    exact tag.start lt
  intro x m i
  have ge : 3 ≤ (A k).n := by rw [aSize]; omega
  exact ge.trans (ProfileTrees.mono ((stay x m).1 i))

theorem actual : PrefixReplay.Warm (Good (leaves-1)) := warm (by decide : 6 ≤ leaves-1)

#print axioms Run.fresh
#print axioms Run.add
#print axioms start
#print axioms rows
#print axioms warm
#print axioms actual
end TreeThree.UnaryWarm
end
