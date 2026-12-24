import TreeThree.JointWarmRows

/-! An initial triple of stars, three elongated stars, and the
single-upper rows from JointWarmRows protect the new suffix. -/
noncomputable section
namespace TreeThree.JointWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize tip tipSize up upSize upIn project)
open StarWarm (A B J opening leaves fitsA high graft price noLarger more noSmall mapped)
open UnaryWarm (aSize bSize jSize cost3)
open QuadPhase (Trio Play cost Match)
open TrioMore (Three)
variable {k s : Nat} {T U V W W' : Tree 1} {x : Trio}

def triple (k : Nat) : Trio := ![J k,J k,J k]

theorem allJ (k) (i) : E (J k) (triple k i) := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    exact ProfileTrees.law.refl _

theorem second (k) : Good k (triple k) := by
  refine ⟨fun i => ProfileTrees.law.trans (high _ _) (allJ k i),.inr ⟨?_,.inl (allJ k)⟩⟩
  intro i
  exact .inr (allJ k i)

theorem warm (hk : 6 ≤ k) :
    ∃ ws, Play (3*k+8) ws ∧ (∀ x ∈ ws, Three x) ∧
      2^(1000*Trio.initial) ≤ ws.length ∧ ∀ x ∈ ws, Good k x := by
  obtain ⟨_,ws,ok,len,all⟩ := rows hk
  have stay : ∀ x ∈ opening k :: triple k :: ws, Good k x := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨(StarWarm.openingGood _).1,.inl ⟨1,2,by decide,
        ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact second k
    obtain ⟨_,_,rfl,t,w,_⟩ := all x m
    exact good hk t w
  refine ⟨opening k :: triple k :: ws,⟨?_,?_,?_,?_,ok⟩,?_,
    len.trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)),stay⟩
  · rw [opening,cost3,aSize,bSize]
    omega
  · intro y m h
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨f,_,e⟩ := h
      have b := e 1
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 1) with l|l|l <;>
        rw [l] at b <;> exact (mid hk).2 b
    obtain ⟨_,_,rfl,t,w,_⟩ := all y m
    exact (one hk t w).few ((show StarTypes.Two (B k) (opening k) from
      ⟨1,2,by decide,ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩).map h)
  · rw [triple,cost3,jSize]
    omega
  · intro y m h
    obtain ⟨_,_,rfl,_,w,_⟩ := all y m
    obtain ⟨f,inj,e⟩ := h
    obtain ⟨i,z⟩ := Finite.surjective_of_injective inj 2
    have l := e i
    rw [z] at l
    exact w.2.2 (ProfileTrees.law.trans (allJ k i) l)
  intro x m i
  have big : 3 ≤ (A k).n := by rw [aSize]; omega
  exact big.trans (ProfileTrees.mono ((stay x m).1 i))

theorem actual : PrefixReplay.Warm (Good (leaves-1)) := warm (by decide : 6 ≤ leaves-1)

#print axioms allJ
#print axioms second
#print axioms warm
#print axioms actual
end TreeThree.JointWarm
end
