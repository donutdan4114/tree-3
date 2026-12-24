import TreeThree.MixedWarmBase

/-! Four successive upper-arm choices suffice before the long payload.
A single extension D gives the short row its initial allowance of three. -/
noncomputable section
namespace TreeThree.MixedWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up chain bushSize)
open QuadPhase (Trio Play Match cost)
open TrioMore (Three)
open StarWarm (A B X J opening graft high price smallNo noSmall
  more short shortSize shortPlay mapped leaves)
variable {k : Nat} {M N D T U V W : Tree 1} {F : Tree 1 → Tree 1}

def Good (k : Nat) (M : Tree 1) (x : Trio) :=
  StarSpare.High (A k) x ∧ (StarTypes.Two (B k) x ∨
    (StarTypes.Large (A k) x ∧ ∃ i j, i ≠ j ∧ E (B k) (x i) ∧ E M (x j)))

private theorem start (k M) : Good k M (opening k) := by
  refine ⟨(StarWarm.openingGood k).1,.inl ?_⟩
  exact ⟨1,2,by decide,ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩

private theorem good (top : E (B k) T) (left : E M U)
    (mh : E (A k) M) (ms : M.n = k+3)
    (vh : E (A k) V) (vs : k+3 ≤ V.n) : Good k M ![T,U,V] := by
  have th := ProfileTrees.law.trans (StarWarm.fitsA k) top
  have uh := ProfileTrees.law.trans mh left
  refine ⟨?_,.inr ⟨?_,0,1,by decide,top,left⟩⟩
  · intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact th
    · exact uh
    exact vh
  have tl := ProfileTrees.mono top
  have ul := ProfileTrees.mono left
  rw [B,bushSize] at tl
  intro i
  rw [A,bushSize]
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · change _ < T.n
    omega
  · change _ < U.n
    omega
  change _ < V.n
  omega

private theorem only {i : Fin 3} (a : ¬ E (B k) U) (b : ¬ E (B k) V)
    (h : E (B k) (![T,U,V] i)) : i = 0 := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · rfl
  · exact (a h).elim
  exact (b h).elim

private theorem avoidOpen (a : ¬ E (B k) U) (b : ¬ E (B k) V) :
    ¬ Match (opening k) ![T,U,V] := by
  rintro ⟨p,inj,h⟩
  exact (by decide : (1:Fin 3) ≠ 2)
    (inj ((only a b (h 1)).trans (only a b (h 2)).symm))

private theorem avoidHead (b : ¬ E (B k) V)
    (c : ¬ E M V) (d : ¬ E D V) : ¬ Match ![B k,M,D] ![T,U,V] := by
  rintro ⟨p,inj,h⟩
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj 2
  have e := h i
  rw [hi] at e
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact b e
  · exact c e
  exact d e

private theorem largeUpper (a : ¬ E (B k) U) (b : ¬ E (B k) V)
    (sz : 2 ≤ W.n) : ¬ Match ![graft (k+1) W,M,N] ![B k,U,V] := by
  rintro ⟨p,_,h⟩
  have g := h 0
  have e := only a b (ProfileTrees.law.trans (high (k+1) W) g)
  rw [e] at g
  exact noSmall (T:=graft (k+1) W) (U:=B k) (by rw [price,B,bushSize]; omega) g

def upper (k : Nat) (M N W : Tree 1) : Trio := ![graft (k+1) W,M,N]
def middle (k : Nat) (F : Tree 1 → Tree 1) (N V : Tree 1) : Trio := ![B k,F V,N]

private theorem upperCancel (h : Match (upper k M N W) (upper k M N V)) : E W V := by
  have eq (T) : upper k M N T = TagTail.put ![M,M,N] 0 (graft (k+1) T) := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq,eq] at h
  exact StarWarm.reflect (Second.putCancel h)

private theorem middleCancel (p : Kit k M N D F)
    (h : Match (middle k F N W) (middle k F N V)) : E W V := by
  have eq (T) : middle k F N T = TagTail.put ![B k,N,N] 1 (F T) := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq,eq] at h
  exact p.cancel _ _ (Second.putCancel h)

private theorem upperPlay (p : Kit k M N D F) :
    Play (3*k+8+3) (short.map (upper k M N)) := by
  apply mapped (i:=3*k+8) (f:=upper k M N) (fun h => upperCancel h) _ shortPlay (by omega)
  intro U
  change (graft (k+1) U).n+M.n+N.n ≤ _
  rw [price,p.ms,p.ns]
  omega

private theorem middlePlay (p : Kit k M N D F) {us} (ok : TreeLegal 7 us) :
    Play (3*k+8+3+(short.map (upper k M N)).length) (us.map (middle k F N)) := by
  refine mapped (i:=3*k+8) (f:=middle k F N) (fun h => middleCancel p h) ?_ ok ?_
  · intro U
    change (B k).n+(F U).n+N.n ≤ _
    rw [B,bushSize,p.ns]
    have := p.fee U
    omega
  rw [List.length_map,show short.length = 4 by rfl]
  omega

theorem general (hk : 6 ≤ k) (p : Kit k M N D F) :
    ∃ ws, Play (3*k+8) ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ x ∈ ws, Good k M x := by
  obtain ⟨us,ok,len,low⟩ := StarWarm.payload
  have miss (V) (m : V ∈ us) : ¬ E (A k) V :=
    fun e => (low _ m).2 (ProfileTrees.law.trans (more (by omega : 7 ≤ k+1)) e)
  let rows := short.map (upper k M N) ++ us.map (middle k F N)
  have tail : Play (3*k+8+3) rows := by
    apply DecimalExchange.join (upperPlay p) (middlePlay p ok)
    intro a l b r
    obtain ⟨W,m,rfl⟩ := List.mem_map.mp l
    obtain ⟨V,n,rfl⟩ := List.mem_map.mp r
    exact largeUpper (p.ban _ (miss _ n)) p.bn (shortSize m).1
  have dn : ¬ E D N := noSmall (by rw [p.ns,p.ds]; omega)
  have keeps (x) (m : x ∈ rows) :
      Good k M x ∧ ¬ Match (opening k) x ∧
      ¬ Match ![B k,M,M] x ∧ ¬ Match ![B k,M,D] x := by
    rcases List.mem_append.mp m with l|r
    · obtain ⟨W,_,rfl⟩ := List.mem_map.mp l
      exact ⟨good (high _ _) (ProfileTrees.law.refl _) p.mh p.ms p.nh p.ns.ge,
        avoidOpen p.bm p.bn,avoidHead p.bn p.mn p.mn,avoidHead p.bn p.mn dn⟩
    obtain ⟨V,n,rfl⟩ := List.mem_map.mp r
    exact ⟨good (ProfileTrees.law.refl _) (p.hit _ (low _ n).1) p.mh p.ms p.nh p.ns.ge,
      avoidOpen (p.ban _ (miss _ n)) p.bn,avoidHead p.bn p.mn p.mn,avoidHead p.bn p.mn dn⟩
  refine ⟨opening k :: ![B k,M,M] :: ![B k,M,D] :: rows,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,fun x m => (keeps _ m).2.2.2,tail⟩
    · change (A k).n+(B k).n+(B k).n ≤ _
      rw [A,B,bushSize,bushSize]
      omega
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact avoidOpen p.bm p.bm
      rcases List.mem_cons.mp m with rfl|m
      · exact avoidOpen p.bm p.bd
      exact (keeps _ m).2.1
    · change (B k).n+M.n+M.n ≤ _
      rw [B,bushSize,p.ms]
      omega
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact avoidHead p.bd p.md p.md
      exact (keeps _ m).2.2.1
    change (B k).n+M.n+D.n ≤ _
    rw [B,bushSize,p.ms,p.ds]
    omega
  · unfold rows
    simp only [List.length_cons,List.length_append,List.length_map]
    omega
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact start _ _
  rcases List.mem_cons.mp m with rfl|m
  · exact good (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) p.mh p.ms p.mh p.ms.ge
  rcases List.mem_cons.mp m with rfl|m
  · exact good (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) p.mh p.ms p.dh
      (by rw [p.ds]; omega)
  exact (keeps _ m).1

theorem actual {M N : Tree 1} (cases :
    (M = up (bush leaves) ∧ N = StarForms.Elong leaves) ∨
    (M = StarForms.Elong leaves ∧ N = up (bush leaves))) :
    ∃ ws, Play Trio.initial ws ∧ (∀ x ∈ ws, Three x) ∧
      2^(1000*Trio.initial) ≤ ws.length ∧ ∀ x ∈ ws,
        StarSpare.High (bush leaves) x ∧ (StarTypes.Two (bush (leaves+1)) x ∨
          (StarTypes.Large (bush leaves) x ∧
            ∃ i j, i ≠ j ∧ E (bush (leaves+1)) (x i) ∧ E M (x j))) := by
  have hk : 6 ≤ leaves-1 := by decide
  obtain ⟨D,F,p⟩ : ∃ D F, Kit (leaves-1) M N D F := by
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,kitX hk⟩
    exact ⟨_,_,kitY hk⟩
  obtain ⟨ws,ok,len,good⟩ := general hk p
  refine ⟨ws,ok,?_,len,good⟩
  intro x m i
  have h : 3 ≤ (A (leaves-1)).n := by rw [A,bushSize]; decide
  exact h.trans (ProfileTrees.mono ((good _ m).1 i))

#print axioms general
#print axioms actual
end TreeThree.MixedWarm
end
