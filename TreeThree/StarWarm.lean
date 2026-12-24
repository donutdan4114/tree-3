import TreeThree.StarWarmPayload

/-! An uncapped Three play of sufficient length for the three star
exchanges. All arms contain the smaller star. The opening has two
larger stars, and each remaining move has a larger star and three
arms strictly bigger than the smaller star. -/
noncomputable section
namespace TreeThree.StarWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up chain bushSize upSize)
open QuadPhase (Trio cost Match Play)
open TrioMore (Three)
variable {k s t : Nat} {a b x y : Tree 1} {p : Trio} {xs : List (Tree 1)}

def A (k : Nat) := bush (k+1)
def B (k : Nat) := bush (k+2)
def X (k : Nat) := up (A k)
def J (k : Nat) := graft k (chain 1)
def opening (k : Nat) : Trio := ![A k,B k,B k]
def second (k : Nat) : Trio := ![B k,X k,X k]
def move (k : Nat) (a x : Tree 1) : Trio := ![B k,a,graft k x]

theorem fitsA (k : Nat) : E (A k) (B k) := more (by omega)
theorem notXA (k : Nat) : ¬ E (X k) (B k) := by
  intro e
  have eq : (X k).n = (B k).n := by simp [A,B,X]; omega
  have := RayShape.arity (TrioNext.reverse e eq) eq.le
  omega

theorem notBX (k : Nat) : ¬ E (B k) (X k) := by
  intro e
  have eq : (X k).n = (B k).n := by simp [A,B,X]; omega
  have := RayShape.arity e eq.le
  omega

theorem moveCost (k a x) : cost (move k a x) = (k+3)+a.n+(k+1+x.n) := by
  change (B k).n+a.n+(graft k x).n = _
  rw [B,bushSize,price]
  omega

theorem moveCancel (e : Match (move k a x) (move k a y)) : E x y := by
  have rel (T) : move k a T = TagTail.put ![B k,a,a] 2 (graft k T) := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [rel,rel] at e
  exact reflect (Second.putCancel e)

theorem rowPlay (ok : TreeLegal s xs) (fit : s+2*k+4+a.n ≤ t) :
    Play t (xs.map (move k a)) :=
  mapped (i:=2*k+4+a.n) (f:=move k a) (fun e => moveCancel e)
    (fun _ => by rw [moveCost]; omega) ok (by omega)

def Good (k : Nat) (p : Trio) :=
    (∀ i, E (A k) (p i)) ∧
    (∃ i j, i ≠ j ∧ (A k).n < (p i).n ∧ (A k).n < (p j).n) ∧
      ((∃ i j, i ≠ j ∧ E (B k) (p i) ∧ E (B k) (p j)) ∨
       ((∃ i, E (B k) (p i)) ∧ ∀ j, (A k).n < (p j).n))

theorem Good.three (h : Good k p) (hk : 1 ≤ k) : Three p := by
  intro i
  apply le_trans _ (ProfileTrees.mono (h.1 i))
  rw [A,bushSize]
  omega

theorem openingGood (k) : Good k (opening k) := by
  refine ⟨?_,⟨1,2,by decide,?_,?_⟩,.inl ⟨1,2,by decide,
    ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩⟩
  · intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact ProfileTrees.law.refl _
    · exact fitsA _
    exact fitsA _
  all_goals change (A k).n < (B k).n; simp [A,B]

theorem goodTail (ga : E (A k) a) (gb : E (A k) b)
    (ba : (A k).n < a.n) (bb : (A k).n < b.n) : Good k ![B k,a,b] := by
  refine ⟨?_,⟨1,2,by decide,ba,bb⟩,.inr ⟨⟨0,ProfileTrees.law.refl _⟩,?_⟩⟩
  · intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact fitsA _
    · exact ga
    exact gb
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · change (A k).n < (B k).n
    simp [A,B]
  · exact ba
  exact bb

theorem goodMove (ga : E (A k) a) (ba : (A k).n < a.n)
    (size : 2 ≤ x.n) : Good k (move k a x) :=
  goodTail ga (high k x) ba (by rw [price,A,bushSize]; omega)

theorem antiOpen (na : ¬ E (B k) a) (nb : ¬ E (B k) b) :
    ¬ Match (opening k) ![B k,a,b] := by
  have fixed {i : Fin 3} (h : E (B k) (![B k,a,b] i)) : i = 0 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · rfl
    · exact (na h).elim
    exact (nb h).elim
  rintro ⟨_,inj,h⟩
  exact (by decide : (1:Fin 3) ≠ 2) (inj ((fixed (h 1)).trans (fixed (h 2)).symm))

theorem antiSecond (low : ¬ E (A k) x) :
    ¬ Match (second k) (move k a x) := by
  have fixed {i : Fin 3} (h : E (X k) (move k a x i)) : i = 1 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact (notXA k h).elim
    · rfl
    exact (noStem low h).elim
  rintro ⟨_,inj,h⟩
  exact (by decide : (1:Fin 3) ≠ 2) (inj ((fixed (h 1)).trans (fixed (h 2)).symm))

theorem antiMove (low : ¬ E (A k) y) (small : ¬ E (A k) x) :
    ¬ Match (move k (X k) a) (move k (graft k x) y) := by
  rintro ⟨f,_,h⟩
  have e := h 1
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 1) with p|p|p <;> rw [p] at e
  · exact notXA k e
  · exact noStem small e
  exact noStem low e

theorem general (hk : 6 ≤ k) :
    ∃ ws, Play (3*k+8) ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ p ∈ ws, Good k p := by
  obtain ⟨us,ok,len,low⟩ := payload
  have usLow (u) (m : u ∈ us) : ¬ E (A k) u :=
    fun e => (low u m).2 (ProfileTrees.law.trans (more (show 7 ≤ k+1 by omega)) e)
  have shortLow (u) (m : u ∈ short) : ¬ E (A k) u :=
    smallNo (by have := (shortSize m).2; omega)
  have twoLow : ¬ E (A k) (chain 1) := smallNo (by rw [RayShape.chainSize]; omega)
  let rows := short.map (move k (X k)) ++ us.map (move k (J k))
  have tail : Play (3*k+8+1+1) rows := by
    apply DecimalExchange.join (rowPlay shortPlay
      (a:=X k) (k:=k) (by rw [X,A,upSize,bushSize]; omega))
    · apply rowPlay ok
      rw [List.length_map,show short.length = 4 by rfl,J,price,RayShape.chainSize]
      omega
    intro p m q n
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,u,rfl⟩ := List.mem_map.mp n
    exact antiMove (usLow _ u) twoLow
  have keeps (p) (m : p ∈ rows) :
      Good k p ∧ ¬ Match (opening k) p ∧ ¬ Match (second k) p := by
    rcases List.mem_append.mp m with l|r
    · obtain ⟨a,u,rfl⟩ := List.mem_map.mp l
      exact ⟨goodMove (RayShape.upIn _) (by rw [X,upSize]; omega) (shortSize u).1,
        antiOpen (notBX k) (noLarger (shortLow _ u)),antiSecond (shortLow _ u)⟩
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp r
    exact ⟨goodMove (high _ _) (by rw [J,price,A,bushSize,RayShape.chainSize]; omega)
        (low _ u).1,antiOpen (noLarger twoLow) (noLarger (usLow _ u)),antiSecond (usLow _ u)⟩
  refine ⟨opening k :: second k :: rows,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,fun p m => (keeps p m).2.2,tail⟩
    · change (A k).n+(B k).n+(B k).n ≤ _
      rw [A,B,bushSize,bushSize]
      omega
    · intro p m
      rcases List.mem_cons.mp m with rfl|r
      · exact antiOpen (notBX k) (notBX k)
      exact (keeps p r).2.1
    change (B k).n+(X k).n+(X k).n ≤ _
    rw [X,A,B,bushSize,upSize,bushSize]
    omega
  · unfold rows
    rw [List.length_cons,List.length_cons,List.length_append,List.length_map,List.length_map]
    omega
  intro p m
  rcases List.mem_cons.mp m with rfl|m
  · exact openingGood k
  rcases List.mem_cons.mp m with rfl|m
  · have lt : (A k).n < (X k).n := by rw [X,upSize]; omega
    exact goodTail (RayShape.upIn _) (RayShape.upIn _) lt lt
  exact (keeps p m).1

def leaves := 281474976710654

theorem actual :
    ∃ ws, Play Trio.initial ws ∧ (∀ x ∈ ws, Three x) ∧
      2^(1000*Trio.initial) ≤ ws.length ∧ ∀ x ∈ ws,
        (∀ i, E (bush leaves) (x i)) ∧
        (∃ i j, i ≠ j ∧ (bush leaves).n < (x i).n ∧ (bush leaves).n < (x j).n) ∧
        ((∃ i j, i ≠ j ∧ E (bush (leaves+1)) (x i) ∧ E (bush (leaves+1)) (x j)) ∨
         ((∃ i, E (bush (leaves+1)) (x i)) ∧ ∀ j, (bush leaves).n < (x j).n)) := by
  obtain ⟨ws,ok,len,good⟩ := general (k:=leaves-1) (by decide)
  exact ⟨ws,ok,fun _ m => (good _ m).three (by decide),len,good⟩

#print axioms general
#print axioms actual
end TreeThree.StarWarm
end
