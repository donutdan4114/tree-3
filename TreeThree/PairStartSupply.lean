import TreeThree.PairStartRows
noncomputable section
namespace TreeThree.PairStart
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open MiddleCut (Pairs bTop literal)
open MiddleSingle (Large Single Tall tall line)
open RayShape (chain chainSize)
open StarWarm (graft price reflect noLarger)

theorem supplyPrefix (eq : k = leaves-1) {n : Nat} (enough : n < 2^(1000*Trio.initial)) :
    ∃ us : List (Tree 1), TreeLegal 7 us ∧ n ≤ us.length ∧
      ∀ V ∈ us, Big k (graft k V) := by
  obtain ⟨xs,play,len,all⟩ := StarWarm.payload
  have large := enough.trans_le len
  obtain ⟨p,tail,r⟩ := splitLegal
    (xs:=xs.take (n)) (ys:=xs.drop (n)) (by rw [List.take_append_drop]; exact play)
  have someX : (xs.drop (n)).length ≠ 0 := by rw [List.length_drop]; omega
  obtain ⟨W,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (Nat.pos_of_ne_zero someX))
  refine ⟨_,p,by rw [List.length_take]; omega,?_⟩
  intro V h
  obtain ⟨v,l⟩ := all _ (List.mem_of_mem_take h)
  apply graftBig (by subst k; decide : 6 ≤ k) _ l
  by_contra! small
  have edge := TrioNext.reverse (RayShape.edge v) (by rw [chainSize]; omega)
  exact r V h W m (ProfileTrees.law.trans edge (RayShape.edge (all W (List.mem_of_mem_drop m)).1))

theorem runPrefix (eq : k = leaves-1) {n : Nat} (enough : n < 2^(1000*Trio.initial)) :
    ∃ ws, Play (3*(k+3)+2) ws ∧ n ≤ ws.length ∧ ∀ x ∈ ws, Large k x := by
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨us,play,len,info⟩ := supplyPrefix eq enough
  obtain ⟨p,h⟩ := warmSpec hk
  let F := fun V => row k (dd k) (graft k V)
  have tail : Play (3*(k+3)+2+(warm k).length) (us.map F) := by
    refine StarWarm.mapped (f:=F) (i:=3*k+8) ?_ ?_ play (by rw [show (warm k).length = 4 by rfl]; omega)
    · intro U V e
      have put (W) : F W = TagTail.put ![B k,dd k,dd k] 2 (graft k W) := by
        funext i
        rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
      rw [put,put] at e
      exact reflect (Second.putCancel e)
    intro V
    unfold F
    rw [row,cost3,bSize,(small k).2.2,price]
    omega
  refine ⟨_,DecimalExchange.join p tail ?_,by rw [List.length_append,List.length_map]; omega,
    List.forall_mem_append.mpr ⟨fun x m => (h x m).1,?_⟩⟩
  · intro x m y l
    obtain ⟨V,v,rfl⟩ := List.mem_map.mp l
    exact (h x m).2 _ (info _ v)
  intro y m
  obtain ⟨V,v,rfl⟩ := List.mem_map.mp m
  exact ok hk (first hk).2.2 (info _ v)

theorem supply (eq : k = leaves-1) :
    ∃ us : List (Tree 1), TreeLegal 7 us ∧ 20*(k+3) ≤ us.length ∧
      ∀ V ∈ us, Big k (graft k V) := by
  apply supplyPrefix eq
  exact lt_of_le_of_lt (by subst k; decide : 20*(k+3) ≤ 1000*Trio.initial)
    (Nat.lt_two_pow_self)

theorem run (eq : k = leaves-1) :
    ∃ ws, Play (3*(k+3)+2) ws ∧ 20*(k+3) ≤ ws.length ∧ ∀ x ∈ ws, Large k x := by
  apply runPrefix eq
  exact lt_of_le_of_lt (by subst k; decide : 20*(k+3) ≤ 1000*Trio.initial)
    (Nat.lt_two_pow_self)

#print axioms supplyPrefix
#print axioms runPrefix
#print axioms supply
#print axioms run
end TreeThree.PairStart
end
