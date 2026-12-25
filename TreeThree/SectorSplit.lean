import TreeThree.SectorLimit

/-! Separate a high prefix and a low suffix, retaining optimality on both sides. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {A D : Tree 1} {pre tail ys : List Trio}
variable {P : Trio → Prop} {S : Tree 1 → Prop}

theorem Sector.closed (b : Sector n P S) (w : Within n S x) (h : Match x y) (m : P y) :
    Within n S y := by
  obtain ⟨_,_,g,_,_,u,v⟩ := w
  have hn := b.hn
  obtain ⟨T,V,z,t,d,_⟩ := (classify hn).mp (b.base m)
  refine ⟨_,_,z,t,d,?_⟩
  rcases PairStart.compare (by omega : 6 ≤ n+1) t d
    (TrioNext.law.trans g.2 (TrioNext.law.trans h z.1)) with a|a
  · exact ⟨b.grow u a.1,b.grow v a.2⟩
  exact ⟨b.grow v a.2,b.grow u a.1⟩

theorem Sector.exposed (b : Sector n P S) (m : P x) (lo : ¬ Within n S x) :
    ∃ A, Big (n+1) A ∧ ¬ S A ∧ Reach n A x := by
  obtain ⟨T,V,z,t,v,_⟩ := (classify b.hn).mp (b.base m)
  by_cases h : S T
  · exact ⟨V,v,fun j => lo ⟨_,_,z,t,v,h,j⟩,_,_,Inside.swap z,v,t,ProfileTrees.law.refl _⟩
  exact ⟨T,t,h,_,_,z,t,v,ProfileTrees.law.refl _⟩

theorem Sector.split (b : Sector n P S) (o : Opt t P xs)
    (cuts : ∀ A, ¬ S A → Big (n+1) A → Limit n t A (Within n S) xs) :
    ∃ pre tail, xs=pre++tail ∧ Opt t (fun x => P x ∧ Within n S x) pre ∧
      Opt (t+pre.length) (fun x => P x ∧ ¬ Within n S x) tail := by
  classical
  obtain ⟨pre,tail,rfl,high,start⟩ := splitAt (fun x => ¬ Within n S x) xs
  have hi : ∀ x ∈ pre, Within n S x := fun x m => not_not.mp (high x m)
  obtain ⟨a,d,_⟩ := splitLegal o.1
  obtain ⟨u,v⟩ := List.forall_mem_append.mp o.2.1
  have lo : ∀ x ∈ tail, ¬ Within n S x := by
    rcases start with rfl|⟨y,rest,rfl,h⟩
    · simp
    obtain ⟨A,f,r,k⟩ := b.exposed (v _ (.head _)) h
    exact (cuts A r f pre y rest rfl k).2
  refine ⟨pre,tail,rfl,⟨a,fun x m => ⟨u x m,hi x m⟩,?_⟩,⟨d,fun y m => ⟨v y m,lo y m⟩,?_⟩⟩
  · intro ys p h
    by_contra! more
    have play := DecimalExchange.join (ys:=tail) p (relax d (by omega))
      (fun x m y i e => lo y i (b.closed (h x m).2 e (v y i)))
    have cap := o.2.2 _ play (List.forall_mem_append.mpr ⟨fun x m => (h x m).1,v⟩)
    rw [List.length_append,List.length_append] at cap
    omega
  intro ys p h
  have play := DecimalExchange.join a p (fun x m y i e =>
    (h y i).2 (b.closed (hi x m) e (h y i).1))
  have cap := o.2.2 _ play (List.forall_mem_append.mpr ⟨u,fun x m => (h x m).1⟩)
  rw [List.length_append,List.length_append] at cap
  omega

#print axioms Sector.closed
#print axioms Sector.exposed
#print axioms Sector.split
end TreeThree.AfterSpike
end
