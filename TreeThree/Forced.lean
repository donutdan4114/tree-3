import TreeThree.Blocks
import TreeThree.DTwo

/-! Every optimal TREE(3) play has one of two four-term openings.
Vertex numbering may change per tree. The colour permutation is global. -/
namespace TreeThree.Forced
open TreeResearch GlobalExchange Small Opening DGoal
open OpeningHC (D)
open MultiOrder (W paint)
open FriedmanOrderBridge (TREE)

def Starts (xs : List Bi) : Prop :=
  ∃ x y z tail p, xs = x::y::z::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    (p = F ∨ p = L) ∧ DFour.Wins p ∧ E z p ∧ E p z

private theorem chain {S T U : Bi} (a : E S T) (b : E T U) : E S U := by
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  exact ⟨g.comp f⟩

theorem colour {xs : List Bi} (ok : TreeLegal 2 xs) (allowed : ∀ x∈xs, hit x)
    (opt : 2 + xs.length = W 0) : Starts xs := by
  obtain ⟨x,y,zs,rfl,hx,hy⟩ := DUnique.prefix ok allowed opt
  cases zs with
  | nil =>
    have a := MultiOrder.large 0
    have b := DecimalReduction.magnitude
    simp only [List.length_cons,List.length_nil] at opt
    omega
  | cons z tail =>
    have gate : ∀ T∈z::tail, after hit D T := by
      intro T m
      have k := List.mem_cons_of_mem y m
      exact ⟨allowed T (List.mem_cons_of_mem x k),
        fun e => ok.2.1 T k (chain hx.1 e),fun e => ok.2.2.2.1 T m (chain hy.1 e)⟩
    have legal : TreeLegal 4 (z::tail) := ok.2.2.2.2
    have adm := gate z (.head _)
    have full : z.n ≤ 4 := legal.1
    have cap (p : Bi) (e : E z p) : tail.length ≤ DFour.residual p :=
      (peakSpec 5 (fun T => after hit D T ∧ ¬ E p T)).2 tail legal.2.2
        (fun T m => ⟨gate T (.tail _ m),fun k => legal.2.1 T m (chain e k)⟩)
    simp only [List.length_cons] at opt
    have d := OpeningOne.colour
    have useAll : z.n = 4 := by
      by_contra ne
      have bad := DFour.short (by omega : z.n < 4) adm
      have lo := cap z ⟨⟨id,fun e => e,fun _ => rfl,fun _ _ => rfl⟩⟩
      omega
    obtain ⟨p,m,e⟩ := DFour.cover full adm
    have win : DFour.Wins p := by
      have hi := (DFour.split _).mp (Nat.le_refl _) p m
      have lo := cap p e
      unfold DFour.Wins
      omega
    exact ⟨x,y,z,tail,p,rfl,hx,hy,DTwo.winner m win,win,e,
      DUnique.reverse e (useAll.trans (DFour.valid m).1.symm)⟩

theorem two {xs : List Bi} (legal : TreeLegal 2 xs) (opt : 1 + xs.length = TREE 3) :
    ∃ a, Starts (xs.map (paint a 1)) := by
  rw [FriedmanOrderBridge.TREE_eq_native] at opt
  obtain ⟨a,pre,u,tail,eq,ok,allowed,len,_⟩ := Blocks.all (r:=0) legal opt
  obtain ⟨x,y,z,zs,p,rfl,h⟩ := colour ok allowed len
  exact ⟨a,x,y,z,zs++u::tail,p,eq,h⟩

/-- Removing the actual opening singleton and renaming the two colours
recovers the same edge and fork in all longest histories. -/
theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (c : Fin 3) (ys : List Bi) (a : Fin 2), xs = first :: ys.map (OpeningEquivalence.includeTree c) ∧
      first.n = 1 ∧ MultiOrder.Only c first ∧ Starts (ys.map (paint a 1)) := by
  cases xs with
  | nil =>
    rw [FriedmanOrderBridge.TREE_eq_native,OpeningEquivalence.exactOpening 2] at opt
    simp at opt
    omega
  | cons first xs =>
    have size : first.n = 1 := by have := legal.1; have := first.nonempty; omega
    let c := first.colour ⟨0,first.nonempty⟩
    have pure : MultiOrder.Only c first := by
      intro i
      exact congrArg first.colour (show i = ⟨0,first.nonempty⟩ by apply Fin.ext; omega)
    have absent (T : Tree 3) (m : T∈xs) (v : Fin T.n) (e : T.colour v = c) : False := by
      apply legal.2.1 T m
      exact ⟨⟨fun _ => v,fun {i j} _ => by apply Fin.ext; omega,
        fun i => e.trans (pure i).symm,fun _ _ => (T.idem v).symm⟩⟩
    obtain ⟨ys,ok,rfl⟩ := (OpeningEquivalence.history (q:=2) c xs 2).mp ⟨legal.2.2,absent⟩
    simp only [List.length_cons,List.length_map] at opt
    obtain ⟨a,h⟩ := two ok (by omega)
    exact ⟨first,c,ys,a,rfl,size,pure,h⟩

#print axioms colour
#print axioms two
#print axioms three
end TreeThree.Forced
