import TreeThree.SectorTrim

/-! A supply inside the upper class forces the entire upper class to play first. -/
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
variable {R : Tree 1 → Prop}
open MiddleSingle (Large)

/-- Use the same exchange for a fixed class and for a class depending on
the component at the cut. Only the latter needs a size bound on the component. -/
theorem Sector.control (b : Sector n P S) (eq : n+1 = leaves-1)
    (down : DownGame n P) (o : Opt t P xs)
    (no : ¬ S A) (a : Big (n+1) A) (c : Big (n+1) C)
    (e : xs = pre ++ x::tail) (early : ∀ u ∈ pre, ¬ Reach n A u)
    (g : Both x (row (n+1) A C)) (stop : Freeze n A (Within n R) tail)
    (up : UpwardArm R) (cheap : CheapArm n R)
    (bound : ∀ V, R V → S V ∨ (E A V ∧ A.n < V.n))
    (supply : Supply t P (Within n R)) :
    reserve ≤ 2*pre.length+t+3 ∧ ∀ y ∈ x::tail, ¬ Within n R y := by
  subst xs
  have p := o.suffix.1.1
  rw [g.price,bSize] at p
  have pivot : Pivot n (t+pre.length) P S (Within n R) A C := by
    refine ⟨b,a,c,no,by omega,fun h i m => h.lift b.hn up i (b.base m),?_⟩
    intro y X V _ r f u v
    exact bound V (r.arms b.hn up f.1 u v).2
  exact pivot.cut eq o early g stop supply (b.shrink down up cheap)

/-- A single supply entirely inside the upper class cuts the whole
game, without any bound on the sizes of the omitted components. -/
theorem Sector.phase (b : Sector n P S) (eq : n+1 = leaves-1)
    (down : DownGame n P) (cheap : CheapArm n S)
    (supply : Supply t P (Within n S)) (o : Opt t P xs) :
    ∃ pre tail, xs=pre++tail ∧ Opt t (fun x => P x ∧ Within n S x) pre ∧
      Opt (t+pre.length) (fun x => P x ∧ ¬ Within n S x) tail := by
  apply b.split o
  intro A no a
  refine sectorLimit b (K:=fun _ => True) (H:=fun _ => Within n S)
    (fun _ _ _ => trivial) (fun _ _ _ h => h) ?_ trivial no a
  intro D C pre x tail _ outside d c e early g stop
  exact b.control eq down o outside d c e early g stop b.grow cheap (fun _ h => .inl h) supply

def Extra (S : Tree 1 → Prop) (A V : Tree 1) :=
  S V ∨ (E A V ∧ A.n < V.n)

theorem Extra.up (h : UpwardArm S) : UpwardArm (Extra S A) := by
  intro T V r e
  rcases r with a|⟨a,l⟩
  · exact .inl (h a e)
  exact .inr ⟨ProfileTrees.law.trans a e,l.trans_le (ProfileTrees.mono e)⟩

theorem Extra.down (e : E D A) (r : Extra S A V) : Extra S D V :=
  r.elim Or.inl (fun a => .inr ⟨ProfileTrees.law.trans e a.1,(ProfileTrees.mono e).trans_lt a.2⟩)

theorem Extra.cheap (h : CheapArm n S) (a : Big (n+1) A) (l : A.n ≤ n+9) :
    CheapArm n (Extra S A) := by
  rintro T t (v|⟨⟨e⟩,large⟩)
  · obtain ⟨U,u,r,p,f⟩ := h t v
    exact ⟨U,u,.inl r,p,f⟩
  obtain ⟨U,sz,f,g,_⟩ := MarkedPruning.interpolate e (Nat.le_succ A.n) large
  have low := a.2
  exact ⟨U,⟨⟨ProfileTrees.law.trans a.1.1 ⟨f⟩,
    fun h => t.1.2 (ProfileTrees.law.trans h ⟨g⟩)⟩,by omega⟩,
    .inr ⟨⟨f⟩,by omega⟩,by omega,⟨g⟩⟩

theorem Sector.delay (b : Sector n P S) (eq : n+1 = leaves-1)
    (down : DownGame n P) (cheap : CheapArm n S)
    (supply : ∀ A, Big (n+1) A → ¬ S A → A.n ≤ n+9 → Supply t P (Within n (Extra S A)))
    (o : Opt t P xs) (a : Big (n+1) A) (no : ¬ S A) (l : A.n ≤ n+9) :
    Limit n t A (Within n (Extra S A)) xs := by
  refine sectorLimit b (K:=fun T => T.n ≤ n+9) (H:=fun T => Within n (Extra S T))
    (fun k _ e => (ProfileTrees.mono e).trans k) ?_ ?_ l no a
  · rintro A D y _ _ e ⟨_,_,g,u,v,h,k⟩
    exact ⟨_,_,g,u,v,Extra.down e h,Extra.down e k⟩
  intro D C pre x tail sm outside d c e early g stop
  exact b.control eq down o outside d c e early g stop (Extra.up b.grow)
    (Extra.cheap cheap d sm) (fun _ h => h) (supply D d outside sm)

#print axioms Sector.control
#print axioms Sector.phase
#print axioms Extra.up
#print axioms Extra.down
#print axioms Extra.cheap
#print axioms Sector.delay
end TreeThree.AfterSpike
end
