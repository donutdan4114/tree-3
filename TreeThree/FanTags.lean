import TreeThree.FanBase
import TreeThree.BinReplay

/-! Reuse the two noncomb replay terms with the low-degree test replaced
by the number of nonleaf children at a maximum-degree site. The comb
chart is needed only for input trees failing this new low test. -/
noncomputable section
namespace TreeThree.FanCut
open NativeComb (Mono compose leafAt)
open NativeBranches (real Enters graft forcedDive constructorLaw)
open CompilerMarkers (marker pair pairKids)
open MarkerRank (stem unary)
open BinCode (R H P)
open scoped Classical
variable {d j h b : Nat} {p X Y C : Mono}

def tag (d j : Nat) (p : Mono) (h : Nat) (X : Mono) : Mono :=
  if Low d j X then R p X else H p (BinReplay.payload h (real X))

def TagOK (d j : Nat) (p : Mono) (h : Nat) (X : Mono) : Prop :=
  ¬ Enters p X ∧ (¬ Low d j X → BinReplay.compact h (real X))

theorem tagHas (d j : Nat) (p : Mono) (h : Nat) (X : Mono) :
    Enters p (tag d j p h X) := by
  unfold tag
  split
  · exact BinCode.inR _ _
  exact BinCode.inH _ _

theorem tagFee (fit : p.nodes.length ≤ h) (vx : TagOK d j p h X) :
    (tag d j p h X).nodes.length ≤ X.nodes.length + BinReplay.cost h := by
  unfold tag BinReplay.cost
  split
  · rw [BinCode.sizeR]
    omega
  · rw [BinCode.sizeH]
    have bill := BinReplay.load (vx.2 (by assumption))
    change _ ≤ X.nodes.length + _ + _ + _ at bill
    omega

theorem tagPayload (hp : Enters (marker 3 1) p) (h : Nat) (X : Mono) :
    ¬ Enters p (BinReplay.payload h (real X)) := by
  intro e
  exact OuterReserveObstruction.avoidsStar _ (compose hp e)

theorem tagReflect (hp : Enters (marker 3 1) p) (vx : TagOK d j p h X)
    (vy : TagOK d j p h Y) (e : Enters (tag d j p h X) (tag d j p h Y)) : Enters X Y := by
  have exc := tagPayload hp h Y
  unfold tag at e
  split at e <;> split at e
  · exact BinCode.rr vy.1 e
  · exact (BinCode.notRH exc e).elim
  · exact (BinCode.notHR vy.1 e).elim
  exact (NativeBranches.exact ..).mpr
    (BinReplay.read (vx.2 (by assumption)) (vy.2 (by assumption)) (BinCode.hh exc e))

theorem tagAvoid (hp : Enters (marker 3 1) p) (vy : TagOK d j p h Y) (C : Mono) :
    ¬ Enters (P p C) (tag d j p h Y) := by
  unfold tag
  split
  · exact BinCode.notPR vy.1
  exact BinCode.notPH (tagPayload hp h Y)

theorem prepReflect (hp : Enters (marker 3 1) p) (hy : ¬ Enters (marker 3 1) Y)
    (e : Enters (P p X) (P p Y)) : Enters X Y :=
  BinCode.pp (fun u => hy (compose hp u)) e

theorem Low.join {f : Fin b → Mono} (lt : b < d) (all : ∀ i, Low d j (f i)) :
    Low d j (graft 0 f) := by
  constructor
  · intro e
    obtain ⟨i,u⟩ := (CompilerMarkers.smallConstructor f (by omega : b < d+1) 0).mp e
    exact (all i).1 u
  intro jl e
  obtain ⟨i,u⟩ := forcedDive _ _ _ _ lt e
  exact (all i).2 jl u

theorem Low.pair (hd : 5 ≤ d) (x : Low d j X) (y : Low d j Y) :
    Low d j (CompilerMarkers.pair X Y) := by
  apply Low.join (by omega : 2 < d) (f := pairKids X Y)
  intro i
  unfold pairKids
  split
  · exact x
  exact y

theorem Low.stem (hd : 5 ≤ d) (x : Low d j X) (n : Nat) :
    Low d j (MarkerRank.stem n X) := by
  induction n with
  | zero => exact x
  | succ n ih => exact Low.join (by omega : 1 < d) (fun _ => ih)

private theorem threeInNode {f : Fin b → Mono} (hb : 3 ≤ b) :
    Enters (marker 3 1) (graft 0 f) :=
  (constructorLaw ..).mpr (.inl ⟨rfl, Fin.castLE hb,
    fun _ _ eq => Fin.castLE_injective hb eq, fun _ => leafAt _⟩)

theorem Low.small (hd : 5 ≤ d) (hx : ¬ Enters (marker 3 1) X) : Low d j X :=
  ⟨fun e => hx (compose (threeInNode (by omega : 3 ≤ d+1)) e),
    fun _ e => hx (compose (threeInNode (by omega : 3 ≤ d)) e)⟩

theorem tagLow (hd : 5 ≤ d) (hp : Low d j p) : Low d j (tag d j p h X) := by
  unfold tag
  split
  · exact Low.stem hd (Low.pair hd hp (by assumption)) 2
  exact Low.pair hd (Low.pair hd hp hp) (Low.small hd (OuterReserveObstruction.avoidsStar _))

theorem prepLow (hd : 5 ≤ d) (hp : Low d j p) (hc : ¬ Enters (marker 3 1) C) :
    Low d j (P p C) :=
  Low.pair hd (Low.stem hd hp 4) (Low.small hd hc)

#print axioms tagHas
#print axioms tagFee
#print axioms tagPayload
#print axioms tagReflect
#print axioms tagAvoid
#print axioms prepReflect
#print axioms Low.join
#print axioms Low.pair
#print axioms Low.stem
#print axioms Low.small
#print axioms tagLow
#print axioms prepLow
end TreeThree.FanCut
end
