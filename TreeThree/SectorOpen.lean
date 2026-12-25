import TreeThree.SectorSupply

/-! The fifth and sixth strict pairs and the complete cut after them. -/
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

theorem banSuffix (o : Opt s P (x::xs)) (g : Both x (row (n+1) A T)) :
    Opt (s+1) (fun z => P z ∧ Ban n A T z) xs := by
  have r : TrioNext.Live P [x] = (fun z => P z ∧ Ban n A T z) := by
    funext y
    apply propext
    simp only [TrioNext.Live,Ban,List.forall_mem_singleton]
    exact and_congr_right (fun _ => ⟨fun a e => a (TrioNext.law.trans g.1 e),
      fun a e => a (TrioNext.law.trans g.2 e)⟩)
  rw [←r]
  exact TrioNext.Opt.suffix (pre:=[x]) o

theorem fifthAndSixth (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (o : Opt (3*(n+4)+6) (Four n A) xs) :
    ∃ v w tail T, xs=v::w::tail ∧ Both v (row (n+1) (m0 n) A) ∧
      Both w (row (n+1) (spike n) T) ∧ Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧
      T.n=n+10 ∧ Opt (3*(n+4)+8) (Six n A T) tail := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have := reserveSize eq
  obtain ⟨l,r⟩ := earlyChoice eq a an (by omega : 3*(n+4)+6 ≤ 3*(n+4)+7)
    (sectorFour hn) downFour (supplyAfterFour eq a af an) o
  cases xs with
  | nil => rw [List.length_nil] at l; omega
  | cons v vs =>
    have h := chooseFifth hn a af an (o.2.1 _ (.head _)) o.1.1 (r _ _ rfl)
    have p : Opt (3*(n+4)+7) (Five n A) vs := banSuffix o h
    obtain ⟨j,k⟩ := earlyChoice eq a an le_rfl (sectorFive hn) downFive
      (supplyAfterFive eq a af an) p
    cases vs with
    | nil => rw [List.length_nil] at j; omega
    | cons w ws =>
      obtain ⟨T,g,t,f,e,z⟩ := chooseSixth hn a af an (p.2.1 _ (.head _)) p.1.1 (k _ _ rfl)
      exact ⟨v,w,ws,T,rfl,h,g,t,f,e,z,banSuffix p g⟩

def Outside (n : Nat) (A T : Tree 1) (x : Trio) :=
  Six n A T x ∧ ¬ Within n (Larger n A T) x

theorem whole (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (o : Opt (3*(n+4)+8) (Six n A T) xs) :
    ∃ pre tail, xs=pre++tail ∧ Opt (3*(n+4)+8) (Upper n A T) pre ∧
      Opt (3*(n+4)+8+pre.length) (Outside n A T) tail := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  exact (sectorSix hn).phase eq downSix (largerCheap hn a an t tn)
    (sevenSupply eq a af an t tf miss tn.le) o

#print axioms banSuffix
#print axioms fifthAndSixth
#print axioms whole
end TreeThree.AfterSpike
end
