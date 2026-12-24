import TreeThree.MiddleSingleSplit

/-! The two fixed arms cost exactly 2*(k+3). Encoding and decoding
preserve the length of every play, also when the initial budget is small. -/
noncomputable section
namespace TreeThree.MiddleSingle
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (up upIn upSize)
open StarWarm (B J noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open MarkedCut (mid)
open MiddleCut (Pairs bTop)
open TrioNext (Opt Live)
open ArmReplay (stem stemSize stemIn)
open MixPair (pack packSize)

variable {k s r t i n : Nat} {C D T V W T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

variable {us : List (Tree 1)}

open Classical in
def arm (k : Nat) (x : Trio) : Tree 1 :=
  if h : Single k x then Classical.choose h.view else J k

theorem armSpec (h : Single k x) : Both x (line k (arm k x)) ∧ mid k (arm k x) := by
  rw [arm,dif_pos h]
  exact Classical.choose_spec h.view

theorem encode (hk : 6 ≤ k) (play : TreeLegal (s-2*(k+3)) us)
    (all : ∀ u ∈ us, mid k u) :
    Play s (us.map (line k)) ∧ ∀ x ∈ us.map (line k), Single k x := by
  induction us generalizing s with
  | nil => exact ⟨trivial,by simp⟩
  | cons T us ih =>
    have size := play.1
    have pos := T.nonempty
    have pay : s+1-2*(k+3) = s-2*(k+3)+1 := by omega
    have leg : TreeLegal (s+1-2*(k+3)) us := by rw [pay]; exact play.2.2
    obtain ⟨p,a⟩ := ih leg (fun u m => all u (.tail _ m))
    rw [List.map_cons]
    refine ⟨⟨by rw [lineCost]; omega,?_,p⟩,List.forall_mem_cons.mpr
      ⟨lineOK hk (all T (.head _)),a⟩⟩
    intro y m e
    obtain ⟨V,l,rfl⟩ := List.mem_map.mp m
    exact play.2.1 V l (lineBack hk (all V (.tail _ l)) e)

theorem decode (play : Play s xs) (all : ∀ x ∈ xs, Single k x) :
    TreeLegal (s-2*(k+3)) (xs.map (arm k)) ∧ ∀ u ∈ xs.map (arm k), mid k u := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,t⟩ := armSpec (all x (.head _))
    have cap := (TrioNext.mono g.2).trans play.1
    rw [lineCost] at cap
    obtain ⟨p,a⟩ := ih play.2.2 (fun y m => all y (.tail _ m))
    rw [show s+1-2*(k+3) = s-2*(k+3)+1 by omega] at p
    rw [List.map_cons]
    refine ⟨⟨by omega,?_,p⟩,List.forall_mem_cons.mpr ⟨t,a⟩⟩
    intro u m e
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact play.2.1 y l (TrioNext.law.trans g.1
      (TrioNext.law.trans (lineMap e) (armSpec (all y (.tail _ l))).1.2))

theorem maximum (hk : 6 ≤ k) (s : Nat) :
    Trio.Maximum (Single k) s (peak (s-2*(k+3)) (mid k)) := by
  obtain ⟨⟨us,p,a,l⟩,maximal⟩ := peakSpec (s-2*(k+3)) (mid k)
  obtain ⟨ok,all⟩ := encode (s:=s) hk p a
  refine ⟨⟨_,ok,all,by rw [List.length_map,l]⟩,?_⟩
  intro xs play h
  obtain ⟨leg,allow⟩ := decode play h
  have b := maximal _ leg allow
  rwa [List.length_map] at b

theorem length (hk : 6 ≤ k) (opt : Opt s (Single k) xs) :
    xs.length = peak (s-2*(k+3)) (mid k) :=
  Trio.Maximum.unique ⟨⟨_,opt.1,opt.2.1,rfl⟩,opt.2.2⟩ (maximum hk s)

theorem factor (hk : 6 ≤ k) (big : 5*(k+3)+5 ≤ s) (opt : Opt s (Pairs k) xs) :
    ∃ m, Trio.Maximum (Large k) s m ∧
      xs.length = m + peak (s+m-2*(k+3)) (mid k) := by
  obtain ⟨pre,tail,rfl,l,r⟩ := split hk big opt
  exact ⟨pre.length,⟨⟨_,l.1,l.2.1,rfl⟩,l.2.2⟩,by rw [List.length_append,length hk r]⟩

theorem factorMax (hk : 6 ≤ k) (big : 5*(k+3)+5 ≤ s) (h : Trio.Maximum (Pairs k) s n) :
    ∃ m, Trio.Maximum (Large k) s m ∧ n = m + peak (s+m-2*(k+3)) (mid k) := by
  obtain ⟨xs,p,a,rfl⟩ := h.1
  exact factor hk big (TrioNext.ofMaximum h p a rfl)


#print axioms armSpec
#print axioms encode
#print axioms decode
#print axioms maximum
#print axioms length
#print axioms factor
#print axioms factorMax
end TreeThree.MiddleSingle
end
