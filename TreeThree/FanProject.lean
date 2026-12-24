import TreeThree.FanOrder

/-! Replace the fixed component while keeping the position of every move. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

open QuadPhase (Trio Match Play cost)
open TrioNext (Opt)
open MiddleCut (Pairs)
open MiddleSingle (arm Single Large)
open StarWarm (B leaves)
open MarkedCut (mid top)
open LeastUpper (Fixed)
open MixOrder (Both)
open UnaryWarm (bSize cost3)
variable {W U : Tree 1} {r s t : Nat} {xs : List Trio}

def Replace (k : Nat) (W U : Tree 1) (x y : Trio) :=
  ∃ T V, Both x ![W,T,V] ∧ mid k T ∧ mid k V ∧ y = ![U,T,V]

theorem replaceRow (u : top k U) (play : Play s xs) (all : ∀ x ∈ xs, Fixed k W x)
    (fee : s+U.n ≤ t+W.n) :
    ∃ ys, Play t ys ∧ (∀ y ∈ ys, Fixed k U y) ∧ List.Forall₂ (Replace k W U) xs ys ∧
      ∀ y ∈ ys, ∃ x ∈ xs, Replace k W U x y := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨T,V,g,m,v⟩ := all x (.head _)
    obtain ⟨ys,p,h,l,a⟩ := ih (s:=s+1) (t:=t+1) play.2.2
      (fun z i => all z (.tail _ i)) (by omega)
    have link : Replace k W U x ![U,T,V] := ⟨T,V,g,m,v,rfl⟩
    refine ⟨![U,T,V]::ys,⟨?_,?_,p⟩,List.forall_mem_cons.mpr
      ⟨⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,m,v⟩,h⟩,.cons link l,?_⟩
    · have e := play.1
      rw [g.price] at e
      rw [cost3]
      omega
    · intro q i e
      obtain ⟨y,n,A,V',j,t',v',rfl⟩ := a q i
      exact play.2.1 y n (g.wrap j (ProfileTrees.law.refl _) ((MarkedCut.order u t' v').mp e).2)
    intro q i
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨_,.head _,link⟩
    obtain ⟨y,j,b⟩ := a _ i
    exact ⟨y,.tail _ j,b⟩

def Row (n r : Nat) (W : Tree 1) (xs : List Trio) :=
  ∃ pre tail, List.Forall₂ (Replace (n+1) W (B (n+1))) xs (pre++tail) ∧
    Opt (3*(n+4)+r) (Large (n+1)) pre ∧
    Opt (3*(n+4)+r+pre.length) (Single (n+1)) tail ∧
    1000*(n+2) ≤ n+4+r+pre.length ∧
    Ordered (n+2) (n+2) (n+4+r+pre.length) (tail.map (arm (n+1)))

theorem fixedRow (eq : n+1 = leaves-1) (w : top (n+1) W) (lo : 2 ≤ r)
    (fee : s+(n+4) = 3*(n+4)+r+W.n) (opt : Opt s (Fixed (n+1) W) xs) :
    Row n r W xs := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have hk : 6 ≤ n+1 := by omega
  have mx := SideSteps.pairRow hk w opt (r:=r) fee
  obtain ⟨ys,p,h,l,_⟩ := replaceRow (t:=3*(n+4)+r) (MiddleCut.bTop hk) opt.1 opt.2.1
    (by rw [bSize]; omega)
  rw [←LeastUpper.pairsEq hk] at h
  obtain ⟨pre,tail,rfl,u,v⟩ := PairStart.split eq (by omega)
    (TrioNext.ofMaximum mx p h l.length_eq.symm)
  have long := InsideDepth.enough hn lo (s:=pre.length) ⟨⟨pre,u.1,u.2.1,rfl⟩,u.2.2⟩
  have z : 1000*(n+2) ≤ 1000*Trio.initial := by unfold leaves at eq; unfold Trio.initial; omega
  have large : 1000*(n+2) ≤ n+4+r+pre.length := by
    have := z.trans Nat.lt_two_pow_self.le
    omega
  refine ⟨pre,tail,l,u,v,large,mandatory (by omega) large ?_⟩
  obtain ⟨play,allow⟩ := MiddleSingle.decode v.1 v.2.1
  have len := MiddleSingle.length hk v
  rw [show 3*(n+4)+r+pre.length-2*(n+1+3) = n+4+r+pre.length by omega] at play len
  exact ⟨play,allow,(List.length_map ..).trans len⟩

theorem pairRow (eq : n+1 = leaves-1) (lo : 2 ≤ r) (opt : Opt (3*(n+4)+r) (Pairs (n+1)) xs) :
    Row n r (B (n+1)) xs := by
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  rw [LeastUpper.pairsEq hk] at opt
  exact fixedRow eq (MiddleCut.bTop hk) lo (by rw [bSize]) opt

#print axioms replaceRow
#print axioms fixedRow
#print axioms pairRow
end TreeThree.FanCut
end
