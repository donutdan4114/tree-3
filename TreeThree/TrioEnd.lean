import TreeThree.TrioCode
import TreeThree.LastStar

/-! The final triples have two singleton sides. Their variable arm has
one colour and its available budget is the current turn less seven. -/
namespace TreeThree.Trio
open TreeResearch NativeBranches FundingShapes EJ
open MarkedNext (SameTree)
open QuadPhase (root)
open Shift (Payload)
open Small (E)
open GlobalExchange (peak peakSpec Inside)
open MultiOrder (Only)
open NativeAddresses (present isomorphism)
open GoucherRuns (weak)

variable {w X Y : Bi} {T : Small.Bi} {t : Nat} {xs : List Small.Bi}

def Single (w : Bi) (T : Small.Bi) := ∃ X, ¬Has X ∧ SameTree (root w (last X)) T

theorem singleReal (w : Bi) (c : ¬Has X) : Single w (real (root w (last X))) := by
  have e := (NativeBranches.exact ..).mp (EChain.self (root w (last X)))
  exact ⟨X,c,e,e⟩

theorem singleLift (w : Bi) (e : Enters X Y) :
    E (real (root w (last X))) (real (root w (last Y))) :=
  (NativeBranches.exact ..).mp (MixedOrder.frameEnter (selfLow (EChain.self (leaf C)) e) _)

theorem singleOrder (s : Payload w) (c : ¬Has Y) :
    E (real (root w (last X))) (real (root w (last Y))) ↔ Enters X Y :=
  ⟨fun e => strip (QuadPhase.matchRoot s (lowPlain Eight.green c) e),singleLift w⟩

theorem singleExtend (s : Payload w) : Phase.Extends (Single w) := by
  rintro T ⟨X,c,e⟩
  refine ⟨_,singleReal w (QuadPhase.upGreen c),?_,ProfileTrees.law.trans e.2
    (singleLift w (SevenArms.up _))⟩
  change (root w (last (unary C X))).nodes.length = _
  rw [← e.size,lastSize s,lastSize s,T5.unarySize]
  omega

theorem singleLast (s : Payload w) (opt : Phase.Best (t+8) (Single w) xs) :
    ∃ pre T, xs = pre ++ [T] ∧ T.n = 8 ∧ SameTree (root w (last (leaf C))) T := by
  have size : (real (root w (last (leaf C)))).n = 8 := lastSize s _
  have least (U : Small.Bi) (h : Single w U) : E (real (root w (last (leaf C)))) U := by
    obtain ⟨X,c,e⟩ := h
    exact ProfileTrees.law.trans (singleLift w (DModel.green c)) e.1
  obtain ⟨pre,T,h,_,n,l,r⟩ := LastStar.least (singleReal w Eight.green) least opt (by omega)
  exact ⟨pre,T,h,n.trans size,r,l⟩

theorem unpackSingle (s : Payload w) (ok : TreeLegal (t+7) xs) (all : ∀ T ∈ xs, Single w T) :
    ∃ ys, TreeLegal t ys ∧ (∀ U ∈ ys, Only 1 U) ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ T ∈ xs, ∃ X, U = real X ∧ SameTree (root w (last X)) T := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons T xs ih =>
    obtain ⟨X,c,e⟩ := all T (.head _)
    obtain ⟨ys,leg,p,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real X::ys,⟨?_,?_,leg⟩,List.forall_mem_cons.mpr ⟨QuadPhase.plainOnly c,p⟩,
      by simp only [List.length_cons,len],?_⟩
    · have le : (root w (last X)).nodes.length ≤ t+7 := e.size.le.trans ok.1
      rw [lastSize s] at le
      change X.nodes.length ≤ t
      omega
    · intro U m cmp
      obtain ⟨V,k,Y,rfl,d⟩ := each U m
      have hit := singleLift w ((NativeBranches.exact ..).mpr cmp)
      exact ok.2.1 V k (ProfileTrees.law.trans e.2 (ProfileTrees.law.trans hit d.1))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,X,rfl,e⟩
    obtain ⟨V,k,Y,u,d⟩ := each U m
    exact ⟨V,.tail _ k,Y,u,d⟩

noncomputable def wrapSingle (w : Bi) (T : Small.Bi) := real (root w (last (present T)))

theorem packSingle (s : Payload w) (ok : TreeLegal t xs) (all : ∀ U ∈ xs, Only 1 U) :
    TreeLegal (t+7) (xs.map (wrapSingle w)) ∧ ∀ T ∈ xs.map (wrapSingle w), Single w T := by
  refine ⟨?_,?_⟩
  · induction xs generalizing t with
    | nil => trivial
    | cons T xs ih =>
      refine ⟨?_,?_,ih ok.2.2 (fun U m => all U (.tail _ m))⟩
      · change (root w (last (present T))).nodes.length ≤ _
        rw [lastSize s,NativeAddresses.size]
        have := ok.1
        omega
      intro V m e
      obtain ⟨U,k,rfl⟩ := List.mem_map.mp m
      have c := WidePure.only (all U (.tail _ k))
      have hit := (singleOrder (X:=present T) s c).mp e
      obtain ⟨f,_,_⟩ := isomorphism T
      obtain ⟨_,g,_⟩ := isomorphism U
      obtain ⟨u⟩ := (NativeBranches.exact ..).mp hit
      exact ok.2.1 _ k ⟨g.comp (u.comp f)⟩
  intro V m
  obtain ⟨U,k,rfl⟩ := List.mem_map.mp m
  exact singleReal w (WidePure.only (all U k))

theorem singleReduced (s : Payload w) (t : Nat) :
    peak (t+7) (Single w) = peak t (fun _ : TreeResearch.Tree 1 => True) := by
  rw [←MultiOrder.purePeak (1 : Fin 2)]
  let P := Inside (fun _ : TreeResearch.Tree 2 => True) (Only 1)
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,all,len⟩ := (peakSpec (t+7) (Single w)).1
    obtain ⟨ys,leg,p,k,_⟩ := unpackSingle s ok all
    rw [←len,←k]
    exact (peakSpec t P).2 ys leg (fun U m => ⟨trivial,p U m⟩)
  obtain ⟨ys,leg,p,len⟩ := (peakSpec t P).1
  obtain ⟨ok,all⟩ := packSingle s leg (fun U m => (p U m).2)
  have := (peakSpec (t+7) (Single w)).2 _ ok all
  rw [List.length_map,len] at this
  exact this

theorem singleLength (s : Payload w) (t : Nat) : peak (t+8) (Single w) = weak t :=
  singleReduced s (t+1)

#print axioms singleLength
#print axioms singleExtend
#print axioms singleLast
end TreeThree.Trio
