import TreeThree.TrioMoreTriple

/-! Removing the edge and restoring a singleton reduces one allowance.
In the final row an additional mandatory singleton must be subtracted. -/
namespace TreeThree.TrioMore
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)
open Trio

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

open StandardTree (Permit)
variable {H L : Small.Bi → Prop}

theorem liftGame {S : Type} (f g : S → Bi)
    (order : ∀ i j, E (real (g i)) (real (g j)) → E (real (f i)) (real (f j)))
    (cost : ∀ i, (g i).nodes.length + t = (f i).nodes.length + k)
    (source : ∀ T, H T → ∃ i, SameTree (f i) T)
    (dest : ∀ i, L (real (g i)))
    (ok : TreeLegal t xs) (allowed : Permit H xs) :
    ∃ ys, TreeLegal k ys ∧ Permit L ys ∧ ys.length = xs.length ∧
      ys.map (fun y => y.n + t) = xs.map (fun x => x.n + k) ∧
      ∀ V ∈ ys, ∃ i T, V = real (g i) ∧ T ∈ xs ∧ SameTree (f i) T := by
  induction xs generalizing t k with
  | nil => exact ⟨[],trivial,by simp [Permit]⟩
  | cons T xs ih =>
    obtain ⟨i,q⟩ := source T (allowed T (.head _))
    obtain ⟨ys,leg,a,len,ms,each⟩ := ih (k:=k+1) (fun j => by
      rw [←Nat.add_assoc,←Nat.add_assoc,cost]) ok.2.2 (fun U m => allowed _ (.tail _ m))
    refine ⟨real (g i)::ys,⟨?_,?_,leg⟩,List.forall_mem_cons.mpr ⟨dest i,a⟩,
      by simp only [List.length_cons,len],?_,?_⟩
    · have := cost i
      rw [q.size] at this
      change (g i).nodes.length ≤ _
      have := ok.1
      omega
    · intro V m e
      obtain ⟨j,U,rfl,b,r⟩ := each V m
      exact ok.2.1 U b (ProfileTrees.law.trans q.2 (ProfileTrees.law.trans (order i j e) r.1))
    · have head := cost i
      rw [q.size] at head
      have rest := congrArg (List.map (fun x : Nat => x-1)) ms
      simp only [List.map_map, Function.comp_def,←Nat.add_assoc,Nat.add_sub_cancel] at rest
      rw [List.map_cons,List.map_cons,rest]
      exact congrArg (· :: _) head
    intro V m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,q⟩
    obtain ⟨j,U,b,u,r⟩ := each V m
    exact ⟨j,U,b,.tail _ u,r⟩

theorem exchange {S : Type} (f g : S → Bi)
    (order : ∀ i j, E (real (g i)) (real (g j)) ↔ E (real (f i)) (real (f j)))
    (cost : ∀ i, (g i).nodes.length = (f i).nodes.length + 1)
    (src : ∀ T, H T → ∃ i, SameTree (f i) T)
    (rsc : ∀ T, L T → ∃ i, SameTree (g i) T)
    (fst : ∀ i, H (real (f i))) (snd : ∀ i, L (real (g i))) (t : Nat) :
    peak (t+1) L = peak t H := by
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,a,len⟩ := (peakSpec (t+1) L).1
    obtain ⟨ys,leg,b,l,_⟩ := liftGame (k:=t) g f (fun i j => (order i j).mpr)
      (fun i => by rw [cost]; omega) rsc fst ok a
    rw [←len,←l]
    exact (peakSpec ..).2 ys leg b
  obtain ⟨xs,ok,a,len⟩ := (peakSpec t H).1
  obtain ⟨ys,leg,b,l,_⟩ := liftGame (k:=t+1) f g (fun i j => (order i j).mp)
    (fun i => by rw [cost]; omega) src snd ok a
  rw [←len,←l]
  exact (peakSpec ..).2 ys leg b

structure Two where
  x : Bi
  y : Bi
  c : ¬ Has x
  d : ¬ Has y
  a : 2 ≤ x.nodes.length
  l : x.nodes.length ≤ y.nodes.length

def first (w : Bi) (u : Two) := root w (low u.x u.y)
def second (w : Bi) (u : Two) := root w (row u.x u.y)

theorem twoOrder (s : Payload w) (i j : Two) :
    E (real (second w i)) (real (second w j)) ↔ E (real (first w i)) (real (first w j)) :=
  ⟨fun e => cmp w (rowFits.mp (matchRoot s (risePlain (lowPlain j.c j.d)) e)),
   fun e => cmp w (rowFits.mpr (matchRoot s (lowPlain j.c j.d) e))⟩

theorem twoSize (s : Payload w) (i : Two) :
    (second w i).nodes.length = (first w i).nodes.length + 1 :=
  riseSize s (a:=low i.x i.y) rfl

theorem twoOne (s : Payload w) (i : Two) : Both w (real (first w i)) :=
  bothOf s i.c i.d i.a (i.a.trans i.l) (idTree _)

theorem twoTwo (w : Bi) (i : Two) : EdgePair w (real (second w i)) :=
  ⟨i.x,i.y,i.c,i.d,i.a,i.l,idTree _⟩

theorem pairImage (s : Payload w) (T : Small.Bi) (h : Both w T) :
    ∃ i, SameTree (first w i) T := by
  obtain ⟨A,D,c,d,a,l,e⟩ := pairForm s h
  exact ⟨⟨A,D,c,d,a,l⟩,e⟩

theorem edgeImage (w : Bi) (T : Small.Bi) (h : EdgePair w T) :
    ∃ i, SameTree (second w i) T := by
  obtain ⟨A,D,c,d,a,l,e⟩ := h
  exact ⟨⟨A,D,c,d,a,l⟩,e⟩

theorem price (s : Payload w) (t : Nat) :
    peak (t+1) (EdgePair w) = peak t (Both w) :=
  exchange _ _ (twoOrder s) (twoSize s) (pairImage s) (edgeImage w) (twoOne s) (twoTwo w) t

theorem shift (s : Payload w) (opt : Best (t+1) (EdgePair w) xs) :
    ∃ ys, Best t (Both w) ys ∧ ys.length = xs.length ∧
      xs.map Tree.n = ys.map (fun U => U.n + 1) := by
  obtain ⟨ys,ok,b,l,m,_⟩ := liftGame (k:=t) (second w) (first w) (fun i j => (twoOrder s i j).mpr)
    (fun i => by rw [twoSize s]; omega) (edgeImage w) (twoOne s) opt.1 opt.2.1
  refine ⟨ys,⟨ok,b,l.trans (opt.2.2.trans (price s _))⟩,l,?_⟩
  have q := congrArg (List.map (fun x : Nat => x-t)) m
  simp only [List.map_map,Function.comp_def,Nat.add_sub_cancel,
    show ∀ x : Nat, x+(t+1)-t = x+1 by intro x; omega] at q
  exact q.symm

def Tall (w : Bi) (T : Small.Bi) := Single w T ∧ 9 ≤ T.n

theorem dropOne (s : Payload w) (h : 8 ≤ t) :
    peak t (Tall w) + 1 = peak t (Single w) := by
  have small : (root w (last (leaf C))).nodes.length = 8 := lastSize s _
  let W := real (root w (last (leaf C)))
  have m : W.n = 8 := small
  have least (T) (q : Single w T) : E W T := by
    obtain ⟨X,c,p⟩ := q
    exact ProfileTrees.law.trans (singleLift w (DModel.green c)) p.1
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,a,len⟩ := (peakSpec t (Tall w)).1
    have one : TreeLegal (t+xs.length) [W] := ⟨by omega,by simp,trivial⟩
    have play := DecimalExchange.join ok one (by
      intro T b U q e
      obtain rfl := List.mem_singleton.mp q
      have := ProfileTrees.mono e
      have := (a T b).2
      omega)
    have cap := (peakSpec t (Single w)).2 _ play (by
      intro V b
      rcases List.mem_append.mp b with v|v
      · exact (a V v).1
      obtain rfl := List.mem_singleton.mp v
      exact singleReal w Eight.green)
    rwa [List.length_append,len] at cap
  obtain ⟨xs,ok,a,len⟩ := (peakSpec t (Single w)).1
  obtain ⟨pre,V,eq,b,v,_,e⟩ := LastStar.least (singleReal w Eight.green) least
    (xs:=xs) (s:=t) ⟨ok,a,len⟩ (by change W.n ≤ _; omega)
  subst xs
  have cap := (peakSpec t (Tall w)).2 _ (splitLegal ok).1 (by
    intro T y
    have p := a T (List.mem_append_left _ y)
    refine ⟨p,?_⟩
    by_contra! short
    obtain ⟨X,c,z⟩ := p
    have f := DModel.green c
    have u := z.size
    rw [lastSize s] at u
    have size : (leaf C).nodes.length = X.nodes.length := by
      have := NineCover.pos X
      change 1 = _
      omega
    exact (splitLegal ok).2.2 T y V (.head _) (ProfileTrees.law.trans z.2
      (ProfileTrees.law.trans (singleLift w (SevenArms.rev f size)) e)))
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  omega

theorem lastPrice (s : Payload w) (t : Nat) :
    peak (t+1) (LastEdge w) = peak t (Tall w) := by
  let S := { X : Bi // ¬Has X ∧ 2 ≤ X.nodes.length }
  let f (u : S) := root w (last u.val)
  let g (u : S) := root w (low edge u.val)
  refine exchange f g ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro i j
    exact ⟨fun e => singleLift w (strip (matchRoot s (lowPlain Eight.stem j.property.1) e)),
      fun e => cmp w (selfLow (EChain.self edge) ((singleOrder s j.property.1).mp e))⟩
  · intro i
    unfold f g
    rw [lastSize s,lowSize s,show edge.nodes.length = 2 by rfl]
    omega
  · rintro T ⟨⟨X,c,e⟩,h⟩
    have l := e.size
    rw [lastSize s] at l
    exact ⟨⟨X,c,by omega⟩,e⟩
  · rintro T ⟨X,c,h,e⟩
    exact ⟨⟨X,c,h⟩,e⟩
  · intro i
    refine ⟨singleReal w i.property.1,?_⟩
    change 9 ≤ (root w (last i.val)).nodes.length
    rw [lastSize s]
    have := i.property.2
    omega
  intro i
  exact lastOf i.property.1 i.property.2 w

theorem lastLength (s : Payload w) (h : 9 ≤ t) :
    peak t (LastEdge w) + 1 = GoucherRuns.weak (t-9) := by
  have eq : t = t-1+1 := by omega
  have f := lastPrice s (t-1)
  rw [←eq] at f
  rw [f,dropOne s (by omega),← singleLength s,show t-9+8=t-1 by omega]

#print axioms price
#print axioms shift
#print axioms lastLength

end TreeThree.TrioMore
