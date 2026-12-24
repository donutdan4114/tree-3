import TreeThree.WeakShortPath

/-! Avoiding a fork with arms of sizes one and three allows paths
and stems whose first branching vertex has two children of height ≤ 2.
Use total size as the decreasing rank within each family. -/
namespace TreeThree.WeakFork
open TreeResearch
open NativeBranches (Enters)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair sizePair embSize)
open MarkerRank (stem unary intoStem)
open BinaryBudget (BinaryCode)
open GreenStem (path branch Run pathSize)
open WeakTree
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

open WeakShortPath (Index position count)

theorem grouped (ok : Run t xs) (P : Nat → Mono → Prop)
    (all : ∀ X ∈ xs, ∃ i, P i X)
    (small : ∀ {i X}, P i X → i < k)
    (chain : ∀ {i X Y}, P i X → P i Y → Enters X Y ∨ Enters Y X) :
    t+xs.length+1 ≤ (t+1)*2^k := by
  classical
  have give (X : Mono) : ∃ i, X ∈ xs → P i X := by
    by_cases m : X ∈ xs
    · obtain ⟨i,h⟩ := all X m
      exact ⟨i,fun _ => h⟩
    exact ⟨0,fun g => (m g).elim⟩
  choose label h using give
  apply WeakCount.lines ok label (fun X => X.nodes.length)
  · exact fun X m => ⟨small (h X m),le_rfl⟩
  intro X m Y n eq le
  exact (chain (h X m) (eq.symm ▸ h Y n)).elim id (fun e => reverse e le)

theorem swapBelow (p : Same X A) (q : Same Y D)
    (h : Enters X Y ∨ Enters Y X) : Enters A D ∨ Enters D A :=
  h.imp (fun e => compose p.2 (compose e q.1)) (fun e => compose q.2 (compose e p.1))

def Foot (i : Nat) (X : Mono) : Prop :=
  (i = 0 ∧ X = leaf) ∨
  ∃ p q A D, Index 2 p A ∧ Index 2 q D ∧ i = p*5+q ∧ X = pair A D

theorem tiny {n} (x : Index 2 n X) : 0 < n ∧ n < 5 := ⟨x.pos,x.bound⟩

theorem footSame (x : Foot i X) (y : Foot i Y) : X = Y := by
  rcases x with ⟨e,rfl⟩|⟨p,q,A,D,f,g,e,rfl⟩ <;>
    rcases y with ⟨u,rfl⟩|⟨r,s,B,F,h,m,u,rfl⟩
  · rfl
  · have := m.pos
    omega
  · have := g.pos
    omega
  have := tiny g
  have := tiny m
  exact congrArg₂ pair (f.same h (by omega)) (g.same m (by omega))

def Strip (i : Nat) (X : Mono) := ∃ a A, Foot i A ∧ Same (stem a A) X

theorem strip (x : Normal X) (ban : ¬ Enters (branch 0 0 2) X) : ∃ i, Strip i X := by
  induction x with
  | tip => exact ⟨0,0,leaf,.inl ⟨rfl,rfl⟩,Same.refl _⟩
  | one x ih =>
    obtain ⟨i,a,A,h,e⟩ := ih (fun b => ban (up b))
    exact ⟨i,a+1,A,h,e.up⟩
  | @two X Y x y =>
    obtain ⟨i,h⟩ := position (k:=2) x (fun b => ban (compose
      (monoPair (leafAt Y) b) (swap Y X)))
    obtain ⟨j,g⟩ := position (k:=2) y (fun b => ban (monoPair (leafAt X) b))
    exact ⟨_,0,pair X Y,.inr ⟨i,j,X,Y,h,g,rfl,rfl⟩,Same.refl _⟩

theorem first (ok : Run 6 xs)
    (all : ∀ X ∈ xs, BinaryCode X ∧ ¬ Enters (branch 0 0 2) X) :
    6+xs.length < 844424930131964 := by
  have cap : 6+xs.length+1 ≤ (6+1)*2^25 := by
    apply grouped ok Strip
    · intro X m
      obtain ⟨Y,g,e⟩ := normalize X (all X m).1
      obtain ⟨j,a,A,h,v⟩ := strip g (fun b => (all X m).2 (compose b e.1))
      exact ⟨j,a,A,h,v.trans e⟩
    · rintro i X ⟨a,A,⟨e,_⟩|⟨p,q,B,D,x,y,e,_⟩,_⟩
      · omega
      have := tiny x
      have := tiny y
      omega
    rintro i X Y ⟨a,A,p,h⟩ ⟨b,D,q,g⟩
    obtain rfl := footSame p q
    apply swapBelow h g
    exact (Nat.le_total a b).imp (fun le => monoStem le (ident _))
      (fun le => monoStem le (ident _))
  omega

#print axioms first
end TreeThree.WeakFork
