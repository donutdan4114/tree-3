import TreeThree.InsideImage

noncomputable section
namespace TreeThree.Inside
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open MixPair (pack packSize)
open StrictSeeds (pair)
variable {i j : Fin 4} {p q : Nat}
variable {c : Codes n} {b a : Box} {s t : Nat} {xs : List Trio}

theorem Mark.map (a : Mark n T) (e : E T V) : Mark n V :=
  a.imp (fun z => ProfileTrees.law.trans z e) (Or.imp
    (fun z => ProfileTrees.law.trans z e) (fun z => ProfileTrees.law.trans z e))

theorem Image.large (hn : 5 ≤ n) (h : Image c x b) (p) : Large (n+1) (out n b p) := by
  obtain ⟨l,r,_⟩ := h.valid hn
  exact PairStart.ok (by omega) (bigLabel hn l) r

theorem Image.exclude (hn : 5 ≤ n) (h : Image c x b) (u : Protected n y) :
    ¬ Match y (out n b p) := by
  obtain ⟨T,V,g,t,v⟩ := u
  obtain ⟨l,r,_⟩ := h.valid hn
  have clear := (safeLabel (i:=b.index) (p:=p) hn l).2
  intro e
  rcases PairStart.compare (by omega : 6 ≤ n+1) (bigLabel hn l) r
      (TrioNext.law.trans g.2 e) with ⟨m,_⟩|⟨_,m⟩
  · exact clear (t.map m)
  exact clear (v.map m)

theorem Image.reflect (l : Image c x a) (r : Image c y b) (same : a.index = b.index)
    (left : E a.left b.left) (right : E a.right b.right) : Match x y := by
  cases l with
  | @single i T V nz g t v m =>
    cases r with
    | @single j U W _ f u _ e =>
      change i=j at same
      subst j
      exact Both.wrap g f (ProfileTrees.law.refl _)
        (.inl ⟨c.back i nz T U t m u e left,GuardPair.cancel right⟩)
    | both => exact (nz same).elim
  | both g _ _ _ _ =>
    cases r with
    | single nz => exact (nz same.symm).elim
    | both f _ _ p q =>
      exact Both.wrap g f (ProfileTrees.law.refl _) (MixPair.reflect p q right)

theorem Image.back (hn : 5 ≤ n) (l : Image c x a) (r : Image c y b)
    (e : Match (out n a p) (out n b q)) : Match x y := by
  obtain ⟨z,u,_⟩ := r.valid hn
  rcases PairStart.compare (by omega : 6 ≤ n+1) (bigLabel hn z) u e with ⟨m,v⟩|⟨_,v⟩
  · obtain ⟨same,h⟩ := labelBack z m
    exact l.reflect r same h v
  exact ((safeLabel hn z).2 (.inl (ProfileTrees.law.trans (l.valid hn).2.2 v))).elim

#print axioms Mark.map
#print axioms Image.large
#print axioms Image.exclude
#print axioms Image.reflect
#print axioms Image.back
end TreeThree.Inside
end
