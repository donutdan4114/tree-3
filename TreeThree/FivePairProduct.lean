import TreeThree.FivePairLength

/-! A longer initial portion strictly increases the total when
both remainders are optimal in the same class. -/
noncomputable section
namespace TreeThree.FivePair
open TreeResearch GlobalExchange
open QuadPhase (Trio Play)
open StarWarm (leaves)
open MiddleCut (Pairs)
open MarkedCut (Product Later)
variable {k r s n m : Nat}

theorem mono {P : Trio → Prop} (a : Trio.Maximum P r m) (b : Trio.Maximum P s n)
    (l : r ≤ s) : m ≤ n := by
  obtain ⟨xs,p,h,rfl⟩ := a.1
  exact b.2 _ (relax p l) h

theorem product (eq : k = leaves-1) :
    Trio.Maximum (Product k) (Trio.initial+2) (step^[5] 2 - 2) := by
  obtain ⟨m,n,p,q,_,t⟩ := MarkedCut.length eq
  obtain ⟨u,f,h,l⟩ := stages eq
  have z : 2+m = stop := by
    rcases le_total (2+m) stop with e|e
    · have := mono q f (by omega)
      omega
    have := mono f q (by omega)
    omega
  change Trio.Maximum (Product k) _ (stop-2)
  rw [←z,show 2+m-2=m by omega]
  exact p

theorem factor (eq : k = leaves-1) (lo : 2 ≤ r) :
    ∃ p, Trio.Maximum (MiddleSingle.Large k) (3*(k+3)+r) p ∧
      pairs r = p+peak (k+3+r+p) (MarkedCut.mid k) := by
  obtain ⟨xs,play,ok,len⟩ := (spec eq r).1
  obtain ⟨p,m,z⟩ := PairStart.factor eq (by omega : 3*(k+3)+2 ≤ 3*(k+3)+r)
    (TrioNext.ofMaximum (spec eq r) play ok len)
  rw [len,show 3*(k+3)+r+p-2*(k+3) = k+3+r+p by omega] at z
  exact ⟨p,m,z⟩

#print axioms mono
#print axioms product
#print axioms factor
end TreeThree.FivePair
end
