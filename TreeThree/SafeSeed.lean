import TreeThree.SafeLow
import TreeThree.HighFan

/-! The tail following the six fixed opening trees has only terminal
zeros and zeros with a single green leaf as payload. -/
namespace TreeThree.SafeSeed
open GlobalExchange
open Small (E)
open NativeBranches (real)
open Spine (firstSix)
open SafeGrowth (Low)

theorem low {T : Small.Bi} (has : FundingTail.hasB T)
    (no : ∀ P ∈ firstSix, ¬ E (real P) T) : Low T := by
  have pull {p : Small.Bi} {P : FundingShapes.Bi} (m : P ∈ firstSix)
      (fit : E (real P) p) : ¬ E p T := by
    obtain ⟨f⟩ := fit
    rintro ⟨g⟩
    exact no P m ⟨g.comp f⟩
  obtain ⟨i,b⟩ := has
  have hit : Small.hit T := fun h => (by decide : FundingShapes.B ≠ 1) (b.symm.trans (h i))
  refine ⟨⟨⟨⟨hit,pull (P:=OpeningAD.first) (.head _) ?_,
    pull (P:=OpeningAD.second) (.tail _ (.head _)) ?_⟩,
    pull (P:=EJPrelude.blocker) (.tail _ (.tail _ (.head _))) ?_⟩,
    pull (P:=EChain.tag 3) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_⟩,
    no _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
  all_goals rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

theorem seed : HighFan.count - 7 ≤ peak 8 Low := by
  obtain ⟨xs,ok,len,all⟩ := HighFan.tail
  exact len.trans ((peakSpec 8 Low).2 xs ok (fun T m => low (all T m).1 (all T m).2))

theorem large : 20 ≤ HighFan.count - 7 := by
  have h := HighFan.sizes.1
  unfold HighFan.count
  omega

#print axioms seed
#print axioms large
end TreeThree.SafeSeed
