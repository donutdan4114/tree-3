import TreeThree.TenthFour
import TreeThree.TenthEdges

/-! At the first turn of the wide game there are five vertices
available for green sides. Every optimal play uses five leaves. -/
namespace TreeThree.Tenth
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open T5 (arms frame)
open MixedOrder (Fits frameEnter frameMatch)
open MarkedNext (Wide SameTree)
open DPrelude (green)
open Greens (gs)
open Phase (Best)

variable {p Y T U : Small.Bi} {w z X A D V : Bi} {t k n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi} {rest : List Small.Bi}

theorem first (r : Shift.Order p Y w) (opt : Best 10 (Wide p Y w) (T::rest)) :
    SameTree (frame (unary B w) (gs 5)) T := by
  have size := Phase.full (MarkedNext.extendWide r) opt T rest rfl
  have h := opt.2.1 T (.head _)
  obtain ⟨i,eq⟩ := Four.classify r h (noFour r opt)
  cases i with
  | leaves n big =>
    have len : (frame (unary B w) (gs n)).nodes.length = T.n := eq.size
    rw [NineTriple.leafSize r.payload,size] at len
    have u : n = 5 := by omega
    subst n
    exact eq
  | three xs c =>
    have miss : ¬Fits NineTriple.doubles xs := by
      intro f
      have a : E (real (tree w NineTriple.doubles)) T :=
        ProfileTrees.law.trans ((NativeBranches.exact ..).mp (frameEnter f _)) eq.1
      apply noEdges r opt (DUnique.reverse a _)
      rw [size]
      change (tree w NineTriple.doubles).nodes.length = 10
      rw [tree,T5.frameSize r.payload.size]
      decide
    obtain ⟨⟨X,d,n⟩,a,b⟩ := Edge.classify c le_rfl miss w
    have clear := oneClear d n
    have left : n+1 ≤ 3 := (sideOrder r.payload c a).le
    have right : 3 ≤ n+1 := (sideOrder r.payload clear b).le
    have u : n = 2 := by omega
    subst n
    have sz : (tree w (one X 2)).nodes.length ≤ 10 :=
      (EChain.mono a).trans (eq.size.trans size).le
    rw [oneSize r.payload] at sz
    exact (noTall r opt d (by omega)
      (ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp b))).elim

theorem marked (r : Shift.Order p Y w) (opt : Best 10 (MarkedNext.Game p Y w) (T::rest)) :
    SameTree (frame (unary B w) (gs 5)) T := by
  obtain ⟨wide,pairs,tail,eq,⟨best,U,us,rfl,_⟩,_⟩ := MarkedNext.phases r le_rfl opt
  have same : T = U := (List.cons.inj eq).1
  subst U
  exact first r best

#print axioms first
#print axioms marked
end TreeThree.Tenth
