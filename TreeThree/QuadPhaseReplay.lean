import TreeThree.QuadPhaseCode
import TreeThree.ElevenSingle

/-! Mixed residual actions become triples, with no new forward
comparisons and a charge bounded by the size of the first triple
less two. -/
namespace TreeThree.QuadPhase
open TreeResearch NativeBranches FundingShapes EJ
open MarkedNext (SameTree)
open T5 (frame arms pair high)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Quad Triple Target)
open Shift (Payload)
open Small (E)

variable {w X Y Z A D : Bi} {T U V : Small.Bi} {a b c : Fin 3 → Bi}
  {t k n : Nat} {xs : List Small.Bi}

def rack (w X : Bi) := frame (unary B w) (arms X (Greens.gs 3))

theorem rackSize (s : Payload w) (X : Bi) : (rack w X).nodes.length = 8 + X.nodes.length := by
  rw [rack,T5.frameSize s.size]
  simp only [show List.finRange 4 = [0,1,2,3] by decide,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  change 5 + (X.nodes.length + (1 + (1 + (1 + 0)))) = _
  omega

theorem rackMono (w : Bi) (e : Enters X Y) : Enters (rack w X) (rack w Y) := by
  refine frameEnter ⟨id,Function.injective_id,?_⟩ _
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ j => exact EChain.self _

inductive Item (a : Fin 3 → Bi) where
  | three (b : Fin 3 → Bi) (p : Plain b) (miss : ¬ Fits a b)
  | four (X : Bi) (c : ¬ Has X)

def Item.old (w : Bi) : Item a → Bi
  | .three b _ _ => root w b
  | .four X _ => rack w X

def Item.out : Item a → Fin 3 → Bi
  | .three b _ _ => put a b
  | .four X _ => box a X

def Later (w : Bi) (U : Small.Bi) :=
  Triple w U ∨ (Quad w U ∧ ¬ E (real (Target w)) U)

theorem classify (s : Payload w) (h : Later w U) (no : ¬ E (real (root w a)) U) :
    ∃ x : Item a, SameTree (x.old w) U := by
  rcases h with ⟨b,p,eq⟩|⟨q,free⟩
  · exact ⟨.three b p (fun fit => no (ProfileTrees.law.trans
      ((NativeBranches.exact ..).mp (frameEnter fit _)) eq.1)),eq⟩
  obtain ⟨X,c,eq⟩ := Eleven.singleQuad s q free
  exact ⟨.four X c,eq⟩

theorem clear (p : Plain a) (x : Item a) : Plain x.out := by
  cases x with
  | three _ q _ => exact putPlain p q
  | four _ c => exact boxPlain p c

theorem triple (w : Bi) (p : Plain a) : Triple w (real (root w a)) :=
  ⟨a,p,(NativeBranches.exact ..).mp (EChain.self _),(NativeBranches.exact ..).mp (EChain.self _)⟩

theorem matchRoot (s : Payload w) (p : Plain b)
    (e : E (real (root w a)) (real (root w b))) : Fits a b :=
  frameMatch s.size (EightGreen.noTag p) ((NativeBranches.exact ..).mpr e)

theorem reflect (w : Bi) (f : First a) {x y : Item a} (e : Fits x.out y.out) :
    Enters (x.old w) (y.old w) := by
  cases x with
  | three _ _ _ =>
    cases y with
    | three _ _ _ => exact frameEnter (putPut e) _
    | four _ _ => exact (putBox e).elim
  | four X _ =>
    cases y with
    | three _ _ miss => exact (miss (toPut f (boxHigh a X) e)).elim
    | four _ _ => exact rackMono _ (boxBox e)

theorem fee (s : Payload w) (f : First a) (x : Item a) :
    (root w x.out).nodes.length ≤ (x.old w).nodes.length + (total a+3) := by
  cases x with
  | three b _ _ =>
    simp only [Item.out,Item.old,rootSize s]
    have := putSize f b
    omega
  | four X _ =>
    simp only [Item.out,Item.old,rootSize s,rackSize s,boxSize]
    omega

theorem replay (s : Payload w) (p : Plain a) (f : First a)
    (ok : TreeLegal t xs) (all : ∀ U ∈ xs, Later w U ∧ ¬ E (real (root w a)) U) :
    ∃ ys, TreeLegal (t+(total a+3)) ys ∧ ys.length = xs.length ∧
      ∀ V ∈ ys, ∃ (x : Item a) (U : Small.Bi), V = real (root w x.out) ∧
        U ∈ xs ∧ SameTree (x.old w) U := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨x,e⟩ := classify s (all T (.head _)).1 (all T (.head _)).2
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real (root w x.out)::ys,⟨?_,?_,?_⟩,by simp only [List.length_cons,len],?_⟩
    · exact (fee s f x).trans (Nat.add_le_add_right (e.size.le.trans ok.1) _)
    · intro V m cmp
      obtain ⟨y,U,rfl,k,d⟩ := each V m
      have fit := matchRoot s (clear p y) cmp
      have orig := (NativeBranches.exact ..).mp (reflect w f (x:=x) (y:=y) fit)
      exact ok.2.1 U k (ProfileTrees.law.trans e.2 (ProfileTrees.law.trans orig d.1))
    · rw [Nat.add_right_comm] at leg
      exact leg
    intro V m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨x,T,rfl,.head _,e⟩
    obtain ⟨y,U,v,k,d⟩ := each V m
    exact ⟨y,U,v,.tail _ k,d⟩

#print axioms replay
end TreeThree.QuadPhase
