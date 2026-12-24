import TreeThree.SelfPaidClean

/-! In a double move the all-green side goes first and the free side
goes second. Three unary vertices prevent the first coordinate from
entering any of the flags for the final games. -/
namespace TreeThree.SelfPaid
open TreeResearch GlobalExchange Upper ExtraCap UpperShift
open NativeBranches (real Enters)
open FundingShapes (Bi leaf B C)
open EJ (Has into hasRoot)
open Small (E)
open UpperGhost (P Y order orderP RepOK)
open T5Wide (Open)
open FriedmanOrderBridge (TREE)

variable {a : Code} (p : Pool a 4) {t s n m : Nat} {x y : Raw}
  {X V : Bi} {T S : Small.Bi} {us vs : List Two}

open MarkedNext (Double SameTree duo duoSize duoCases duoEnter)
abbrev W := DPrelude.green 2
noncomputable def width := GreenForests.value 5
noncomputable def doubles := peak (10 + width) (Double P Y W)
noncomputable def input := 5 + (width + doubles)

theorem large : 8 ≤ input := by
  have h := SharedFinish.three order
  rw [MarkedNext.splitWide order (Nat.le_refl 10),GreenForests.tenth order] at h
  change 3 ≤ width + doubles at h
  unfold input
  omega

def Flag (u : Two) := ∃ n < 3, u.1 = flag n

def Duo (T : Small.Bi) (u : Two) := ∃ X V x, SameTree (duo W X V) T ∧
  Represents p (real X) u.2 ∧ Represents p (real V) x ∧ Valid U x ∧ u.1 = line x 3

theorem chooseDuo (h : Double P Y W T) :
    ∃ u, Duo p T u ∧ allowed a (p.tag 3) u ∧ fee u ≤ T.n := by
  obtain ⟨X,V,c,d,e⟩ := duoCases order h
  obtain ⟨x,v,ok⟩ := encodeGreen p (QuadPhase.plainOnly d)
  obtain ⟨y,r,g⟩ := encode p (SimplePhase.admit c)
  refine ⟨(line x 3,y),⟨X,V,x,e,r,v,ok,rfl⟩,greenFirst p (lineValid ok _) g,?_⟩
  have l : cost x ≤ V.nodes.length := smallCode p v
  have k : cost y ≤ X.nodes.length := smallCode p r
  change cost (line x 3) + cost y ≤ _
  rw [lineCost,←e.size,duoSize order.payload]
  omega

theorem duoReflect {u v : Two} (h : Duo p T u) (k : Duo p S v) (e : rel u v) : E T S := by
  obtain ⟨X,V,x,eq,r,q,ok,a⟩ := h
  obtain ⟨A,D,y,fg,s,b,_,d⟩ := k
  have le := e.1
  rw [a,d] at le
  have top := (NativeBranches.exact ..).mpr (keep p r s e.2)
  have bottom := (NativeBranches.exact ..).mpr (keep p q b (lineCancel ok le))
  have cmp := (NativeBranches.exact ..).mp (duoEnter W top bottom)
  exact ProfileTrees.law.trans eq.2 (ProfileTrees.law.trans cmp fg.1)

theorem duoPlay {xs : List Small.Bi} (h : TreeLegal t xs) (all : ∀ T ∈ xs, Double P Y W T) :
    ∃ us, Play p t us ∧ us.length = xs.length ∧ ∀ u ∈ us, ∃ T ∈ xs, Duo p T u := by
  induction xs generalizing t with
  | nil => exact ⟨[],⟨trivial,by simp⟩,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨u,g,yes,fit⟩ := chooseDuo p (all _ (.head _))
    obtain ⟨us,k,len,rep⟩ := ih h.2.2 (fun _ m => all _ (.tail _ m))
    refine ⟨u::us,⟨⟨fit.trans h.1,?_,k.1⟩,List.forall_mem_cons.mpr ⟨yes,k.2⟩⟩,
      by simp only [List.length_cons,len],?_⟩
    · intro v m e
      obtain ⟨S,l,d⟩ := rep v m
      exact h.2.1 S l (duoReflect p g d e)
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,g⟩
    obtain ⟨S,l,d⟩ := rep v m
    exact ⟨S,.tail _ l,d⟩

theorem front : ∃ us, Play p 7 us ∧ us.length = UpperShift.count + width + doubles ∧
    ∀ u ∈ us, ∀ v, Flag v → ¬rel u v := by
  obtain ⟨us,old,len,red⟩ := start p
  change us.length = UpperShift.count + width at len
  obtain ⟨xs,h,all,sz⟩ := (peakSpec (10+width) (Double P Y W)).1
  change xs.length = doubles at sz
  obtain ⟨vs,k,eq,rep⟩ := duoPlay p h all
  have tail : Play p (7+us.length) vs :=
    ⟨relax k.1 (by have := UpperShift.large; omega),k.2⟩
  refine ⟨us ++ vs,join p old tail ?_,by rw [List.length_append,len,eq,sz],?_⟩
  · intro u m v n e
    obtain ⟨T,_,X,V,x,_,_,_,ok,q⟩ := rep v n
    have d := e.1
    rw [q] at d
    exact separate (red u m) (lineValid ok _) d
  intro u m v flagV e
  obtain ⟨i,big,g⟩ := flagV
  have d := e.1
  rw [g] at d
  rcases List.mem_append.mp m with m|m
  · exact separate (red u m) (lineValid leafValid i) d
  obtain ⟨T,_,X,V,x,_,_,_,ok,q⟩ := rep u m
  rw [q] at d
  exact Nat.not_le_of_gt big (height ok d)

#print axioms front
end TreeThree.SelfPaid
