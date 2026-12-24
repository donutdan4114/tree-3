import TreeThree.MarkedNextWide

/-! Remove the marker and its parent from every wide frame. The
remaining forest game only uses green trees and injective matching.
Its first allowance at the tenth turn is five vertices in total. -/
namespace TreeThree.GreenForests
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (peak peakSpec)
open MarkedNext (Wide SameTree wideCases wideValid)
open MixedOrder (Fits frameEnter frameMatch)
open Small (E)

structure Forest where
  n : Nat
  arms : Fin n → Bi
  green : ∀ i, ¬ Has (arms i)
  width : 3 ≤ n

def cost (F : Forest) :=
  ((List.finRange F.n).map fun i => (F.arms i).nodes.length).sum

def embeds (F G : Forest) := Fits F.arms G.arms
def Play := Legal embeds cost

variable {p Y q Z : Small.Bi} {w v : Bi} {t : Nat}

noncomputable def code (w : Bi) (F : Forest) :=
  real (T5.frame (unary B w) F.arms)

theorem fee (r : Shift.Payload w) (F : Forest) :
    (code w F).n = 5 + cost F :=
  T5.frameSize r.size F.arms

theorem compare (r : Shift.Payload w) (F G : Forest) :
    E (code w F) (code w G) ↔ embeds F G := by
  constructor
  · intro e
    exact frameMatch r.size (EightGreen.noTag G.green) ((NativeBranches.exact ..).mpr e)
  exact fun h => (NativeBranches.exact ..).mp (frameEnter h _)

theorem pack (r : Shift.Order p Y w) {xs : List Forest} (ok : Play t xs) :
    TreeLegal (t+5) (xs.map (code w)) ∧ ∀ T ∈ xs.map (code w), Wide p Y w T := by
  refine ⟨?_,?_⟩
  · induction xs generalizing t with
    | nil => trivial
    | cons F xs ih =>
      rw [List.map_cons]
      refine ⟨?_,?_,ih ok.2.2⟩
      · rw [fee r.payload]
        have := ok.1
        omega
      intro U m e
      obtain ⟨G,k,rfl⟩ := List.mem_map.mp m
      exact ok.2.1 _ k ((compare r.payload _ _).mp e)
  intro U m
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp m
  exact wideValid r F.green F.width

theorem unpack (r : Shift.Order p Y w) {xs : List Small.Bi} (ok : TreeLegal (t+5) xs)
    (all : ∀ T ∈ xs, Wide p Y w T) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧
      ∀ F ∈ ys, ∃ T ∈ xs, SameTree (T5.frame (unary B w) F.arms) T := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨n,a,g,b,s⟩ := wideCases r (all T (.head _))
    let F : Forest := ⟨n,a,g,b⟩
    obtain ⟨ys,ok',len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨F::ys,⟨?_,?_,ok'⟩,by simp only [List.length_cons,len],?_⟩
    · have size : (code w F).n = T.n := s.size
      rw [fee r.payload] at size
      have := ok.1
      omega
    · intro G m h
      obtain ⟨U,k,u⟩ := each G m
      have e := (compare r.payload F G).mpr h
      exact ok.2.1 U k (ProfileTrees.law.trans s.2 (ProfileTrees.law.trans e u.1))
    intro G m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,s⟩
    obtain ⟨U,k,u⟩ := each G m
    exact ⟨U,.tail _ k,u⟩

def Maximum (t k : Nat) :=
  (∃ xs, Play t xs ∧ xs.length = k) ∧ ∀ xs, Play t xs → xs.length ≤ k

theorem wideMaximum (r : Shift.Order p Y w) (t : Nat) :
    Maximum t (peak (t+5) (Wide p Y w)) := by
  constructor
  · obtain ⟨xs,ok,all,len⟩ := (peakSpec (t+5) (Wide p Y w)).1
    obtain ⟨ys,leg,h,_⟩ := unpack r ok all
    exact ⟨ys,leg,h.trans len⟩
  intro xs ok
  obtain ⟨leg,all⟩ := pack r ok
  have := (peakSpec (t+5) (Wide p Y w)).2 _ leg all
  rwa [List.length_map] at this

theorem attained (t : Nat) : ∃ k, Maximum t k :=
  ⟨_,wideMaximum (p:=DGoal.F) (Y:=Fifth.chain5) (w:=DPrelude.green 2)
    (.inl ⟨rfl,rfl,rfl⟩) t⟩

noncomputable def value (t : Nat) := (attained t).choose

theorem spec (t : Nat) : Maximum t (value t) := (attained t).choose_spec

theorem wide (r : Shift.Order p Y w) (t : Nat) :
    peak (t+5) (Wide p Y w) = value t := by
  have m := wideMaximum r t
  obtain ⟨xs,ok,h⟩ := m.1
  obtain ⟨ys,leg,k⟩ := (spec t).1
  exact Nat.le_antisymm (h ▸ (spec t).2 xs ok) (k ▸ m.2 ys leg)

theorem tenth (r : Shift.Order p Y w) : peak 10 (Wide p Y w) = value 5 :=
  wide r 5

theorem independent (r : Shift.Order p Y w) (s : Shift.Order q Z v) (t : Nat) :
    peak (t+5) (Wide p Y w) = peak (t+5) (Wide q Z v) :=
  (wide r t).trans (wide s t).symm

def Optimal (t : Nat) (xs : List Forest) :=
  Play t xs ∧ xs.length = value t

theorem project (r : Shift.Order p Y w) {xs : List Small.Bi}
    (best : Phase.Best (t+5) (Wide p Y w) xs) :
    ∃ ys, Optimal t ys ∧ ys.length = xs.length ∧
      ∀ F ∈ ys, ∃ T ∈ xs, SameTree (T5.frame (unary B w) F.arms) T := by
  obtain ⟨ys,ok,len,each⟩ := unpack r best.1 best.2.1
  exact ⟨ys,⟨ok,len.trans (best.2.2.trans (wide r t))⟩,len,each⟩

theorem replay (r : Shift.Order p Y w) {xs : List Forest} (opt : Optimal t xs) :
    Phase.Best (t+5) (Wide p Y w) (xs.map (code w)) := by
  obtain ⟨leg,all⟩ := pack r opt.1
  exact ⟨leg,all,by rw [List.length_map,opt.2,wide r t]⟩

#print axioms project
#print axioms replay
#print axioms spec
#print axioms tenth
#print axioms independent
end TreeThree.GreenForests
