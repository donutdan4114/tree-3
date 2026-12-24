import TreeThree.ElevenWarm
import TreeThree.ElevenReplay
import TreeThree.ElevenQuad

/-! A first triple cannot occur early. This gives a long consecutive
run of quadruples and fixes its first move up to mutual embedding. -/
namespace TreeThree.Eleven
open TreeResearch GlobalExchange
open NativeBranches FundingShapes EJ
open Small (E)
open MarkedNext (Wide SameTree)
open T5 (arms frame)
open Greens (gs)
open Phase (Best)

variable {p Y T U V : Small.Bi} {w : Bi} {xs ys : List Small.Bi} {t n : Nat}

open MixedOrder (frameEnter)

theorem wideLower (r : Shift.Order p Y w) : 844424930131962 ≤ peak 10 (Wide p Y w) := by
  obtain ⟨pre,ok,low,all⟩ := warm r
  exact (Nat.add_le_add_left GreenStem.giroux 2).trans
    (low.trans ((peakSpec ..).2 _ ok (fun _ m => (all _ m).1)))

theorem late (r : Shift.Order p Y w) {pre rest}
    (opt : Best 10 (Wide p Y w) (pre++T::rest)) (top : Triple w T) :
    211106232532995 ≤ 10+pre.length := by
  by_contra! small
  obtain ⟨us,play,lg,good⟩ := warm r
  have := GreenStem.giroux
  obtain ⟨_,ok,_⟩ := splitLegal opt.1
  obtain ⟨ys,legal,len,each⟩ := replaySmall r ok
    (fun U m => opt.2.1 U (List.mem_append_right _ (.tail _ m))) top
  have joined := DecimalExchange.join play
    (relax legal (by omega : 4*(10+pre.length)-6 ≤ 10+us.length)) (by
    intro U h V m e
    exact noSmall r.payload (each V m).2 (ProfileTrees.law.trans (good U h).2 e))
  have cap := (peakSpec 10 (Wide p Y w)).2 _ joined (by
    intro S k
    exact (List.mem_append.mp k).elim (fun h => (good S h).1) (fun h => (each S h).1))
  have size := opt.2.2
  simp only [List.length_append,List.length_cons] at size cap
  omega

theorem afterLeaves (r : Shift.Order p Y w) (g : Wide p Y w T)
    (miss : ¬ E (real (blades w 5)) T) : Triple w T ∨ Quad w T := by
  obtain ⟨n,us,c,le,eq⟩ := MarkedNext.wideCases r g
  have h : ¬5≤n := fun b => miss (ProfileTrees.law.trans
    ((NativeBranches.exact ..).mp (frameEnter (fitsLeaves c b) _)) eq.1)
  rcases show n=3 ∨ n=4 by omega with rfl|rfl
  · exact .inl ⟨us,c,eq⟩
  · exact .inr ⟨us,c,eq⟩

theorem stages (r : Shift.Order p Y w) {pre rest}
    (opt : Best 10 (Wide p Y w) (T::(pre++rest))) (quads : ∀ U ∈ pre, Quad w U)
    (long : 25 ≤ pre.length) : ∃ V vs, pre=V::vs ∧ SameTree (Target w) V := by
  cases pre with
  | nil => contradiction
  | cons y ys =>
    have full : TreeLegal 11 ((y::ys)++rest) := opt.1.2.2
    have ok := (splitLegal full).1
    refine ⟨y,ys,rfl,?_⟩
    by_contra bad
    have h := early r.payload ok (quads _ (.head _)) bad (fun U m => quads _ (.tail _ m))
    simp only [List.length_cons] at long
    omega

theorem next (r : Shift.Order p Y w) (opt : Best 10 (Wide p Y w) (T::xs)) :
    ∃ V rest, xs=V::rest ∧ SameTree (Target w) V := by
  obtain ⟨pre,tail,rfl,before,kind⟩ := GlobalExchange.splitAt (Triple w) xs
  have ten := Tenth.first r opt
  have many : 25 ≤ pre.length := by
    rcases kind with rfl|⟨V,rest,rfl,top⟩
    · have h := wideLower r
      have a := opt.2.2
      simp only [List.length_cons,List.length_append,List.length_nil] at a
      omega
    have e := late (pre:=T::pre) (rest:=rest) r opt top
    simp only [List.length_cons] at e
    omega
  have all : ∀ U ∈ pre, Quad w U := by
    intro U m
    have k := List.mem_append_left tail m
    exact (afterLeaves r (opt.2.1 U (.tail _ k)) (fun e =>
      opt.1.2.1 _ k (ProfileTrees.law.trans ten.2 e))).resolve_left (before U m)
  obtain ⟨V,us,rfl,h⟩ := stages r opt all many
  exact ⟨V,_,rfl,h⟩

theorem suffixRules (r : Shift.Order p Y w) {pre rest}
    (opt : Best 10 (Wide p Y w) (pre++T::rest)) (top : Triple w T) :
    ∀ U ∈ rest, Triple w U ∨ (Quad w U ∧ ¬ E (real (Target w)) U) := by
  have hi := late r opt top
  match pre with
  | [] | [_] => simp at hi
  | a::b::ps =>
    have ten := Tenth.first r opt
    obtain ⟨v,us,eq,h⟩ := next r opt
    have same : b = v := (List.cons.inj eq).1
    subst v
    intro U m
    have l := List.mem_append_right ps (List.mem_cons_of_mem T m)
    have k := List.mem_cons_of_mem b l
    refine (afterLeaves r (opt.2.1 U (.tail _ k)) (fun e =>
      opt.1.2.1 _ k (ProfileTrees.law.trans ten.2 e))).imp_right ?_
    exact fun q => ⟨q,fun e => opt.1.2.2.2.1 _ l (ProfileTrees.law.trans h.2 e)⟩

#print axioms late
#print axioms next
end TreeThree.Eleven
