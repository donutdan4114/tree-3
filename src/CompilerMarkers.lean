import NativeComb
import Higman
namespace CompilerMarkers
open NativeBranches NativeComb

def pairKids (a b : Mono) (i : Fin 2) := if i.val=0 then a else b
def pair (a b : Mono) := graft 0 (pairKids a b)
def marker (d : Nat) : Nat → Mono
  | 0 => leaf
  | h+1 => graft 0 (fun _ : Fin d => marker d h)

theorem enterChild (s : Mono) {c : Fin 1} (kids : Fin n → Mono) (i : Fin n)
    (e : Enters s (kids i)) : Enters s (graft c kids) := by
  apply (rootsOrDive (S:=s) (T:=graft c kids) (p:=[]) (r:=[]) s.root (graft c kids).root).mpr
  exact Or.inr ⟨branchOf c kids i,transport (identical _ _) (flip (armView c kids i)) e⟩

theorem smallConstructor (kids : Fin n → Mono) (hn : n<d) (h : Nat) :
    Enters (marker d (h+1)) (graft 0 kids) ↔ ∃ j, Enters (marker d (h+1)) (kids j) :=
  ⟨forcedDive _ _ _ _ hn,fun ⟨j,e⟩ => enterChild _ kids j e⟩

theorem embSize {s t : Mono} (e : Enters s t) : s.nodes.length≤t.nodes.length := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  apply Nat.le_of_not_gt
  intro less
  let v (i : Nat) := if h : i<s.nodes.length then (f.f ⟨i,h⟩).val else 0
  obtain ⟨i,j,ij,lim,eq⟩ := MinimalBad.pigeon t.nodes.length v (fun i hi => by
    have h : i<s.nodes.length := by omega
    simp [v,h]; exact (f.f ⟨i,h⟩).isLt)
  have ib : i<s.nodes.length := by omega
  have jb : j<s.nodes.length := by omega
  simp only [v,dif_pos ib,dif_pos jb] at eq
  have neq := congrArg Fin.val (f.inj (Fin.ext eq))
  exact (Nat.ne_of_lt ij) neq

theorem sizePair (s t : Mono) : (pair s t).nodes.length=1+s.nodes.length+t.nodes.length := by
  simp [pair,graft,childAddresses,pairKids,List.finRange,List.ofFn_succ]; omega

theorem pairLaw (a b c d : Mono) : Enters (pair a b) (pair c d) ↔
    (Enters a c ∧ Enters b d) ∨ (Enters a d ∧ Enters b c) ∨
    Enters (pair a b) c ∨ Enters (pair a b) d := by
  rw [pair,pair,constructorLaw]
  have cases2 (i : Fin 2) : i=0 ∨ i=1 := by
    have bound := i.isLt
    by_cases e : i.val=0
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext (by change i.val=1; omega))
  constructor
  · rintro (⟨_,f,inj,ok⟩|⟨j,sub⟩)
    · have ne : f 0≠f 1 := fun h => (by decide : (0 : Fin 2)≠1) (inj 0 1 h)
      have a0 := ok 0; have a1 := ok 1
      rcases cases2 (f 0) with e|e <;> rcases cases2 (f 1) with h|h <;>
        simp_all [pairKids]
    · rcases cases2 j with rfl|rfl
      · exact Or.inr (Or.inr (Or.inl sub))
      · exact Or.inr (Or.inr (Or.inr sub))
  · rintro (⟨ac,bd⟩|⟨ad,bc⟩|cok|dok)
    · exact Or.inl ⟨rfl,id,fun _ _ e => e,fun i => (cases2 i).elim
        (fun h => h ▸ ac) (fun h => h ▸ bd)⟩
    · let rev (i : Fin 2) : Fin 2 := if i=0 then 1 else 0
      have twice (i : Fin 2) : rev (rev i)=i := by rcases cases2 i with rfl|rfl <;> decide
      refine Or.inl ⟨rfl,rev,fun i j e => (twice i).symm.trans ((congrArg rev e).trans (twice j)),?_⟩
      intro i; rcases cases2 i with rfl|rfl
      · exact ad
      · exact bc
    · exact Or.inr ⟨0,cok⟩
    · exact Or.inr ⟨1,dok⟩

def listCode (bar : Mono) : List Mono → Mono
  | [] => bar
  | x::xs => pair x (listCode bar xs)

theorem containsBar (bar : Mono) (xs : List Mono) : Enters bar (listCode bar xs) := by
  induction xs with
  | nil => exact ident _
  | cons x xs ih => exact enterChild bar (pairKids x (listCode bar xs)) 1 ih

/-- A binary list ending in its marker reflects subsequence matching. This is
used twice, at different heights, in the binary compiler. -/
theorem listReflect (bar : Mono) (xs ys : List Mono) (safe : ∀ y∈ys, ¬Enters bar y) :
    Enters (listCode bar xs) (listCode bar ys) → NativeWQO.Sub Enters xs ys := by
  induction ys generalizing xs with
  | nil =>
    intro e
    cases xs with
    | nil => exact .nil
    | cons x xs =>
      have bound := embSize e
      have sub := embSize (containsBar bar xs)
      change (pair x (listCode bar xs)).nodes.length≤bar.nodes.length at bound
      rw [sizePair] at bound
      omega
  | cons y ys ih =>
    intro e
    cases xs with
    | nil => exact NativeWQO.nilSub _
    | cons x xs =>
      have tailSafe := fun z (hz : z∈ys) => safe z (List.mem_cons_of_mem y hz)
      rcases (pairLaw ..).mp e with ⟨xy,tt⟩|⟨_,bad⟩|bad|skip
      · exact .take xy (ih xs tailSafe tt)
      · exact False.elim (safe y (by simp) (compose (containsBar bar xs) bad))
      · exact False.elim (safe y (by simp) (compose (containsBar bar (x::xs)) bad))
      · exact .skip (ih (x::xs) tailSafe skip)
#print axioms smallConstructor
#print axioms listReflect
end CompilerMarkers
