import TreeThree.HighInsertPatch

/-! A third extension for a root with only leaves. Take an existing
two-vertex extension at fixed arity. It still has a singleton child.
Extend just that child. No child reaches size four, so the extension
avoids the earlier tree whose distinguished child is a ternary star. -/
namespace TreeThree.HighInsert
open NativeComb (Mono compose ident)
open NativeBranches (Enters real graft constructorLaw)
open CompilerMarkers (embSize enterChild)
open BinaryFunding (binary)
open BinarySplit (high)
open MarkerRank (unary intoStem sizeGraft)

variable {n : Nat} {a c : Fin n → Mono}

private theorem spare (fit : 12 ≤ n)
    (len : (graft 0 c).nodes.length = 1+n+2) :
    (∀ i, (c i).nodes.length ≤ 3) ∧ ∃ i, (c i).nodes.length = 1 := by
  have total : ((List.finRange n).map (fun j => (c j).nodes.length-1)).sum = 2 := by
    have eq (L : List (Fin n)) :
        (L.map (fun j => (c j).nodes.length-1)).sum + L.length =
          (L.map (fun j => (c j).nodes.length)).sum := by
      induction L with
      | nil => rfl
      | cons i L ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        have := MarkerRank.positive (c i)
        omega
    have h := eq (List.finRange n)
    rw [List.length_finRange] at h
    rw [sizeGraft] at len
    omega
  constructor
  · intro i
    have le : (c i).nodes.length - 1 ≤
        ((List.finRange n).map (fun j => (c j).nodes.length-1)).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    omega
  by_contra no
  have le (L : List (Fin n)) :
      L.length ≤ (L.map (fun j => (c j).nodes.length-1)).sum := by
    induction L with
    | nil => exact le_rfl
    | cons i L ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have := MarkerRank.positive (c i)
      have diff : (c i).nodes.length ≠ 1 := fun e => no ⟨i,e⟩
      omega
  have h := le (List.finRange n)
  rw [List.length_finRange] at h
  omega

theorem tripleLeaf (big : high (real (graft 0 a))) (fit : 13 ≤ (graft 0 a).nodes.length)
    (tiny : ∀ j, (a j).nodes.length = 1) :
    ∃ b d c, Patch a b 3 ∧ Patch a d 3 ∧ Patch a c 2 ∧
      ¬ Enters (graft 0 b) (graft 0 d) := by
  have count : (graft 0 a).nodes.length = 1+n := by
    rw [sizeGraft]
    simp only [tiny,List.map_const']
    simp
  obtain ⟨_,c,_,last⟩ := leavesCase big (by omega) tiny
  obtain ⟨small,i,one⟩ := spare (c:=c) (by omega) (last.size.trans (by rw [count]))
  let d := plug c i (unary (c i))
  have us : (unary (c i)).nodes.length = 2 := (MarkerRank.stemSize 1 _).trans (by rw [one])
  have short (j) : (d j).nodes.length ≤ 3 := by
    unfold d plug
    split
    · omega
    exact small j
  have sub : Enters (graft 0 c) (graft 0 d) := keepsPlug (intoStem 1 _)
  have mid : Patch a d 3 := by
    refine ⟨?_,compose last.keep sub,fun j e => ?_,fun bin e => last.reject bin (compose sub e)⟩
    · have h := plugSize c i (unary (c i))
      change (graft 0 d).nodes.length + _ = _ at h
      rw [last.size] at h
      omega
    have := (embSize e).trans (short j)
    omega
  have t := Ternary.size (a i)
  have entry : Enters (a i) (Ternary.frame (a i)) :=
    enterChild _ (Ternary.arms (a i)) 2 (ident _)
  have first := onePatch big entry t (Ternary.nonbinary _)
    (fun e => by have := embSize e; have := tiny i; omega)
    (fun k => by rw [tiny,t,tiny]; decide)
  refine ⟨_,_,_,first,mid,last,?_⟩
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,dive⟩
  · have h := (embSize (sub i)).trans (short (f i))
    rw [plug,if_pos rfl,t,tiny] at h
    contradiction
  exact mid.avoid j (compose first.keep dive)

#print axioms tripleLeaf
end TreeThree.HighInsert
