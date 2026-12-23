import TreeThree.EKTwoRun
import TreeThree.ELOneSize

/-! A mixed spine adds the same number of vertices to every copy,
so the underlying 61-copy transfer still applies. -/
namespace TreeThree.EKTwo
open NativeBranches FundingShapes EJ ELOne
open EChain (Obj raw amt)
open EFunded (Eligible)
open Small (E hit)
open Opening (score)
open OpeningHC (D)
open OpeningFour (residual)

private theorem sumPlug {n : Nat} (xs : Fin n → Bi) (i : Fin n)
    (L : List (Fin n)) (nd : L.Nodup) (mem : i ∈ L) :
    ∃ k, ∀ b, (L.map (fun j => amt (plug xs i b j))).sum = amt b + k := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    obtain ⟨no,uniq⟩ := List.nodup_cons.mp nd
    by_cases hi : a=i
    · subst a
      refine ⟨(L.map (fun j => amt (xs j))).sum,?_⟩
      intro b
      have eq : L.map (fun j => amt (plug xs i b j)) = L.map (fun j => amt (xs j)) := by
        apply List.map_congr_left
        intro j m
        rw [plug,if_neg (show j ≠ i from fun e => no (e ▸ m))]
      rw [List.map_cons,List.sum_cons,eq,plug,if_pos rfl]
    obtain ⟨k,h⟩ := ih uniq ((List.mem_cons.mp mem).resolve_left (Ne.symm hi))
    refine ⟨amt (xs a)+k,?_⟩
    intro b
    rw [List.map_cons,List.sum_cons,h,plug,if_neg hi]
    omega

theorem plugSize {n : Nat} (xs : Fin n → Bi) (i : Fin n) :
    ∃ k, amt (graft C xs) = amt (xs i) + k ∧
      ∀ b, amt (graft C (plug xs i b)) = amt b + k := by
  obtain ⟨k,h⟩ := sumPlug xs i _ (List.nodup_finRange n) (List.mem_finRange i)
  have all (b) : amt (graft C (plug xs i b)) = amt b + (k+1) := by
    rw [amt,GoucherSize.sizeGraft]
    unfold amt at h
    rw [h]; unfold amt; omega
  refine ⟨_,?_,all⟩
  have eq : plug xs i (xs i) = xs := by
    funext j
    rw [plug]
    split
    · subst j; rfl
    rfl
  simpa only [eq] using all (xs i)

def Costs (x : Bi) (f : Nat → Bi) :=
  (∀ d, amt (f d) ≤ 61 * amt x + d) ∧ (∀ d e, d < e → amt (f d) < amt (f e))

theorem budget {x : Bi} {f : Nat → Bi} (a : Mode x f) : Costs x f := by
  rcases a with h|⟨k,rfl,rfl⟩
  · induction h with
    | bottom ts => exact ⟨planSize _,fun _ _ => planGrow _⟩
    | @step n xs f i _ _ ih =>
      obtain ⟨k,eq,sz⟩ := plugSize xs i
      constructor
      · intro d
        have := ih.1 d
        rw [eq,sz]
        omega
      · intro d e h
        have := ih.2 d e h
        rw [sz,sz]
        omega
  exact ⟨planSize _,fun _ _ => planGrow _⟩

noncomputable def choose (T : Small.Bi) : Nat → Bi := by
  classical
  exact if h : Eligible P T then (existsMode _ (clear h)).choose else fun _ => leaf C

theorem selected {T : Small.Bi} (h : Eligible P T) :
    Mode (raw (EChain.view (BinaryNative.top T))) (choose T) := by
  rw [choose,dif_pos h]
  exact (existsMode _ (clear h)).choose_spec

noncomputable def encode (d : Nat) (T : Small.Bi) := real (choose T d)

theorem reflected {S T : Small.Bi} (hs : Eligible P S) (ht : Eligible P T)
    {d e : Nat} (he : e < 61) (cmp : E (encode d S) (encode e T)) : E S T := by
  have a := reverse (selected hs) (selected ht) he
    ((NativeBranches.exact (choose S d) (choose T e)).mpr cmp)
  obtain ⟨u⟩ := (EChain.original hs.1).1
  obtain ⟨v⟩ := (EChain.original ht.1).2
  obtain ⟨w⟩ := (NativeBranches.exact ..).mp a
  exact ⟨v.comp (w.comp u)⟩

theorem bound : 361 + 61 * residual P ≤ score hit D := by
  apply EFunded.transfer (P:=P) (c:=61) (extra:=60) encode (by decide) (by decide)
  · intro T h d hd
    have a := (budget (selected h)).1 d
    unfold amt at a
    rw [EChain.rawSize h.1] at a
    change (choose T d).nodes.length ≤ _
    omega
  · exact fun _ h d e lt _ => (budget (selected h)).2 d e lt
  · exact fun _ a _ b _ _ _ he => reflected a b he
  exact fun _ h d _ => ready (selected h) d

theorem discard : 1 + residual P ≤ score hit D := by
  have := bound
  omega

#print axioms budget
#print axioms reflected
#print axioms bound
#print axioms discard
end TreeThree.EKTwo
