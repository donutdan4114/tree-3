import proofs.Basic
import MinimalBad
namespace StandardTree
open TreeResearch
abbrev V (t : Tree q) := Fin t.n
def Anc (t : Tree q) (a b : V t) := t.meet a b=a
variable {t : Tree q} {a b c d : V t}

theorem refl (a : V t) : Anc t a a := t.idem a
theorem anti (ab : Anc t a b) (ba : Anc t b a) : a=b := by
  exact ab.symm.trans ((t.comm _ _).trans ba)
theorem trans (ab : Anc t a b) (bc : Anc t b c) : Anc t a c := by
  unfold Anc at *
  calc t.meet a c = t.meet (t.meet a b) c := by rw [ab]
       _ = t.meet a (t.meet b c) := t.assoc _ _ _
       _ = a := by rw [bc,ab]
theorem left (a b : V t) : Anc t (t.meet a b) a := by
  unfold Anc
  rw [t.comm (t.meet _ _) a,←t.assoc,t.idem]
theorem right (a b : V t) : Anc t (t.meet a b) b := by
  unfold Anc
  rw [t.assoc,t.idem]
theorem glb (ab : Anc t a b) (ac : Anc t a c) : Anc t a (t.meet b c) := by
  unfold Anc at *; rw [←t.assoc,ab,ac]
theorem along (ac : Anc t a c) (bc : Anc t b c) : Anc t a b ∨ Anc t b a :=
  t.ancestorsLinear _ _ _ ac bc

theorem memAll (v : Fin n) : v ∈ List.finRange n := by
  rw [List.finRange,List.mem_ofFn]; exact ⟨v,rfl⟩

private theorem strictCount {α : Type} (P Q : α → Bool) (l : List α)
    (incl : ∀ x, P x=true → Q x=true) :
    (l.filter P).length ≤ (l.filter Q).length ∧
    ((∃ x ∈ l, P x=false ∧ Q x=true) → (l.filter P).length < (l.filter Q).length) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨weak,strong⟩ := ih
    have step (h : P x=true) := incl x h
    constructor
    · simp only [List.filter_cons]
      cases px : P x <;> cases qx : Q x <;> simp_all <;> omega
    · rintro ⟨z,hz,hp,hq⟩
      rcases List.mem_cons.mp hz with eq|mem
      · subst z; simp [List.filter_cons,hp,hq]; omega
      · have lt := strong ⟨z,mem,hp,hq⟩
        simp only [List.filter_cons]
        cases px : P x <;> cases qx : Q x <;> simp_all <;> omega

noncomputable def depth (t : Tree q) (a : V t) := by
  classical exact ((List.finRange t.n).filter (fun x => decide (Anc t x a))).length

theorem depthStrict (ab : Anc t a b) (ne : a≠b) : depth t a<depth t b := by
  classical
  apply (strictCount _ _ _ (fun x h => by
    simp only [decide_eq_true_eq] at h ⊢; exact trans h ab)).2
  exact ⟨b,memAll b,by simpa using fun ba => ne (anti ab ba),by simpa using refl b⟩

theorem depthBound (a : V t) : depth t a≤t.n := by
  classical
  simpa [depth] using List.length_filter_le (fun x => decide (Anc t x a)) (List.finRange t.n)

theorem rootExists (t : Tree q) : ∃ r : V t, ∀ x, Anc t r x := by
  let v : V t := ⟨0,t.nonempty⟩
  obtain ⟨_,⟨r,rfl⟩,low⟩ := MinimalBad.minimum (P:=fun n => ∃ x, depth t x=n) ⟨_,v,rfl⟩
  refine ⟨r,fun x => ?_⟩
  change t.meet r x=r
  apply Classical.byContradiction
  intro ne
  have := depthStrict (left r x) ne
  have := low _ ⟨t.meet r x,rfl⟩
  omega

def Child (t : Tree q) (r i : V t) := Anc t r i ∧ r≠i ∧
  ∀ j, Anc t r j → Anc t j i → r=j ∨ j=i

theorem branchExists (rx : Anc t a b) (ne : a≠b) :
    ∃ i, Child t a i ∧ Anc t i b := by
  let P (j : V t) := Anc t a j ∧ a≠j ∧ Anc t j b
  obtain ⟨_,⟨i,hi,rfl⟩,low⟩ := MinimalBad.minimum
    (P:=fun n => ∃ j, P j ∧ depth t j=n) ⟨_,b,⟨rx,ne,refl b⟩,rfl⟩
  refine ⟨i,⟨hi.1,hi.2.1,?_⟩,hi.2.2⟩
  intro j rj ji
  by_cases eq : a=j
  · exact Or.inl eq
  · right; apply Classical.byContradiction; intro nij
    have := depthStrict ji nij
    have := low _ ⟨j,⟨rj,eq,trans ji hi.2.2⟩,rfl⟩
    omega

theorem uniqueBranch {r i j x : V t} (a : Child t r i) (b : Child t r j)
    (ix : Anc t i x) (jx : Anc t j x) : i=j := by
  rcases along ix jx with ij|ji
  · exact (b.2.2 i a.1 ij).resolve_left a.2.1
  · exact ((a.2.2 j b.1 ji).resolve_left b.2.1).symm

theorem splitMeet {r i j x y : V t} (a : Child t r i) (b : Child t r j)
    (ix : Anc t i x) (jy : Anc t j y) (ne : i≠j) : t.meet x y=r := by
  have below := glb (trans a.1 ix) (trans b.1 jy)
  by_cases eq : r=t.meet x y
  · exact eq.symm
  · obtain ⟨k,kc,km⟩ := branchExists below eq
    have ki := uniqueBranch kc a (trans km (left x y)) ix
    have kj := uniqueBranch kc b (trans km (right x y)) jy
    exact False.elim (ne (ki.symm.trans kj))

#print axioms rootExists
#print axioms splitMeet
end StandardTree
