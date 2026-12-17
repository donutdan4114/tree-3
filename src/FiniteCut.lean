import Funding
import NativeChildren

/-! A last first-pure occurrence in an arbitrary native finite-colour history. -/
namespace FiniteCut

variable {q : Nat}

open TreeResearch StandardTree GlobalExchange

def Pure (c : Fin q) (T : Tree q) := ∀ i, T.colour i=c

noncomputable def W (c : Fin q) := 2+peak 2 (fun T : Tree q => ¬Pure c T)

theorem pureUnique {T : Tree q} {c d : Fin q} (a : Pure c T) (b : Pure d T) : c=d := by
  let i : Fin T.n := ⟨0,T.nonempty⟩
  exact (a i).symm.trans (b i)

theorem closed (c : Fin q) (T U : Tree q) (e : Nonempty (Embedding T U)) (h : Pure c U) : Pure c T := by
  obtain ⟨f⟩ := e; exact fun i => (f.label i).symm.trans (h (f.f i))

def Covers (xs : List (Tree q)) := ∀ c : Fin q, ∃ T∈xs, Pure c T

theorem count {xs : List (Tree q)} (all : Covers xs) : q≤xs.length := by
  classical
  have pick (c : Fin q) : ∃ i : Fin xs.length, Pure c (xs.get i) := by
    obtain ⟨T,ht,h⟩ := all c
    obtain ⟨i,eq⟩ := List.get_of_mem ht
    exact ⟨i,eq ▸ h⟩
  let index (c : Fin q) := (pick c).choose
  apply NativeChildren.finiteInjection index
  intro c d same
  have hc : Pure c (xs.get (index c)) := (pick c).choose_spec
  have hd : Pure d (xs.get (index d)) := (pick d).choose_spec
  rw [same] at hc; exact pureUnique hc hd

theorem lastCut (pos : 0<q) (xs : List (Tree q)) (all : Covers xs) :
    ∃ c pre cut rest, xs=pre++cut::rest ∧ Pure c cut ∧
      (∀T∈pre, ¬Pure c T) ∧ (∀d, d≠c → ∃ T∈pre, Pure d T) ∧ q≤pre.length+1 := by
  classical
  generalize eq : xs.reverse = ys
  have hx : xs=ys.reverse := by rw [←eq,List.reverse_reverse]
  subst xs
  clear eq
  induction ys with
  | nil =>
    obtain ⟨T,h,_⟩ := all ⟨0,pos⟩; contradiction
  | cons last ys ih =>
    simp only [List.reverse_cons] at all ⊢
    let xs := ys.reverse
    change Covers (xs++[last]) at all
    by_cases old : Covers xs
    · obtain ⟨c,pre,cut,rest,eq,h,free,found,cap⟩ := ih old
      exact ⟨c,pre,cut,rest++[last],by simp [eq],h,free,found,cap⟩
    · have missing : ∃ c : Fin q, ¬∃ T∈xs, Pure c T := Classical.not_forall.mp old
      obtain ⟨c,miss⟩ := missing
      obtain ⟨y,mem,py⟩ := all c
      have ey : y=last := by
        rcases List.mem_append.mp mem with h|h
        · exact False.elim (miss ⟨y,h,py⟩)
        · exact List.mem_singleton.mp h
      subst y
      refine ⟨c,xs,last,[],rfl,py,fun x hx h => miss ⟨x,hx,h⟩,?_,by simpa using count all⟩
      intro d ne
      obtain ⟨T,ht,pd⟩ := all d
      rcases List.mem_append.mp ht with h|h
      · exact ⟨T,h,pd⟩
      · obtain rfl := List.mem_singleton.mp h; exact (ne (pureUnique pd py)).elim

theorem orientation (pos : 0<q) (xs : List (Tree q)) :
    (∃ c, ∀T∈xs, ¬Pure c T) ∨
    ∃ c pre cut rest, xs=pre++cut::rest ∧ Pure c cut ∧
      (∀T∈pre, ¬Pure c T) ∧ (∀d, d≠c → ∃ T∈pre, Pure d T) ∧ q≤pre.length+1 := by
  classical
  by_cases h : Covers xs
  · exact Or.inr (lastCut pos xs h)
  · obtain ⟨c,missing⟩ := Classical.not_forall.mp h
    exact Or.inl ⟨c,fun T ht p => missing ⟨T,ht,p⟩⟩

/-- A globally longest play already contains a pure move of each colour:
otherwise its missing-colour singleton is a legal strict extension. -/
theorem maximumCovers {t : Nat} (start : 0<t) {xs : List (Tree q)}
    (legal : TreeLegal t xs) (longest : xs.length=peak t (fun _ : Tree q => True)) : Covers xs := by
  classical
  intro c
  apply Classical.byContradiction
  intro missing
  let one := ColourOpening.single c
  have pureOne : Pure c one := fun _ => rfl
  have sizeOne : one.n=1 := rfl
  have singleton : TreeLegal (t+xs.length) [one] :=
    ⟨by omega,by simp,trivial⟩
  have extended := DecimalExchange.join legal singleton (by
    intro S hS T hT e
    obtain rfl := List.mem_singleton.mp hT
    exact missing ⟨S,hS,closed c S one e pureOne⟩)
  have cost := (peakSpec t (fun _ : Tree q => True)).2 _ extended (fun _ _ => trivial)
  simp only [List.length_append,List.length_cons,List.length_nil] at cost
  omega

theorem maximumOrientation (pos : 0<q) {xs : List (Tree q)} (legal : TreeLegal 2 xs)
    (longest : xs.length=peak 2 (fun _ : Tree q => True)) :
    ∃ c pre cut rest, xs=pre++cut::rest ∧ Pure c cut ∧
      (∀T∈pre, ¬Pure c T) ∧ (∀d, d≠c → ∃ T∈pre, Pure d T) ∧ q≤pre.length+1 :=
  lastCut pos xs (maximumCovers (by decide) legal longest)

#print axioms orientation
#print axioms maximumOrientation
end FiniteCut
