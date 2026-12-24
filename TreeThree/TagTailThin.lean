import TreeThree.TagTailCount

/-! A sparse intermediate layer locks the small components in every
surviving high-cost move. -/
namespace TreeThree.TagTail
open TreeResearch TrioNext
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k : Nat} {P : Trio → Prop}
variable {i j : Fin 3} {A B : Tree 1}

/-- At most one surviving shape of this cost. -/
def Thin (k : Nat) (P : Trio → Prop) :=
  ∀ ⦃x y⦄, P x → P y → cost x = k → cost y = k → Match x y

/-- With a survivor at cost s, ranks b,b+1,s-1,s all contribute.
If every layer between contributed twice, the suffix would be too long. -/
theorem layer (pr : Prunable P b) (opt : Opt s (Live P pre) tail)
    (clock : tail.length + 2*b+2 < 2*s) (p : Live P pre x) (high : s ≤ cost x) :
    ∃ k, b+2 ≤ k ∧ k+2 ≤ s ∧ Thin k (Live P pre) := by
  have rank (k : Nat) (a : b ≤ k) (c : k ≤ s) :
      ∃ y, Live P pre y ∧ cost y = k := by
    obtain ⟨y,u,v,w⟩ := pr.between p.1 a (c.trans high)
    exact ⟨y,⟨u,fun z m e => p.2 z m (law.trans e w)⟩,v⟩
  have room : b+4 ≤ s := by
    choose f g using fun i : Fin (s-b+1) => rank (b+i.val) (by omega) (by omega)
    have h := count f (xs:=tail)
      (fun i => opt.maxed.initial law (g i).1 (by rw [(g i).2]; omega))
      (fun i j a c => by
        have u := mono a
        have v := mono c
        rw [(g i).2,(g j).2] at u v
        exact Fin.ext (by omega))
    rw [Fintype.card_fin] at h
    omega
  let d := s-b-3
  by_contra no
  have witness (i : Fin d) :
      ∃ f : Bool → Trio, (∀ j, Live P pre (f j) ∧ cost (f j) = b+2+i.val) ∧
        ¬ Match (f false) (f true) := by
    have w : ¬ Thin (b+2+i.val) (Live P pre) :=
      fun h => no ⟨_,by omega,by omega,h⟩
    unfold Thin at w
    push_neg at w
    obtain ⟨u,y,a,q,r,m,h⟩ := w
    refine ⟨fun j => if j then y else u,?_,h⟩
    intro j
    cases j
    · exact ⟨a,r⟩
    exact ⟨q,m⟩
  choose f g using witness
  let atEnd (j : Fin 4) := if j.val < 2 then b+j.val else s-3+j.val
  have cap (j) : b ≤ atEnd j ∧ atEnd j ≤ s := by unfold atEnd; split <;> omega
  choose u v using fun j => rank (atEnd j) (cap j).1 (cap j).2
  let h : (Fin d × Bool) ⊕ Fin 4 → Trio := Sum.elim (fun ij => f ij.1 ij.2) u
  have hits (ij) : Present Match tail (h ij) := by
    rcases ij with ⟨i,j⟩|j
    · exact opt.maxed.initial law ((g i).1 j).1 (by
        change cost (f i j) ≤ s
        rw [((g i).1 j).2]
        omega)
    exact opt.maxed.initial law (v j).1 ((v j).2.le.trans (cap j).2)
  have diff (i : Fin d) (l : Bool) (j : Fin 4) : cost (f i l) ≠ cost (u j) := by
    rw [((g i).1 l).2,(v j).2]
    unfold atEnd
    split <;> omega
  have bound := count h hits (by
    intro a c m n
    have eq := (mono m).antisymm (mono n)
    rcases a with ⟨i,l⟩|i <;> rcases c with ⟨j,r⟩|j
    · change cost (f i l) = cost (f j r) at eq
      rw [((g i).1 l).2,((g j).1 r).2] at eq
      have same : i=j := Fin.ext (by omega)
      subst j
      cases l <;> cases r
      · rfl
      · exact ((g i).2 m).elim
      · exact ((g i).2 n).elim
      rfl
    · exact (diff i l j eq).elim
    · exact (diff j r i eq.symm).elim
    change cost (u i) = cost (u j) at eq
    rw [(v i).2,(v j).2] at eq
    unfold atEnd at eq
    exact congrArg Sum.inr (Fin.ext (by split_ifs at eq <;> omega)))
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin] at bound
  omega

def Rule (P : Trio → Prop) (b : Nat) :=
  (P = Pair ∧ b = 7) ∨ (P = Three ∧ b = 9)

theorem Rule.prune (r : Rule P b) : Prunable P b := by
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pairPrune
  exact triplePrune

theorem Rule.low (r : Rule P b) : b ≤ 9 := by
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem Rule.minCost (r : Rule P b) : 7 ≤ b := by
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem Rule.arm (r : Rule P b) (p : P x) (l : Fin 3) :
    (x l).n + b ≤ cost x + 3 := by
  unfold cost
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨i,s,m⟩ := p
    have a := m 0
    have c := m 1
    have d := m 2
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl <;> omega
  have a := p 0
  have c := p 1
  have d := p 2
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl <;> omega

theorem Rule.size (r : Rule P b) (p : P x) (no : ¬ Wide 4 x) (big : 4 ≤ (x i).n) :
    (x i).n + b = cost x + 3 := by
  apply Nat.le_antisymm (r.arm p i)
  have a := narrowSize no big 0
  have c := narrowSize no big 1
  have d := narrowSize no big 2
  unfold cost
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨l,s,_⟩ := p
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl <;> omega
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> omega

def put (x : Trio) (i : Fin 3) (A : Tree 1) : Trio := fun l => if l=i then A else x l

theorem put_cost : cost (put x i A) + (x i).n = cost x + A.n := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    simp [cost,put] <;> omega

theorem put_live (pr : Prunable P b) (p : Live P pre x)
    (big : 4 ≤ A.n) (e : E A (x i)) : Live P pre (put x i A) := by
  have f : Match (put x i A) x := by
    refine ⟨id,Function.injective_id,?_⟩
    intro l
    by_cases h : l=i
    · subst l; simpa [put] using e
    simpa only [put,if_neg h,id_eq] using ProfileTrees.law.refl (x l)
  refine ⟨?_,fun z m g => p.2 z m (law.trans g f)⟩
  obtain ⟨d,_,a,c⟩ := pr x p.1
  apply c
  intro l
  have := a l
  by_cases h : l=i
  · subst l
    simp only [put,if_true]
    exact ⟨by omega,ProfileTrees.mono e⟩
  simp [put,h,this.2.2]

theorem put_layer (r : Rule P b) (p : Live P pre x) (no : ¬ Wide 4 x)
    (big : 4 ≤ (x i).n) (lo : b+1 ≤ k) (size : A.n = k+3-b) (e : E A (x i)) :
    Live P pre (put x i A) ∧ cost (put x i A) = k := by
  have := r.low
  have h := r.size p.1 no big
  have := put_cost (x:=x) (i:=i) (A:=A)
  exact ⟨put_live r.prune p (by omega) e,by omega⟩

theorem put_match (no : ¬ Wide 4 y) (big : 4 ≤ (y j).n)
    (h : 4 ≤ A.n) (e : Match (put x i A) (put y j B)) :
    E A B ∧ ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ f i = j ∧
      ∀ l, l ≠ i → E (x l) (y (f l)) := by
  obtain ⟨f,inj,sub⟩ := e
  have eq : f i = j := by
    by_contra ne
    have a := ProfileTrees.mono (sub i)
    simp [put,ne] at a
    have := narrowSize no big (f i) ne
    omega
  refine ⟨by simpa [put,eq] using sub i,f,inj,eq,?_⟩
  intro l ne
  simpa [put,ne,show f l ≠ j from fun e => ne (inj (e.trans eq.symm))] using sub l

theorem oneShape (r : Rule P b) (p : Live P pre x) (no : ¬ Wide 4 x)
    (big : 4 ≤ (x i).n) (lo : b+1 ≤ k) (thin : Thin k (Live P pre))
    (A B : Tree 1) (a : A.n = k+3-b) (c : B.n = k+3-b)
    (u : E A (x i)) (v : E B (x i)) : E A B := by
  obtain ⟨f,m⟩ := put_layer r p no big lo a u
  obtain ⟨g,n⟩ := put_layer r p no big lo c v
  exact (put_match no big (by have := r.low; omega : 4 ≤ A.n) (thin f g m n)).1

#print axioms layer
#print axioms oneShape
end TreeThree.TagTail
