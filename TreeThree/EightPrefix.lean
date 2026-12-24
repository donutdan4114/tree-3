import TreeThree.EightValid

/-! Five opening moves leave all single-side frames available, together
with one arbitrary side and one green leaf. The arbitrary side must
avoid the tag or be equivalent to it. -/
namespace TreeThree.EightPrefix
open TreeResearch NativeBranches FundingShapes
open T5 (frame arms)
open EJ (Has into)
open MixedOrder (Fits main larger)

variable {p Y : Small.Bi} {z w T X H U : Bi} {n k : Nat}

def row (z H : Bi) (k : Nat) := frame z (arms H (fun _ : Fin k => leaf C))

def lead (z : Bi) := EightCover.shape z .b_gg

def front (z : Bi) : List Bi :=
  [lead z, row z (leaf B) 3, row z (unary C (leaf B)) 2, row z (unary B (leaf C)) 2,
    row z (leaf B) 2]

theorem length (z : Bi) : (front z).length = 5 := rfl

theorem valid (r : Shift.Order p Y w) (m : T ∈ front (unary B w)) :
    ShiftReplay.Moves p Y w (real T) := by
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact (Eight.valid r .b_gg ⟨by decide,by decide⟩).1
  · exact Eight.blue r _ (fun _ : Fin 3 => leaf C) (fun _ => Eight.green)
      (EChain.self _) Eight.cleanB
  · exact Eight.blue r _ (fun _ : Fin 2 => leaf C) (fun _ => Eight.green)
      (SevenArms.up _) (ShiftGood.unitClean Eight.cleanB)
  · exact Eight.blue r _ (fun _ : Fin 2 => leaf C) (fun _ => Eight.green)
      (EJ.hasRoot _) Eight.cleanBG
  exact Eight.blue r _ (fun _ : Fin 2 => leaf C) (fun _ => Eight.green)
    (EChain.self _) Eight.cleanB

private theorem frames (m : T ∈ front z) :
    ∃ n, ∃ xs : Fin n → Bi, T = frame z xs ∧ 2 ≤ n := by
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,EightCover.two (leaf B) (unary C (leaf C)),rfl,by decide⟩
  all_goals unfold row; exact ⟨_,_,rfl,by decide⟩

theorem mark (m : T ∈ front z) : Enters z T := by
  obtain ⟨_,xs,rfl,_⟩ := frames m
  exact main xs

theorem low (m : T ∈ front z) (no : ¬ Enters z X) : ¬ Enters T X :=
  fun e => no (into (mark m) e)

theorem root (sz : z.nodes.length = 4) (m : T ∈ front z) : ¬ Enters T z := by
  obtain ⟨_,xs,rfl,_⟩ := frames m
  exact larger sz xs

private theorem matchSides {i j : Nat} {xs : Fin i → Bi} {ys : Fin j → Bi}
    (sz : z.nodes.length = 4)
    (lim : ∀ l, Enters z (ys l) → Enters (ys l) z)
    (cmp : Enters (frame z xs) (frame z ys)) : Fits xs ys := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨k,dive⟩
  · exact MixedOrder.cancel (z:=z) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases k using Fin.cases with
  | zero => exact (larger sz xs dive).elim
  | succ l => exact (larger sz xs (into dive (lim l (into (main xs) dive)))).elim

theorem pair (sz : z.nodes.length = 4) (m : T ∈ front z)
    (lim : Enters z X → Enters X z) : ¬ Enters T (T5.pair z X) := by
  obtain ⟨n,xs,rfl,wide⟩ := frames m
  intro e
  have le := (matchSides (ys:=fun _ : Fin 1 => X) sz (fun _ => lim) e).le
  omega

theorem single (sz : z.nodes.length = 4) (m : T ∈ front z) : ¬ Enters T (unary C z) := by
  intro e
  apply pair sz m (X:=z) id
  exact into e (SevenArms.rise (xs:=arms z (fun _ : Fin 1 => z)) (i:=0) (EChain.self _))

private theorem toRow {xs : Fin n → Bi} (sz : z.nodes.length = 4)
    (lim : Enters z H → Enters H z) (e : Enters (frame z xs) (row z H k)) :
    Fits xs (arms H (fun _ : Fin k => leaf C)) := by
  apply matchSides sz _ e
  intro i
  cases i using Fin.cases with
  | zero => exact lim
  | succ i =>
    intro t
    have h := EChain.mono t
    change z.nodes.length ≤ 1 at h
    omega

private theorem noLead (sz : z.nodes.length = 4) (lim : Enters z H → Enters H z) :
    ¬ Enters (lead z) (row z H k) := by
  intro e
  obtain ⟨f,inj,sub⟩ := toRow (xs:=EightCover.two (leaf B) (unary C (leaf C))) sz lim e
  have fixed (i : Fin 2) : f i = 0 := by
    have h := sub i
    cases eq : f i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [eq] at h
      rcases EJPrelude.twoCases i with rfl|rfl
      · exact (Eight.green h).elim
      exact absurd (EChain.mono h) (by decide : ¬ 2 ≤ 1)
  exact absurd (inj ((fixed 0).trans (fixed 1).symm)) (by decide)

theorem side (sz : z.nodes.length = 4) (m : T ∈ front z)
    (lim : Enters z H → Enters H z) :
    ¬ Enters T (frame z (arms H (fun _ : Fin 1 => leaf C))) := by
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact noLead (k:=1) sz lim
  all_goals
    intro e
    have le := (toRow (k:=1) sz lim e).le
    contradiction

private theorem simple (sz : z.nodes.length = 4) (h : H.nodes.length ≤ 2) :
    Enters z H → Enters H z := by
  intro e
  have := EChain.mono e
  omega

private theorem head (sz : z.nodes.length = 4) (h : H.nodes.length ≤ 2) (b : Has U)
    (e : Enters (row z U n) (row z H k)) : Enters U H :=
  ShiftOrder.head b (fun _ => Eight.green) (toRow sz (simple sz h) e)

private theorem native (sz : z.nodes.length = 4) :
    Legal Enters (fun t => t.nodes.length) 8 (front z) := by
  have b := simple (H:=leaf B) sz (by decide)
  have gb := simple (H:=unary C (leaf B)) sz (by decide)
  have bg := simple (H:=unary B (leaf C)) sz (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp,trivial⟩
  · exact (EightCover.small sz .b_gg).trans_le (by decide)
  all_goals first | (dsimp only; rw [row,T5.frameSize sz]; decide) | skip
  all_goals
    intro X m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  · rcases m with rfl|rfl|rfl|rfl
    · exact noLead sz b
    · exact noLead sz gb
    · exact noLead sz bg
    exact noLead sz b
  · intro e
    rcases m with rfl|rfl|rfl
    · exact absurd (toRow sz gb e).le (by decide)
    · exact absurd (toRow sz bg e).le (by decide)
    exact absurd (toRow sz b e).le (by decide)
  · intro e
    rcases m with rfl|rfl
    · have cmp := head sz (by decide) (SevenArms.up _) e
      rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,dive⟩
      · contradiction
      exact absurd (EChain.mono dive) (by decide : ¬ 2 ≤ 1)
    exact absurd (EChain.mono (head sz (by decide) (SevenArms.up _) e)) (by decide : ¬ 2 ≤ 1)
  subst X
  intro e
  exact absurd (EChain.mono (head sz (by decide) (EJ.hasRoot _) e)) (by decide : ¬ 2 ≤ 1)

theorem play (sz : z.nodes.length = 4) : TreeLegal 8 ((front z).map real) :=
  transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) (native sz)

#print axioms valid
#print axioms play
#print axioms pair
#print axioms side
end TreeThree.EightPrefix
