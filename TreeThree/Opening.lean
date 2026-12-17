import TreeThree.Pairs
import TreeThree.Front

/-! A common optimal opening theorem for all three clocks. Only the
availability of trees with at most three vertices matters here. -/
namespace TreeThree.Opening
open TreeResearch GlobalExchange MultiOrder Small Pairs

abbrev Game := Bi → Prop

def starts (A : Game) := ∀ x, x.n ≤ 3 → (A x ↔ hit x)

def after (A : Game) (b : Pair) (T : Bi) :=
  A T ∧ ¬E b.1 T ∧ ¬E b.2 T

noncomputable def score (A : Game) (b : Pair) := peak 4 (after A b)

noncomputable def best (A : Game) : List Pair → Nat
  | [] => 0
  | b::bs => max (score A b) (best A bs)

theorem member {A : Game} {b : Pair} {bs : List Pair} (h : b ∈ bs) :
    score A b ≤ best A bs := by
  induction bs with
  | nil => contradiction
  | cons c cs ih =>
    rw [best]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem all_le {A : Game} {bs : List Pair} {n : Nat}
    (h : ∀ b ∈ bs, score A b ≤ n) : best A bs ≤ n := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    rw [best]
    exact Nat.max_le.mpr ⟨h b (.head _),ih (fun c hc => h _ (.tail _ hc))⟩

theorem dominates {A : Game} {bs cs : List Pair}
    (rule : ∀ b ∈ bs, ∃ c ∈ cs, score A b ≤ score A c) :
    best A bs ≤ best A cs := by
  apply all_le
  intro b hb
  obtain ⟨c,hc,le⟩ := rule b hb
  exact le.trans (member hc)

theorem playable {A : Game} (start : starts A) {b : Pair} (m : b ∈ raw) :
    2 + score A b ≤ peak 2 A := by
  obtain ⟨size,fits,first,next,bad⟩ := valid m
  obtain ⟨xs,ok,perm,len⟩ := (peakSpec 4 (after A b)).1
  have full : TreeLegal 2 (b.1::b.2::xs) := by
    refine ⟨size.le,?_,fits.le,fun x hx => (perm _ hx).2.2,ok⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact bad
    · exact (perm _ h).2.1
  have cap := (peakSpec 2 A).2 _ full (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact (start _ (by omega)).mpr first
    rcases List.mem_cons.mp h with rfl|h
    · exact (start _ fits.le).mpr next
    exact (perm x h).1)
  rw [List.length_cons,List.length_cons,len] at cap
  unfold score
  omega

theorem optimal {A : Game} (h : starts A) :
    2 + peak 2 A = 4 + best A raw := by
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,perm,len⟩ := (peakSpec 2 A).1
    rw [←len]
    match xs with
    | [] | [_] => simp only [List.length_nil,List.length_cons]; omega
    | x::y::zs =>
      obtain ⟨b,m,⟨f⟩,⟨g⟩⟩ := cover ok.1 ok.2.2.1
        ((h _ (ok.1.trans (by decide))).mp (perm _ (.head _)))
        ((h _ ok.2.2.1).mp (perm _ (.tail _ (.head _)))) (ok.2.1 _ (.head _))
      have cap : zs.length ≤ score A b := by
        apply (peakSpec 4 (after A b)).2 _ ok.2.2.2.2
        intro z hz
        refine ⟨perm _ (.tail _ (.tail _ hz)),?_,?_⟩
        · rintro ⟨k⟩
          exact ok.2.1 _ (.tail _ hz) ⟨k.comp f⟩
        · rintro ⟨k⟩
          exact ok.2.2.2.1 _ hz ⟨k.comp g⟩
      have := cap.trans (member m)
      rw [List.length_cons,List.length_cons]
      omega
  · have ready : 2 ≤ peak 2 A := by
      have := playable h (b:=(edge 0 0,path 1 1 0)) (.head _)
      omega
    have cap : best A raw ≤ peak 2 A - 2 := all_le (fun _ hb => by
      have := playable h hb; omega)
    omega

private theorem clean {T : TreeResearch.Tree 1} (sz : T.n ≤ 3) : CombLevels.Full T := by
  apply (OuterReserveIdeal.fullIff T).mpr
  constructor
  · intro e
    obtain ⟨f⟩ := BinaryNative.whole.mp e
    have le := NativeChildren.finiteInjection f.f (fun _ _ => f.inj)
    rw [OuterReserveObstruction.starSize] at le
    omega
  · intro e
    obtain ⟨f⟩ := BinaryNative.whole.mp e
    have le := NativeChildren.finiteInjection f.f (fun _ _ => f.inj)
    rw [OuterReserveObstruction.doubleSize] at le
    omega

theorem startsFront : starts (Front.allow 0) := by
  intro T h
  have ok := clean (T:=flat T) h
  exact ⟨fun a b => a ⟨b,ok⟩,fun a b => a b.1⟩

theorem startsColour : starts hit := fun _ _ => Iff.rfl

theorem front : TREEn.u 0 = 4 + best (Front.allow 0) raw :=
  (Front.reduction 0).trans (optimal startsFront)

theorem colour : W 0 = 4 + best hit raw := optimal startsColour

#print axioms front
#print axioms colour
end TreeThree.Opening
