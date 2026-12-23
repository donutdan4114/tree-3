import TreeThree.MixedOrder
import TreeThree.T5WideFront

/-! A nine-move preliminary play for either type of four-vertex tag.
The six middle moves have two distinguished side arms. The rest of
their side arms are green leaves. -/
namespace TreeThree.MixedFront
open NativeBranches FundingShapes TreeResearch
open T5 (Setup Good arms frame high pair)
open EJ (Has rootChild into)
open EJPrelude (M)
open DPrelude (Tiny green)
open Mixed (Marked code)

variable {p q : Small.Bi} {a z y U V X : Bi} {n m k l : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

def sides (U V : Bi) (k : Nat) := arms U (arms V (fun _ : Fin k => leaf C))
def row (z U V : Bi) (k : Nat) := frame z (sides U V k)

def middle (z : Bi) :=
  [row z (leaf B) (leaf B) 0, row z (M 0) (green 0) 0, row z (leaf B) (green 2) 0,
    row z (leaf B) (green 1) 2, row z (leaf B) (green 1) 1, row z (leaf B) (green 1) 0]

def front (z y : Bi) := unary B y :: high z :: (middle z ++ [pair z z])

theorem length (z y : Bi) : (front z y).length = 9 := rfl

private theorem tiny (u : Tiny U) (v : Tiny V) (k : Nat) :
    ∀ i, Tiny (sides U V k i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact u
  | succ i =>
    cases i using Fin.cases with
    | zero => exact v
    | succ i => exact .stem 0 (by decide)

private theorem size (sz : z.nodes.length = 4) (U V : Bi) (k : Nat) :
    (row z U V k).nodes.length = 5 + (U.nodes.length + (V.nodes.length + k)) := by
  rw [row,T5.frameSize sz]
  have h : (leaf C).nodes.length = 1 := rfl
  simp [sides,List.finRange,List.ofFn_succ,Function.comp_def,h,List.ofFn_const,
    List.sum_replicate_nat]
  rfl

private theorem blue (i : Fin (k+1+1)) (b : Has (sides U (green l) k i)) : i = 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => exact (EChain.blue_not_stem _ l b).elim
    | succ i => exact (EJ.noGreen b).elim

private theorem noDouble (sz : z.nodes.length = 4) (u : Tiny U) (h : l ≤ 2) (k : Nat) :
    ¬ Enters (row z (leaf B) (leaf B) 0) (row z U (green l) k) := by
  intro e
  obtain ⟨f,inj,sub⟩ := T5.frameMatch sz (tiny u (.stem l h) k) e
  have a := blue (U:=U) (l:=l) (f 0) (sub 0)
  have b := blue (U:=U) (l:=l) (f 1) (sub 1)
  exact absurd (inj 0 1 (a.trans b.symm)) (by decide)

private theorem noMark (sz : z.nodes.length = 4) (h : l ≤ 2) (k : Nat) :
    ¬ Enters (row z (M 0) (green 0) 0) (row z (leaf B) (green l) k) := by
  intro e
  obtain ⟨f,_,sub⟩ := T5.frameMatch sz (tiny .blue (.stem l h) k) e
  have a := blue (U:=leaf B) (l:=l) (f 0) (into (EJ.hasRoot _) (sub 0))
  have cmp := sub 0
  rw [a] at cmp
  exact (by decide : ¬ 2 ≤ 1) (EChain.mono cmp)

private theorem noLong (sz : z.nodes.length = 4) (k : Nat) :
    ¬ Enters (row z (leaf B) (green 2) 0) (row z (leaf B) (green 1) k) := by
  intro e
  obtain ⟨f,_,sub⟩ := T5.frameMatch sz (tiny .blue (.stem 1 (by decide)) k) e
  have le (i : Fin (k+1+1)) : (sides (leaf B) (green 1) k i).nodes.length ≤ 2 := by
    cases i using Fin.cases with
    | zero => exact (by decide : 1 ≤ 2)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Nat.le_refl 2
      | succ i => exact (by decide : 1 ≤ 2)
  exact (by decide : ¬ 3 ≤ 2) ((EChain.mono (sub 1)).trans (le _))

private theorem shorter (sz : z.nodes.length = 4) (h : l < k) :
    ¬ Enters (row z (leaf B) (green 1) k) (row z (leaf B) (green 1) l) := by
  intro e
  have le := EChain.mono e
  rw [size sz,size sz] at le
  omega

theorem playMiddle (sz : z.nodes.length = 4) :
    Legal Enters (fun t => t.nodes.length) 7 (middle z) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp,trivial⟩
  all_goals first | (dsimp only; rw [size sz]; decide) | skip
  all_goals
    intro X m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  · rcases m with rfl|rfl|rfl|rfl|rfl
    · exact noDouble sz .marked (by decide) _
    all_goals exact noDouble sz .blue (by decide) _
  · rcases m with rfl|rfl|rfl|rfl <;> exact noMark sz (by decide) _
  · rcases m with rfl|rfl|rfl <;> exact noLong sz _
  · rcases m with rfl|rfl <;> exact shorter sz (by decide)
  subst X
  exact shorter sz (by decide)

private theorem shape (m : X ∈ middle z) :
    ∃ U V k, X = row z U V k ∧ Tiny U ∧ Tiny V ∧ Has U ∧
      (Has V ∨ 1 < U.nodes.length ∨ 1 < V.nodes.length) := by
  simp only [middle,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,rfl,.blue,.blue,EJ.hasRoot _,.inl (EJ.hasRoot _)⟩
  · exact ⟨_,_,_,rfl,.marked,.stem 0 (by decide),EJ.hasRoot _,.inr (.inl (by decide))⟩
  · exact ⟨_,_,_,rfl,.blue,.stem 2 (by decide),EJ.hasRoot _,.inr (.inr (by decide))⟩
  all_goals exact ⟨_,_,_,rfl,.blue,.stem 1 (by decide),EJ.hasRoot _,.inr (.inr (by decide))⟩

private theorem fiveSix (s : Setup p q a z y) : ¬ Enters (unary B y) (high z) := by
  have under {T : Bi} (h : Enters (unary B y) (unary C T)) : Enters (unary B y) T := by
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact dive
  intro cmp
  have le := EChain.mono (under (under cmp))
  rw [s.long,s.size] at le
  omega

private theorem above (s : Setup p q a z y)
    (ok : ∀ i, ys i = z ∨ ¬ Enters z (ys i)) :
    ¬ Enters (unary B y) (frame z ys) ∧ ¬ Enters (high z) (frame z ys) := by
  have no {T : Bi} (has : Enters z T) (b : 4 < T.nodes.length) (i : Fin (m+1))
      (e : Enters T (arms z ys i)) : False := by
    have lt : ¬ T.nodes.length ≤ z.nodes.length := by rw [s.size]; omega
    cases i using Fin.cases with
    | zero => exact lt (EChain.mono e)
    | succ j =>
      rw [T5.slot] at e
      rcases ok j with h|h
      · rw [h] at e
        exact lt (EChain.mono e)
      exact h (into has e)
  constructor
  · intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact no s.contains (by rw [s.long]; decide) i dive
  have h : Enters z (unary C z) := rootChild (a:=fun _ : Fin 1 => z) 0
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,sub⟩|⟨i,dive⟩
  · exact no h (by rw [T5.unarySize,s.size]; decide) _ (sub 0)
  exact no (T:=high z) (into h (rootChild (a:=fun _ : Fin 1 => unary C z) 0))
    (by rw [high,T5.unarySize,T5.unarySize,s.size]; decide) i dive

private theorem avoid (s : Setup p q a z y) (m : X ∈ middle z ++ [pair z z]) :
    ¬ Enters (unary B y) X ∧ ¬ Enters (high z) X := by
  rcases List.mem_append.mp m with h|h
  · obtain ⟨U,V,k,rfl,u,v,_⟩ := shape h
    exact ⟨T5.noExtra s (tiny u v k),T5.noHigh s.size (tiny u v k)⟩
  rw [List.mem_singleton.mp h]
  exact above (ys:=fun _ : Fin 1 => z) s (fun _ => .inl rfl)

private theorem tail (sz : z.nodes.length = 4) :
    Legal Enters (fun t => t.nodes.length) 7 (middle z ++ [pair z z]) := by
  refine DecimalExchange.join (playMiddle sz) ⟨?_,by simp,trivial⟩ ?_
  · change (pair z z).nodes.length ≤ 13
    rw [T5Wide.pairSize sz,sz]
    decide
  intro X m Y h cmp
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨U,V,k,rfl,_⟩ := shape m
  obtain ⟨i,dive⟩ := forcedDive _ _ _ _ (by omega : 2 < k+1+1+1) cmp
  have lt : ¬ (row z U V k).nodes.length ≤ z.nodes.length := by rw [size sz,sz]; omega
  rcases EJPrelude.twoCases i with rfl|rfl <;> exact lt (EChain.mono dive)

theorem play (s : Setup p q a z y) :
    Legal Enters (fun t => t.nodes.length) 5 (front z y) := by
  refine ⟨s.long.le,?_,?_,fun _ h => (avoid s h).2,tail s.size⟩
  · intro X h
    rcases List.mem_cons.mp h with rfl|h
    · exact fiveSix s
    exact (avoid s h).1
  dsimp only
  rw [high,T5.unarySize,T5.unarySize,s.size]

theorem casesFront (s : Setup p q a z y) (m : X ∈ front z y) :
    Good a X ∧ Enters z X := by
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨s.extra,s.contains⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨Good.node (cs:=fun _ : Fin 1 => unary C z) (fun _ =>
      Good.node (cs:=fun _ : Fin 1 => z) (fun _ => s.tag)),
      into (rootChild (a:=fun _ : Fin 1 => z) 0)
        (rootChild (a:=fun _ : Fin 1 => unary C z) 0)⟩
  rcases List.mem_append.mp m with h|h
  · obtain ⟨U,V,k,rfl,u,v,_⟩ := shape h
    exact T5.frameGood s (tiny u v k)
  rw [List.mem_singleton.mp h]
  refine ⟨Good.node (cs:=arms z (fun _ : Fin 1 => z)) ?_,T5Wide.pairMark _ _⟩
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl <;> exact s.tag

theorem big (s : Setup p q a z y) (m : X ∈ front z y) : 4 < X.nodes.length := by
  rcases List.mem_cons.mp m with rfl|m
  · rw [s.long]; decide
  rcases List.mem_cons.mp m with rfl|m
  · rw [high,T5.unarySize,T5.unarySize,s.size]; decide
  rcases List.mem_append.mp m with h|h
  · obtain ⟨U,V,k,rfl,_⟩ := shape h
    rw [size s.size]
    omega
  rw [List.mem_singleton.mp h,T5Wide.pairSize s.size,s.size]
  decide

private theorem noStripe (hu : Has U)
    (hv : Has V ∨ 1 < U.nodes.length ∨ 1 < V.nodes.length) :
    ¬ MixedOrder.Fits (sides U V k) (Mixed.stripe n) := by
  rintro ⟨f,inj,sub⟩
  have only (i : Fin (n+1)) (h : Has (Mixed.stripe n i)) : i = 0 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact (EJ.noGreen h).elim
  have lim (i : Fin (k+1+1)) : (sides U V k i).nodes.length ≤ 1 :=
    (EChain.mono (sub i)).trans (MixedOrder.stripeSize _).le
  rcases hv with b|l|l
  · have fixed := only _ (into hu (sub 0))
    have fixed' := only _ (into b (sub 1))
    exact (0 : Fin (k+1)).succ_ne_zero (inj (fixed'.trans fixed.symm))
  · exact Nat.not_le_of_lt l (lim 0)
  exact Nat.not_le_of_lt l (lim 1)

private theorem separateFrame (s : Setup p q a z y) (m : X ∈ front z y)
    (free : ∀ i, ¬ Enters z (ys i))
    (avoid : ∀ U V k, Has U → (Has V ∨ 1 < U.nodes.length ∨ 1 < V.nodes.length) →
      ¬ MixedOrder.Fits (sides U V k) ys) : ¬ Enters X (frame z ys) := by
  have above_ := above s (ys:=ys) (fun i => .inr (free i))
  rcases List.mem_cons.mp m with rfl|m
  · exact above_.1
  rcases List.mem_cons.mp m with rfl|m
  · exact above_.2
  intro cmp
  rcases List.mem_append.mp m with h|h
  · obtain ⟨U,V,k,rfl,_,_,hu,hv⟩ := shape h
    exact avoid U V k hu hv (MixedOrder.frameMatch s.size free cmp)
  rw [List.mem_singleton.mp h] at cmp
  obtain ⟨f,_,sub⟩ := MixedOrder.frameMatch s.size free cmp
  exact free _ (sub 0)

theorem separate (s : Setup p q a z y) (m : X ∈ front z y) (u : Marked z) :
    ¬ Enters X (code u) := by
  cases u with
  | root =>
    intro cmp
    have le : X.nodes.length ≤ z.nodes.length := EChain.mono cmp
    exact Nat.not_le_of_lt (big s m) (le.trans s.size.le)
  | stem =>
    refine separateFrame (ys:=fun i : Fin 0 => Fin.elim0 i) s m (fun i => i.elim0) ?_
    intro U V k _ _ fits
    have := fits.le
    omega
  | blue n =>
    exact separateFrame (ys:=Mixed.stripe n) s m (MixedOrder.stripeFree s.size)
      (fun _ _ _ hu hv => noStripe hu hv)
  | green xs clear =>
    refine separateFrame s m (MixedOrder.padFree s.blue clear) ?_
    rintro U V k hu _ ⟨f,_,sub⟩
    exact MixedOrder.purePad clear (f 0) (into hu (sub 0))
  | both T free _ _ =>
    refine separateFrame (ys:=fun _ : Fin 1 => T) s m (fun _ => free) ?_
    intro U V k _ _ fits
    have := fits.le
    omega

#print axioms play
#print axioms casesFront
#print axioms separate
end TreeThree.MixedFront
