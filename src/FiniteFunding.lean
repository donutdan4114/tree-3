import FiniteCut
import ColourOrder

/-! The one-colour component and its uniform funding in every finite palette. -/
namespace FiniteFunding

variable {a b q : Nat}

open TreeResearch StandardTree GlobalExchange FiniteCut

def recolour (f : Fin a → Fin b) (T : Tree a) : Tree b :=
  OpeningEquivalence.labels T (fun i => f (T.colour i))

theorem mapLegal (f : Fin a → Fin b) (inj : ∀{i j}, f i=f j → i=j)
    {t : Nat} {xs : List (Tree a)} (h : TreeLegal t xs) : TreeLegal t (xs.map (recolour f)) :=
  transfer (recolour f) (fun ⟨e⟩ => ⟨⟨e.f,e.inj,fun i => inj (e.label i),e.infimum⟩⟩)
    (fun _ => Nat.le_refl _) h

def paint (c : Fin q) (T : Tree 1) := recolour (fun _ => c) T
def erase (T : Tree q) := recolour (fun _ => (0 : Fin 1)) T

theorem paintLegal (c : Fin q) {t} {xs : List (Tree 1)} (ok : TreeLegal t xs) :
    TreeLegal t (xs.map (paint c)) := mapLegal (fun _ : Fin 1 => c) (fun {_ _} _ => Subsingleton.elim _ _) ok

theorem eraseOrder {c : Fin q} {T U : Tree q} (a : Pure c T) (b : Pure c U)
    (e : Nonempty (Embedding (erase T) (erase U))) : Nonempty (Embedding T U) := by
  obtain ⟨f⟩ := e; exact ⟨⟨f.f,f.inj,fun x => (b _).trans (a x).symm,f.infimum⟩⟩

theorem eraseLegal {c : Fin q} {xs : List (Tree q)} {t} (good : TreeLegal t xs)
    (all : Permit (Pure c) xs) : TreeLegal t (xs.map erase) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨good.1,?_,ih good.2.2 (fun T hT => all _ (List.mem_cons_of_mem _ hT))⟩
    intro U hU e; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hU
    exact good.2.1 y hy (eraseOrder (all _ (by simp)) (all _ (List.mem_cons_of_mem _ hy)) e)

theorem purePeak (c : Fin q) (t : Nat) : peak t (Pure c)=peak t (fun _ : Tree 1 => True) := by
  apply Nat.le_antisymm
  · obtain ⟨xs,good,all,len⟩ := (peakSpec t (Pure c)).1
    have h := (peakSpec t (fun _ : Tree 1 => True)).2 _ (eraseLegal good all) (by simp [Permit])
    simpa only [List.length_map,len] using h
  · obtain ⟨xs,good,_,len⟩ := (peakSpec t (fun _ : Tree 1 => True)).1
    have h := (peakSpec t (Pure c)).2 _ (paintLegal c good) (by
      intro U hU; obtain ⟨T,_,rfl⟩ := List.mem_map.mp hU; exact fun _ => rfl)
    simpa only [List.length_map,len] using h

theorem second (c : Fin q) (hq : 2≤q) : ∃ d : Fin q, d≠c := by
  by_cases z : c.val=0
  · exact ⟨⟨1,by omega⟩,fun eq => by have := congrArg Fin.val eq; dsimp at this; omega⟩
  · exact ⟨⟨0,by omega⟩,fun eq => z (congrArg Fin.val eq.symm)⟩

theorem funded (c : Fin q) (hq : 2≤q) : CombReplay.tower 250+3≤W c := by
  obtain ⟨d,dc⟩ := second c hq
  let f (i : Fin 2) := if i=FundingShapes.B then d else c
  have inject : ∀ {i j}, f i=f j → i=j := by
    intro i j eq; dsimp [f] at eq
    rcases ColourOrder.eitherColour i with rfl|rfl <;> rcases ColourOrder.eitherColour j with rfl|rfl <;>
      simp_all [FundingShapes.B,FundingShapes.C]
  obtain ⟨xs,good,marked,len⟩ := Funding.witness
  have h := (peakSpec 2 (fun t => ¬Pure c t)).2 _ (mapLegal f inject good) (by
    intro U hU mono
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hU
    obtain ⟨i,at_⟩ := marked _ hT
    have eq := mono i
    change f (T.colour i)=c at eq
    exact dc (by simpa [f,at_] using eq))
  simp only [List.length_map] at h; unfold W; omega

/-- An oversized outsider need only contain some colour different from c.
The protected prefix may use a different such colour at every move. -/
theorem doubled {c : Fin q} {pre : List (Tree q)} {S : Tree q}
    (valid : TreeLegal 2 pre) (out : ∀T∈pre, ¬Pure c T)
    (live : ∀T∈pre, ¬Nonempty (Embedding T S))
    (outside : ¬Pure c S) (big : 2+pre.length≤S.n) : 2*(2+pre.length)≤W c := by
  classical
  obtain ⟨i,ne⟩ := Classical.not_forall.mp outside
  let j := 2+pre.length
  obtain ⟨xs,play,len,items⟩ := MarkedPruning.descending (c:=S.colour i) (T:=S) ⟨i,rfl⟩ j big
  have ok := DecimalExchange.join valid play (by
    intro T ht U hu ⟨g⟩; obtain ⟨h⟩ := (items U hu).2.2
    exact live T ht ⟨h.comp g⟩)
  have paid := (peakSpec 2 (fun T => ¬Pure c T)).2 _ ok (by
    intro T ht
    rcases List.mem_append.mp ht with a|a
    · exact out _ a
    · obtain ⟨x,hx⟩ := (items T a).2.1
      exact fun h => ne (hx.symm.trans (h x)))
  simp only [List.length_append,len] at paid; unfold W; dsimp [j] at paid; omega

theorem outside (c : Fin q) : Outside (fun _ : Tree q => True) (Pure c)=(fun T => ¬Pure c T) := by
  funext T; apply propext
  exact ⟨And.right,fun h => ⟨trivial,h⟩⟩

theorem inside (c : Fin q) : Inside (fun _ : Tree q => True) (Pure c)=Pure c := by
  funext T; apply propext
  exact ⟨And.right,fun h => ⟨trivial,h⟩⟩

theorem cheap {c : Fin q} {pre rest : List (Tree q)} {y : Tree q}
    (valid : TreeLegal 2 (pre++y::rest)) (allowed : ∀T∈pre, ¬Pure c T) (pureY : Pure c y)
    (fit : ∀S∈rest, ¬Pure c S → S.n≤2+pre.length) :
    2+(pre++y::rest).length≤W c+peak (W c) (fun _ : Tree 1 => True) := by
  have h := affordableHistory (fun _ : Tree q => True) (Pure c) (closed c) pre (y::rest)
    valid (fun _ _ => trivial) allowed (by
      intro T ht notpure; rcases List.mem_cons.mp ht with rfl|tail
      · exact (notpure pureY).elim
      · exact fit _ tail notpure)
  rw [outside,inside,purePeak] at h
  unfold W; omega

theorem protect (c : Fin q) :
    W c+peak (W c) (fun _ : Tree 1 => True)≤2+peak 2 (fun _ : Tree q => True) := by
  obtain ⟨xs,good,out,len⟩ := (peakSpec 2 (fun T => ¬Pure c T)).1
  obtain ⟨ys,legal,covered,width⟩ := (peakSpec (W c) (Pure c)).1
  have start : 2+xs.length=W c := by unfold W; rw [len]
  have both := DecimalExchange.join good (start.symm ▸ legal) (by
    intro S hS T hT e; exact out _ hS (closed c S T e (covered _ hT)))
  have bound := (peakSpec 2 (fun _ : Tree q => True)).2 _ both (fun _ _ => trivial)
  rw [List.length_append,len,width,purePeak] at bound
  unfold W at *; omega

#print axioms funded
#print axioms doubled
#print axioms purePeak
#print axioms cheap
#print axioms protect
end FiniteFunding
