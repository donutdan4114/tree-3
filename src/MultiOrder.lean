import MultiWarmup
import ColourOrder

/-! Colour bookkeeping for the q-colour global theorem (Claude, independent track):
orientation of an arbitrary legal history so that the colour whose first pure tree
comes last is a designated colour `C`, the pure-colour peak, the bound on the number
of colours by the turn of that first pure tree, and the inclusion of the two-colour
funding game. -/
namespace MultiOrder
open TreeResearch StandardTree GlobalExchange

def Only (c : Fin q) (T : Tree q) := ∀ i, T.colour i=c

theorem ideal (C : Fin q) (T U : Tree q) (e : Nonempty (Embedding T U)) (m : Only C U) : Only C T := by
  obtain ⟨f⟩ := e
  exact fun i => (f.label i).symm.trans (m _)

theorem onlyUnique {T : Tree q} {a b : Fin q} (ha : Only a T) (hb : Only b T) : a=b :=
  (ha ⟨0,T.nonempty⟩).symm.trans (hb _)

/-! ### Colour transpositions -/
def swap (a b i : Fin q) : Fin q := if i=a then b else if i=b then a else i

theorem swapSwap (a b i : Fin q) : swap a b (swap a b i)=i := by
  unfold swap
  by_cases h1 : i=a
  · subst h1
    by_cases h2 : b=i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i=b
    · subst h2; simp [h1]
    · simp [h1,h2]

theorem swapInj {a b i j : Fin q} (h : swap a b i=swap a b j) : i=j := by
  rw [←swapSwap a b i,h,swapSwap]

theorem swapFirst (a b : Fin q) : swap a b a=b := by simp [swap]
theorem swapSecond (a b : Fin q) : swap a b b=a := by
  unfold swap; by_cases h : b=a
  · subst h; simp
  · simp [h]

def paint (a b : Fin q) (T : Tree q) := OpeningEquivalence.labels T (fun i => swap a b (T.colour i))

theorem paintLegal {t} (a b : Fin q) {xs : List (Tree q)} (good : TreeLegal t xs) :
    TreeLegal t (xs.map (paint a b)) :=
  TreeResearch.transfer (paint a b) (fun ⟨f⟩ => ⟨⟨f.f,f.inj,fun x => swapInj (f.label x),f.infimum⟩⟩)
    (fun _ => Nat.le_refl _) good

theorem paintOnly (a b c : Fin q) (T : Tree q) : Only (swap a b c) (paint a b T) ↔ Only c T := by
  constructor
  · intro h i; exact swapInj (h i)
  · intro h i; change swap a b (T.colour i)=_; rw [h i]

/-! ### Orientation -/
def Complete (l : List (Tree q)) := ∀ k, ∃ p∈l, Only k p

theorem firstHit {α : Type} (Q : List α → Prop) (acc xs : List α) (h0 : ¬Q acc) (h1 : Q (acc++xs)) :
    ∃ pre y rest, xs=pre++y::rest ∧ ¬Q (acc++pre) ∧ Q (acc++pre++[y]) := by
  classical
  induction xs generalizing acc with
  | nil => simp at h1; exact (h0 h1).elim
  | cons x xs ih =>
    by_cases hx : Q (acc++[x])
    · exact ⟨[],x,xs,rfl,by simpa using h0,by simpa using hx⟩
    · obtain ⟨pre,y,rest,e,a,b⟩ := ih (acc++[x]) hx (by simpa using h1)
      exact ⟨x::pre,y,rest,by simp [e],by simpa using a,by simpa using b⟩

theorem orientation {t} (C : Fin q) (xs : List (Tree q)) (good : TreeLegal t xs) :
    ∃ ys, TreeLegal t ys ∧ ys.length=xs.length ∧
      (Permit (fun T => ¬Only C T) ys ∨ ∃ pre y rest, ys=pre++y::rest ∧
        Permit (fun T => ¬Only C T) pre ∧ (∀ k, k≠C → ∃ p∈pre, Only k p) ∧ Only C y) := by
  classical
  by_cases hc : Complete xs
  · have empty : ¬Complete ([] : List (Tree q)) := fun h => by obtain ⟨p,hp,_⟩ := h C; simp at hp
    obtain ⟨pre,y,rest,rfl,np,cp⟩ := firstHit Complete [] xs empty (by simpa using hc)
    simp only [List.nil_append] at np cp
    obtain ⟨k,hk⟩ := Classical.not_forall.mp np
    have pureIn (k' : Fin q) : ∃ p, (p∈pre ∨ p=y) ∧ Only k' p := by
      obtain ⟨p,hp,h⟩ := cp k'
      exact ⟨p,by simpa using hp,h⟩
    have yk : Only k y := by
      obtain ⟨p,hp|rfl,h⟩ := pureIn k
      · exact (hk ⟨p,hp,h⟩).elim
      · exact h
    have others (k' : Fin q) (ne : k'≠k) : ∃ p∈pre, Only k' p := by
      obtain ⟨p,hp|rfl,h⟩ := pureIn k'
      · exact ⟨p,hp,h⟩
      · exact (ne (onlyUnique h yk)).elim
    let f := paint k C
    refine ⟨(pre++y::rest).map f,paintLegal k C good,by simp,Or.inr ⟨pre.map f,f y,rest.map f,by simp,?_,?_,?_⟩⟩
    · intro T hT
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hT
      intro h
      rw [←swapFirst k C] at h
      exact hk ⟨S,hS,(paintOnly k C k S).mp h⟩
    · intro k' ne
      have cne : swap k C k'≠k := by
        intro e
        have : swap k C k'=swap k C C := e.trans (by
          unfold swap; by_cases h : C=k
          · subst h; simp
          · simp [h])
        exact ne (swapInj this)
      obtain ⟨p,hp,h⟩ := others _ cne
      refine ⟨f p,List.mem_map_of_mem hp,?_⟩
      have := (paintOnly k C (swap k C k') p).mpr h
      rwa [swapSwap] at this
    · rw [←swapFirst k C]; exact (paintOnly k C k y).mpr yk
  · obtain ⟨k,hk⟩ := Classical.not_forall.mp hc
    let f := paint k C
    refine ⟨xs.map f,paintLegal k C good,by simp,Or.inl ?_⟩
    intro T hT
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hT
    intro h
    rw [←swapFirst k C] at h
    exact hk ⟨S,hS,(paintOnly k C k S).mp h⟩

/-! ### Pure trees of one colour are one-colour trees -/
def mono (C : Fin q) (T : Tree 1) : Tree q := OpeningEquivalence.labels T (fun _ => C)
def flat (T : Tree q) : Tree 1 := OpeningEquivalence.labels T (fun _ => 0)

theorem monoOrder (C : Fin q) (S T : Tree 1) :
    Nonempty (Embedding (mono C S) (mono C T)) ↔ Nonempty (Embedding S T) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.f,e.inj,fun x => Fin.ext (by have := (T.colour (e.f x)).isLt; have := (S.colour x).isLt; omega),e.infimum⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.f,e.inj,fun _ => rfl,e.infimum⟩⟩

theorem flatOrder {C : Fin q} {S T : Tree q} (hS : Only C S) (hT : Only C T)
    (e : Nonempty (Embedding (flat S) (flat T))) : Nonempty (Embedding S T) := by
  obtain ⟨e⟩ := e
  exact ⟨⟨e.f,e.inj,fun x => (hT (e.f x)).trans (hS x).symm,e.infimum⟩⟩

theorem transferOn {q r t : Nat} (P : Tree q → Prop) (f : Tree q → Tree r)
    (refl : ∀ x y, P x → P y → Nonempty (Embedding (f x) (f y)) → Nonempty (Embedding x y))
    (w : ∀ x, (f x).n≤x.n) {xs : List (Tree q)} (hP : ∀ x∈xs, P x) (h : TreeLegal t xs) :
    TreeLegal t (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨fits,bad,tail⟩ := h
    refine ⟨Nat.le_trans (w a) fits,?_,ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)) tail⟩
    intro y hy e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact bad z hz (refl a z (hP a (by simp)) (hP z (List.mem_cons_of_mem _ hz)) e)

theorem purePeak (C : Fin q) (t : Nat) :
    peak t (Inside (fun _ : Tree q => True) (Only C))=peak t (fun _ : Tree 1 => True) := by
  obtain ⟨⟨xs,legal,pr,len⟩,bound⟩ := peakSpec t (Inside (fun _ : Tree q => True) (Only C))
  obtain ⟨⟨ys,ok,_,size⟩,cap⟩ := peakSpec t (fun _ : Tree 1 => True)
  apply Nat.le_antisymm
  · have v := transferOn (Only C) flat (fun _ _ a b e => flatOrder a b e) (fun _ => Nat.le_refl _)
      (fun x hx => (pr x hx).2) legal
    have lim := cap _ v (fun _ _ => trivial)
    simp only [List.length_map] at lim; omega
  · have v : TreeLegal t (ys.map (mono C)) :=
      TreeResearch.transfer (mono C) (fun e => (monoOrder C _ _).mp e) (fun _ => Nat.le_refl _) ok
    have lim := bound _ v (fun T ht => by
      obtain ⟨S,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨trivial,fun _ => rfl⟩)
    simp only [List.length_map] at lim; omega

theorem outside (C : Fin q) : Outside (fun _ : Tree q => True) (Only C)=(fun T => ¬Only C T) := by
  funext T; apply propext; exact ⟨And.right,fun h => ⟨trivial,h⟩⟩

/-! ### Number of colours -/
theorem colourCount {r : Nat} (C : Fin (r+2)) (pre : List (Tree (r+2)))
    (h : ∀ k, k≠C → ∃ p∈pre, Only k p) : r+1≤pre.length := by
  classical
  have pick (i : Fin (r+1)) : ∃ p∈pre, Only (DeleteIndex.skip C i) p := h _ (DeleteIndex.miss C i)
  let p (i : Fin (r+1)) := (pick i).choose
  have pm (i : Fin (r+1)) : p i∈pre := (pick i).choose_spec.1
  have po (i : Fin (r+1)) : Only (DeleteIndex.skip C i) (p i) := (pick i).choose_spec.2
  let g (i : Fin (r+1)) : Fin pre.length := (List.get_of_mem (pm i)).choose
  have gs (i : Fin (r+1)) : pre.get (g i)=p i := (List.get_of_mem (pm i)).choose_spec
  apply NativeChildren.finiteInjection g
  intro i j e
  have same : p i=p j := (gs i).symm.trans ((congrArg pre.get e).trans (gs j))
  have c := onlyUnique (po i) (same ▸ po j)
  exact DeleteIndex.skipInj C c

/-! ### Inclusion of the two-colour funding game -/
def designated (r : Nat) : Fin (r+2) := ⟨1,by omega⟩
def lift (r : Nat) (T : Tree 2) : Tree (r+2) :=
  OpeningEquivalence.labels T (fun i => ⟨(T.colour i).val,by have := (T.colour i).isLt; omega⟩)

noncomputable def W (r : Nat) := 2+peak 2 (fun T : Tree (r+2) => ¬Only (designated r) T)

theorem liftLegal {t} (r : Nat) {xs : List (Tree 2)} (good : TreeLegal t xs) :
    TreeLegal t (xs.map (lift r)) :=
  TreeResearch.transfer (lift r) (fun ⟨f⟩ => ⟨⟨f.f,f.inj,fun x => Fin.ext (by have h := congrArg Fin.val (f.label x); exact h),f.infimum⟩⟩)
    (fun _ => Nat.le_refl _) good

theorem funded (r : Nat) : FundingTail.W≤W r := by
  obtain ⟨⟨xs,legal,all,len⟩,_⟩ := peakSpec 2 FundingTail.hasB
  have v := liftLegal r legal
  have lim := (peakSpec 2 (fun T : Tree (r+2) => ¬Only (designated r) T)).2 _ v (by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hT
    obtain ⟨i,hi⟩ := all S hS
    intro h
    have := congrArg Fin.val (h i)
    change (S.colour i).val=1 at this
    rw [hi] at this
    exact absurd this (by decide))
  simp only [List.length_map] at lim
  unfold FundingTail.W W; omega

theorem large (r : Nat) : CombReplay.tower 250+3≤W r :=
  Nat.le_trans Funding.funded (funded r)

/-- Lower bound: an optimal prefix avoiding pure `C` trees, then any one-colour game in colour `C`. -/
theorem protect (r : Nat) : W r+peak (W r) (fun _ : Tree 1 => True)≤StandardTree.TREE (r+3)+1 := by
  obtain ⟨⟨pre,good,all,len⟩,_⟩ := peakSpec 2 (fun T : Tree (r+2) => ¬Only (designated r) T)
  obtain ⟨⟨ys,play,_,cert⟩,_⟩ := peakSpec (W r) (fun _ : Tree 1 => True)
  let tail := ys.map (mono (designated r))
  have legal : TreeLegal (W r) tail := TreeResearch.transfer (mono (designated r))
    (fun e => (monoOrder (designated r) _ _).mp e) (fun _ => Nat.le_refl _) play
  have post : TreeLegal (2+pre.length) tail := by simpa [W,len] using legal
  have both := DecimalExchange.join good post (by
    intro S hs U hu
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hu
    rintro ⟨e⟩
    exact all S hs (fun j => (e.label j).symm))
  have count := (peakSpec 2 (fun _ : Tree (r+2) => True)).2 _ both (fun _ _ => trivial)
  rw [OpeningEquivalence.exactOpening (r+2)]
  simp only [List.length_append,tail,List.length_map,len,cert] at count
  unfold W at *; omega

#print axioms orientation
#print axioms purePeak
#print axioms colourCount
#print axioms funded
#print axioms protect
end MultiOrder
