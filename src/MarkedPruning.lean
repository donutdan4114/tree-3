import ColourOpening
import DeleteIndex

namespace MarkedPruning
open TreeResearch StandardTree GlobalExchange DeleteIndex

def Contains (c : Fin q) (T : Tree q) := ∃ x, T.colour x=c

/-- A deepest vertex outside a meet-closed protected set can be removed. -/
private theorem cutVertex (T : Tree q) (keep : V T → Prop)
    (stable : ∀ x y, keep x → keep y → keep (T.meet x y))
    (other : ∃ x, ¬keep x) :
    ∃ r : V T, ¬keep r ∧ ∀ x y : V T, x≠r → y≠r → T.meet x y≠r := by
  obtain ⟨v,vm⟩ := other
  obtain ⟨_,⟨r,rm,rfl⟩,maxDepth⟩ := MinimalBad.minimum
    (P:=fun d => ∃ x : V T, ¬keep x ∧ T.n-depth T x=d) ⟨_,v,vm,rfl⟩
  refine ⟨r,rm,?_⟩
  intro x y xr yr eq
  have only (z : V T) (below : Anc T r z) (zr : z≠r) : keep z := by
    apply Classical.byContradiction; intro zm
    have := maxDepth _ ⟨z,zm,rfl⟩
    have := depthStrict below (Ne.symm zr)
    have := depthBound z
    omega
  exact rm (eq ▸ stable x y (only x (eq ▸ left x y) xr) (only y (eq ▸ right x y) yr))

private theorem removal {T : Tree q} (r : V T) (big : 1<T.n)
    (closed : ∀ x y : V T, x≠r → y≠r → T.meet x y≠r) :
    ∃ U : Tree q, U.n+1=T.n ∧ ∃ e : Embedding U T, ∀ x, x≠r → ∃ i, e.f i=x := by
  let f := skip r
  let inf (a b : Fin (T.n-1)) := undo r (T.meet (f a) (f b)) (closed _ _ (miss r _) (miss r _))
  have law (a b) : f (inf a b)=T.meet (f a) (f b) := back ..
  let U : Tree q := {
    n := T.n-1, nonempty := by omega
    colour := T.colour ∘ f, meet := inf
    idem := fun a => skipInj r ((law a a).trans (T.idem _))
    comm := fun a b => skipInj r ((law a b).trans ((T.comm _ _).trans (law b a).symm))
    assoc := by intro a b c; apply skipInj r; change f _=f _; simp only [law,T.assoc]
    ancestorsLinear := by
      intro a b c ac bc
      have h := T.ancestorsLinear (f a) (f b) (f c)
        ((law a c).symm.trans (congrArg f ac)) ((law b c).symm.trans (congrArg f bc))
      exact h.elim (fun e => Or.inl (skipInj r ((law a b).trans e)))
        (fun e => Or.inr (skipInj r ((law b a).trans e))) }
  exact ⟨U,by change T.n-1+1=T.n; omega,⟨f,skipInj r,fun _ => rfl,law⟩,
    fun x ne => ⟨undo r x ne,back ..⟩⟩

private theorem finiteInj {n m : Nat} (f : Fin n → Fin m) (inj : ∀ {x y}, f x=f y → x=y) : n≤m := by
  apply Nat.le_of_not_gt; intro small
  let v (k : Nat) := if h : k<n then (f ⟨k,h⟩).val else 0
  obtain ⟨i,j,lt,bound,eq⟩ := MinimalBad.pigeon m v (fun k hk => by
    have h : k<n := by omega
    simpa only [v,dif_pos h] using (f ⟨k,h⟩).isLt)
  have ib : i<n := by omega
  have jb : j<n := by omega
  simp only [v,dif_pos ib,dif_pos jb] at eq
  exact Nat.ne_of_lt lt (congrArg Fin.val (inj (Fin.ext eq)))

/-- Preserve the entire image of the original pattern map, with an exact
factorisation of that map through a one-vertex-smaller native tree. -/
theorem factorStep {P T : Tree q} (e : Embedding P T) (smaller : P.n<T.n) :
    ∃ U : Tree q, U.n+1=T.n ∧ ∃ f : Embedding P U, ∃ g : Embedding U T,
      ∀ x, g.f (f.f x)=e.f x := by
  classical
  let keep (y : V T) := ∃ x, e.f x=y
  have other : ∃ y, ¬keep y := by
    apply Classical.byContradiction; intro no
    have onto (y : V T) : keep y := Classical.byContradiction (fun h => no ⟨y,h⟩)
    let inv (y : V T) := (onto y).choose
    have section_ (y) : e.f (inv y)=y := (onto y).choose_spec
    have := finiteInj inv (fun {x y} h => (section_ x).symm.trans ((congrArg e.f h).trans (section_ y)))
    omega
  obtain ⟨r,out,closed⟩ := cutVertex T keep (by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,e.infimum x y⟩) other
  have big := P.nonempty
  obtain ⟨U,size,g,cover⟩ := removal r (by omega) closed
  have find (x : V P) := cover (e.f x) (fun h => out ⟨x,h⟩)
  let h (x : V P) := (find x).choose
  have sec (x) : g.f (h x)=e.f x := (find x).choose_spec
  refine ⟨U,size,⟨h,fun {x y} eq => e.inj ((sec x).symm.trans ((congrArg g.f eq).trans (sec y))),?_,?_⟩,g,sec⟩
  · intro x; rw [←g.label,sec,e.label]
  · intro x y; apply g.inj; rw [sec,g.infimum,sec,sec,e.infimum]

theorem shrink {T : Tree q} (m : V T) (big : 1<T.n) :
    ∃ U : Tree q, U.n+1=T.n ∧ Contains (T.colour m) U ∧ Nonempty (Embedding U T) := by
  obtain ⟨e⟩ := (ColourOpening.hit (T.colour m) T).mpr ⟨m,rfl⟩
  obtain ⟨U,size,f,g,_⟩ := factorStep e big
  exact ⟨U,size,(ColourOpening.hit _ U).mp ⟨f⟩,⟨g⟩⟩

private def self (T : Tree q) : Embedding T T := ⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩

private theorem sizeMono {S T : Tree q} (e : Embedding S T) : S.n≤T.n := finiteInj e.f e.inj

/-- Native interpolation at every intermediate cardinality, retaining exactly
the designated embedding even when its root lies below the target root. -/
theorem interpolate {P T : Tree q} (e : Embedding P T) {k : Nat} (lo : P.n≤k) (hi : k≤T.n) :
    ∃ U : Tree q, U.n=k ∧ ∃ f : Embedding P U, ∃ g : Embedding U T,
      ∀ x, g.f (f.f x)=e.f x := by
  suffices go : ∀ d (S : Tree q) (h : Embedding P S), S.n=d → k≤d →
      ∃ U : Tree q, U.n=k ∧ ∃ f : Embedding P U, ∃ g : Embedding U S,
        ∀ x, g.f (f.f x)=h.f x from go T.n T e rfl hi
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro S h sd fits
    by_cases eq : k=S.n
    · exact ⟨S,eq.symm,h,self S,fun _ => rfl⟩
    obtain ⟨V,size,f,g,sec⟩ := factorStep h (by omega)
    obtain ⟨U,len,a,b,ab⟩ := ih V.n (by omega) V f rfl (by omega)
    exact ⟨U,len,a,g.comp b,fun x => (congrArg g.f (ab x)).trans (sec x)⟩

/-- All sizes from P.n to j inclusive are playable in descending order. -/
theorem reserve {P T : Tree q} (e : Embedding P T) (j : Nat) (lo : P.n≤j) (hi : j≤T.n) :
    ∃ xs : List (Tree q), TreeLegal j xs ∧ xs.length+P.n=j+1 ∧
      ∀ x∈xs, x.n≤j ∧ Nonempty (Embedding P x) ∧ Nonempty (Embedding x T) := by
  induction j generalizing T with
  | zero => have := P.nonempty; omega
  | succ j ih =>
    obtain ⟨U,size,f,g,_⟩ := interpolate e lo hi
    by_cases eq : P.n=j+1
    · exact ⟨[U],⟨Nat.le_of_eq size,by simp,trivial⟩,by simp; omega,by
        intro x hx; obtain rfl := List.mem_singleton.mp hx
        exact ⟨Nat.le_of_eq size,⟨f⟩,⟨g⟩⟩⟩
    obtain ⟨ys,play,len,all⟩ := ih f (by omega) (by omega)
    refine ⟨U::ys,⟨Nat.le_of_eq size,?_,relax play (by omega)⟩,by simp; omega,?_⟩
    · intro x hx ⟨map⟩
      have := sizeMono map; have := (all x hx).1; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|inside
      · exact ⟨Nat.le_of_eq size,⟨f⟩,⟨g⟩⟩
      · obtain ⟨bound,cm,⟨a⟩⟩ := all x inside
        exact ⟨by omega,cm,⟨g.comp a⟩⟩

theorem descending {T : Tree q} {c : Fin q} (mark : Contains c T) (j : Nat) (fit : j≤T.n) :
    ∃ xs : List (Tree q), TreeLegal j xs ∧ xs.length=j ∧
      ∀ x∈xs, x.n≤j ∧ Contains c x ∧ Nonempty (Embedding x T) := by
  cases j with
  | zero => exact ⟨[],trivial,rfl,by simp⟩
  | succ j =>
    obtain ⟨e⟩ := (ColourOpening.hit _ _).mpr mark
    obtain ⟨xs,play,len,all⟩ := reserve e (j+1) (by change 1≤j+1; omega) fit
    change xs.length+1=j+1+1 at len
    refine ⟨xs,play,by omega,?_⟩
    intro x hx
    obtain ⟨bound,h,sub⟩ := all x hx
    exact ⟨bound,(ColourOpening.hit _ _).mp h,sub⟩

/-- Arbitrary native history, arbitrary forbidden initial ideal, exact absolute
clock. Every newly appended tree contains the required colour and survives
every prefix term, as witnessed by embedding into the oversized survivor. -/
theorem doubleClock {q t : Nat} (A : Tree q → Prop) (c : Fin q)
    (closed : ∀ x y, Nonempty (Embedding x y) → A y → A x)
    {pre : List (Tree q)} (valid : TreeLegal t pre) (allowed : Permit (fun x => A x ∧ Contains c x) pre)
    {T : Tree q} (avail : A T) (mark : Contains c T)
    (survives : ∀ x∈pre, ¬Nonempty (Embedding x T)) (big : t+pre.length≤T.n) :
    2*(t+pre.length) ≤ t+peak t (fun x => A x ∧ Contains c x) := by
  obtain ⟨xs,play,len,all⟩ := descending mark _ big
  have ok := DecimalExchange.join valid play (by
    intro x hx y hy; rintro ⟨g⟩; obtain ⟨f⟩ := (all y hy).2.2
    exact survives x hx ⟨f.comp g⟩)
  have bound := (peakSpec t (fun x => A x ∧ Contains c x)).2 (pre++xs) ok (by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact allowed x a
    · exact ⟨closed _ _ (all x b).2.2 avail,(all x b).2.1⟩)
  simp only [List.length_append,len] at bound
  omega

#print axioms interpolate
#print axioms reserve
#print axioms shrink
#print axioms doubleClock
end MarkedPruning
