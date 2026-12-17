import TreeThree.Layers

/-!
Exact play lengths for a fixed number of forks, conditional on the tuple bound.
At the highest initially affordable fork count all surviving combs have that
same fork count, so the same formula settles the top layer.
-/

namespace TreeThree.Fixed
open TreeResearch CombLevels StandardTree GlobalExchange
open CombReplay (fits)

def layer (m : Nat) (T : TreeResearch.Tree 1) :=
  ∃ w, CombLevels.Represents T w ∧ CombLevels.forks w = m

def atLeast (m : Nat) (T : TreeResearch.Tree 1) :=
  ∃ w, CombLevels.Represents T w ∧ m ≤ CombLevels.forks w

abbrev Sharp := ∀ (m n : Nat) (xs : List (List Nat)),
  (∀ x ∈ xs, x.length = m) → TreeResearch.Legal CombReplay.fits List.sum (n+1) xs →
  n+1+xs.length ≤ TreeThree.Bound.ack (m+1) n

private theorem overhead {T : Tree 1} {x : Word} (rep : Represents T x) :
    T.n = (coords x).sum + (2*forks x+1) := by
  rw [rep.1,weight,coords,List.sum_cons]
  omega

private theorem decode {m t : Nat} {xs : List (Tree 1)}
    (ok : TreeLegal (t+(2*m+1)) xs) (permit : Permit (layer m) xs) :
    ∃ vs : List (List Nat), Legal fits List.sum t vs ∧ vs.length = xs.length ∧
      (∀ v ∈ vs, v.length = m+1) ∧
      ∀ v ∈ vs, ∃ Y ∈ xs, ∃ y, Represents Y y ∧ forks y = m ∧ v = coords y := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp,by simp⟩
  | cons T xs ih =>
    obtain ⟨size,bad,tail⟩ := ok
    obtain ⟨x,rep,fx⟩ := permit T (by simp)
    rw [show t+(2*m+1)+1=t+1+(2*m+1) by omega] at tail
    obtain ⟨vs,play,len,dim,real⟩ := ih tail (fun Y hy => permit Y (List.mem_cons_of_mem _ hy))
    refine ⟨coords x :: vs,⟨?_,?_,play⟩,by simp [len],?_,?_⟩
    · rw [overhead rep,fx] at size
      omega
    · intro v hv cmp
      obtain ⟨Y,hy,y,ry,fy,rfl⟩ := real v hv
      exact bad Y hy (FinalLines.comp rep.2.1
        (FinalLines.comp ((coordOrder (fx.trans fy.symm)).mpr cmp) ry.2.2))
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact congrArg Nat.succ fx
      · exact dim v hv
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact ⟨T,by simp,x,rep,fx,rfl⟩
      · obtain ⟨Y,hy,ry⟩ := real v hv
        exact ⟨Y,List.mem_cons_of_mem _ hy,ry⟩

private theorem zeroFits {x y : List Nat} (len : x.length = y.length) (sum : x.sum = 0) :
    fits x y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => trivial
    | cons => simp at len
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.sum_cons] at sum
      exact ⟨by omega,ih len (by omega)⟩

private theorem zeroBudget {m : Nat} {vs : List (List Nat)}
    (dim : ∀ v ∈ vs, v.length = m) (ok : Legal fits List.sum 0 vs) :
    vs.length ≤ 1 := by
  match vs with
  | [] | [_] => simp
  | x::y::ys =>
    obtain ⟨cap,bad,_⟩ := ok
    exact (bad y (by simp) (zeroFits ((dim x (by simp)).trans (dim y (by simp)).symm)
      (by omega))).elim

theorem fixedUpper (sharp : Sharp) {m t : Nat} {xs : List (Tree 1)}
    (ok : TreeLegal t xs) (permit : Permit (layer m) xs) :
    t + xs.length ≤ Layers.step m t := by
  unfold Layers.step
  split
  · cases xs with
    | nil => exact Nat.le_refl _
    | cons T xs =>
      obtain ⟨w,rep,fw⟩ := permit T (by simp)
      have cap := ok.1
      rw [overhead rep,fw] at cap
      omega
  split
  · have eq : t = 0+(2*m+1) := by omega
    rw [eq] at ok
    obtain ⟨vs,h,len,dim,_⟩ := decode ok permit
    have := zeroBudget dim h
    omega
  · have eq : t = t-(2*m+2)+1+(2*m+1) := by omega
    rw [eq] at ok
    obtain ⟨vs,h,len,dim,_⟩ := decode ok permit
    have H := sharp (m+1) (t-(2*m+2)) vs dim h
    change t-(2*m+2)+1+vs.length ≤ Bound.ack (m+2) (t-(2*m+2)) at H
    omega

theorem exactLayer (sharp : Sharp) (m t : Nat) :
    t + GlobalExchange.peak t (TreeThree.Fixed.layer m) = TreeThree.Layers.step m t := by
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,perm,len⟩ := (peakSpec t (layer m)).1
    rw [←len]
    exact fixedUpper sharp ok perm
  · obtain ⟨xs,good,dim,len⟩ := Layers.layer m t
    have lim := (peakSpec t (layer m)).2 _ good (by
      intro T ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact ⟨x,canonical _,dim x hx⟩)
    rw [List.length_map] at lim
    omega

private theorem suffixLength (xs : List Nat) :
    (CombReplay.suffix xs).length = xs.sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [CombReplay.suffix,CombReplay.ones,List.length_cons,List.length_append,
      List.length_replicate,List.sum_cons,ih]
    omega

private theorem spineLength {T : Tree 1} {s : Word} (rep : Represents T s) :
    (numeric s).length + forks s + 1 = T.n := by
  rw [rep.1,weight,numeric,CombReplay.word,CombReplay.ones,List.length_append,
    List.length_replicate,suffixLength,forks]
  omega

private theorem enoughForks {u v : List Nat} (cap : ∀ a ∈ u, a ≤ 2)
    (h : u.length ≤ CombReplay.tall v) : CombFrontier.greedy u v = true := by
  induction v generalizing u with
  | nil =>
    cases u <;> simp_all [CombFrontier.greedy,CombReplay.tall]
  | cons b v ih =>
    cases u with
    | nil => rfl
    | cons a u =>
      rw [CombFrontier.greedy]
      simp only [CombReplay.tall,List.length_cons] at h
      have first := cap a (by simp)
      split
      · apply ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
        split at h <;> omega
      · apply ih cap
        rw [List.length_cons]
        split at h <;> omega

/-- A comb with as many forks as the source's spine length admits it. -/
theorem spineEmbeds {T U : Tree 1} {s w : Word}
    (a : Represents T s) (b : Represents U w) (h : (numeric s).length ≤ forks w) :
    Nonempty (Embedding T U) := by
  apply FinalLines.comp a.2.1
  refine FinalLines.comp ((native s w).mpr ?_) b.2.2
  rw [← CombFrontier.greedy_exact]
  apply enoughForks
  · have eq : numeric s = (letters s).map NativeComb.arity := (ChartCore.spineWord ..).symm
    rw [eq]
    intro n hn
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hn
    cases v <;> decide
  · simpa only [numeric,CombReplay.word,CombReplay.tallOnes,CombReplay.tallSuffix,
      forks] using h

/-- At the largest initially affordable fork count, a legal play in the
upper interval can never use any larger count. -/
theorem topCollapse {t : Nat} {xs : List (Tree 1)} (ok : TreeLegal t xs)
    (perm : Permit (atLeast (Layers.top t)) xs) :
    Permit (layer (Layers.top t)) xs := by
  cases xs with
  | nil => intro T h; contradiction
  | cons T xs =>
    obtain ⟨s,a,hs⟩ := perm T (by simp)
    have size := overhead a
    have cap := ok.1
    have first : forks s = Layers.top t := by
      unfold Layers.top at *
      omega
    intro U hu
    rcases List.mem_cons.mp hu with rfl|mem
    · exact ⟨s,a,first⟩
    · obtain ⟨w,b,hw⟩ := perm U (List.mem_cons_of_mem _ mem)
      refine ⟨w,b,?_⟩
      have no : ¬ (numeric s).length ≤ forks w :=
        fun h => ok.2.1 U mem (spineEmbeds a b h)
      have len := spineLength a
      unfold Layers.top at *
      omega

theorem topPeak (t : Nat) :
    peak t (atLeast (Layers.top t)) = peak t (layer (Layers.top t)) := by
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,perm,len⟩ := (peakSpec t (atLeast (Layers.top t))).1
    rw [←len]
    exact (peakSpec t (layer (Layers.top t))).2 _ ok (topCollapse ok perm)
  · obtain ⟨xs,ok,perm,len⟩ := (peakSpec t (layer (Layers.top t))).1
    rw [←len]
    apply (peakSpec t (atLeast (Layers.top t))).2 _ ok
    intro T h
    obtain ⟨s,rep,eq⟩ := perm T h
    exact ⟨s,rep,eq.ge⟩

theorem exactTop (sharp : Sharp) (t : Nat) :
    t + peak t (atLeast (Layers.top t)) = Layers.step (Layers.top t) t := by
  rw [topPeak,exactLayer sharp]

/-- The down-closure is needed only to apply GlobalExchange.factor,
whose ideal condition quantifies over trees outside the game as well. -/
def downLayer (m : Nat) (T : Tree 1) :=
  ∃ Y : Tree 1, layer m Y ∧ Nonempty (Embedding T Y)

theorem ideal (m : Nat) (X Y : Tree 1)
    (e : Nonempty (Embedding X Y)) (h : downLayer m Y) : downLayer m X := by
  obtain ⟨Z,mem,rel⟩ := h
  exact ⟨Z,mem,FinalLines.comp e rel⟩

theorem downBound {m : Nat} {X : Tree 1} {w : Word}
    (a : Represents X w) (small : downLayer m X) : forks w ≤ m := by
  obtain ⟨Y,⟨v,b,fv⟩,e⟩ := small
  rw [← fv]
  exact forkMono (FinalLines.comp a.2.2 (FinalLines.comp e b.2.1))

theorem inDown {m : Nat} {X : Tree 1} (mem : layer m X) : downLayer m X :=
  ⟨X,mem,⟨NativeEndgame.idEmb _⟩⟩

theorem outsideEq (m : Nat) :
    Outside (atLeast m) (downLayer m) = atLeast (m+1) := by
  funext X
  apply propext
  constructor
  · rintro ⟨⟨w,a,hw⟩,no⟩
    refine ⟨w,a,?_⟩
    have ne : forks w ≠ m := fun h => no (inDown ⟨w,a,h⟩)
    omega
  · rintro ⟨w,a,hw⟩
    refine ⟨⟨w,a,by omega⟩,fun h => ?_⟩
    have := downBound a h
    omega

theorem insideEq (m : Nat) :
    Inside (atLeast m) (downLayer m) = layer m := by
  funext X
  apply propext
  constructor
  · rintro ⟨⟨w,a,hw⟩,small⟩
    exact ⟨w,a,Nat.le_antisymm (downBound a small) hw⟩
  · intro mem
    refine ⟨?_,inDown mem⟩
    obtain ⟨w,a,eq⟩ := mem
    exact ⟨w,a,eq.ge⟩

/-- In an optimum, after the first m-fork term, are all subsequent
higher-fork terms small enough to move just before that first term? -/
def CanPostpone (t m : Nat) := Affordable t (atLeast m) (downLayer m)

theorem recurrence (sharp : Sharp) {t m : Nat} (post : CanPostpone t m) :
    t + peak t (atLeast m) = Layers.step m (t + peak t (atLeast (m+1))) := by
  have eq := GlobalExchange.factor (atLeast m) (downLayer m) (ideal m) post
  rw [outsideEq,insideEq] at eq
  rw [eq,←Nat.add_assoc,exactLayer sharp]

private theorem descending (sharp : Sharp) {t : Nat}
    (post : ∀ m, 3 ≤ m → m < Layers.top t → CanPostpone t m)
    (count low : Nat) (hl : 3 ≤ low) (range : low+count = Layers.top t) :
    t + peak t (atLeast low) = Layers.run low (count+1) t := by
  induction count generalizing low with
  | zero =>
    have eq : low = Layers.top t := by omega
    subst low
    exact exactTop sharp t
  | succ count ih =>
    rw [recurrence sharp (post low hl (by omega)),
      ih (low+1) (by omega) (by omega)]
    rfl

/-- Conditional assembly of all layers. Only the interleaving estimates
and the general sharp tuple bound are hypotheses. -/
theorem endpoint_of_postponement (sharp : Sharp) (t : Nat) (large : 7 ≤ t)
    (post : ∀ m, 3 ≤ m → m < Layers.top t → CanPostpone t m) :
    t + peak t ThreeOrMore = Layers.endpoint t := by
  have top : 3 ≤ Layers.top t := by unfold Layers.top; omega
  unfold Layers.endpoint
  rw [show Layers.top t - 2 = Layers.top t - 3 + 1 by omega]
  exact descending sharp post (Layers.top t - 3) 3 (by omega) (by omega)

#print axioms exactLayer
#print axioms topPeak
#print axioms exactTop
#print axioms endpoint_of_postponement
end TreeThree.Fixed
