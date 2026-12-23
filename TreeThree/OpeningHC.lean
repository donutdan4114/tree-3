import TreeThree.OpeningMark

/-! Four initial pairs reduce to C by distinguishing one zero. In each
case the original colours are determined by ancestry relative to the mark.
The last case includes H, even when the source has no ones. -/
namespace TreeThree.OpeningHC
open TreeResearch GlobalExchange Small Pairs Opening OpeningMark
open MultiOrder (W)

theorem ancestorColour {T : Bi} {x y : V T} {a b : Bit}
    (no : ¬ E (edge b a) T) (ne : a ≠ b)
    (h : T.colour y = a) (le : T.meet x y = x) : T.colour x = a := by
  by_contra bad
  have opp : T.colour x = b := by
    rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
      rcases bit (T.colour x) with k|k <;> simp_all
  exact no (edge_iff.mpr ⟨x,y,opp,h,le,fun e => bad (e ▸ h)⟩)

theorem across {T : Bi} {x y : V T} {a b : Bit}
    (no : ¬ E (edge b a) T) (ne : a ≠ b)
    (fanNo : (¬ E (fan a a b) T) ∨ (¬ E (fan a b a) T))
    (hx : T.colour x = a) (hy : T.colour y = b) : Above T x y := by
  have hm := ancestorColour no ne hx (meetLeft T x y)
  have ny : T.meet x y ≠ y := fun e => ne (hm.symm.trans ((congrArg _ e).trans hy))
  refine ⟨?_,fun e => ne (hx.symm.trans ((congrArg _ e).trans hy))⟩
  by_contra nx
  rcases fanNo with h|h
  · exact h (forkAt hm hx hy nx ny)
  rw [T.comm] at hm nx ny
  exact h (forkAt hm hy hx ny nx)

/-- In H, all ones are exactly the strict descendants of a maximal zero. -/
theorem hToC : score hit H ≤ score hit C := by
  apply byMark 1 (fun T m x => Above T m x)
  · rintro T ⟨has,edgeNo,fanNo⟩
    obtain ⟨m,hm,last⟩ := lastZero has
    refine ⟨m,fun x => ⟨?_,?_⟩⟩
    · exact across edgeNo (by decide) (.inl fanNo) hm
    · intro above
      exact (bit _).resolve_left (fun h => last x h above)
  · intro S T m n e x
    exact (show Above T n (e.f x) ↔ Above S m x by
      have h := above_iff e m x
      rw [matched e] at h
      exact h)

/-- Avoiding 01 and the mixed fork at a one forces every one to be
strictly above any minimal zero. -/
theorem mixedToC :
    score hit (edge 0 1,fan 1 0 1) ≤ score hit C := by
  apply byMark 1 (fun T m x => Above T x m)
  · rintro T ⟨has,edgeNo,fanNo⟩
    obtain ⟨m,hm,first⟩ := firstZero has
    refine ⟨m,fun x => ⟨fun hx => across edgeNo (by decide) (.inr fanNo) hx hm,?_⟩⟩
    intro above
    exact (bit _).resolve_left (fun h => first x h above)
  · intro S T m n e x
    have h := above_iff e x m
    rw [matched e] at h
    exact h

/-- Avoiding 01 and a pair of zeros with meet one makes the zeros
an entire rooted subtree. -/
theorem subtreeToC :
    score hit (edge 0 1,fan 1 0 0) ≤ score hit C := by
  apply byMark 0 (fun T m x => T.meet m x = m)
  · rintro T ⟨has,edgeNo,fanNo⟩
    obtain ⟨m,hm,first⟩ := firstZero has
    refine ⟨m,fun x => ⟨?_,?_⟩⟩
    · intro hx
      by_contra left
      rcases bit (T.colour (T.meet m x)) with zero|one
      · exact first _ zero ⟨meetLeft ..,left⟩
      have right : T.meet m x ≠ x := by
        intro eq
        rw [eq,hx] at one
        contradiction
      exact fanNo (forkAt one hm hx left right)
    · intro h
      apply (bit _).resolve_right
      intro hx
      have ne : m ≠ x := by rintro rfl; rw [hm] at hx; contradiction
      exact edgeNo (edge_iff.mpr ⟨m,x,hm,hx,h,ne⟩)
  · intro S T m n e x
    have h := meet_iff e m x
    rw [matched e] at h
    exact h

/-- Avoiding 10 and a zero fork makes the zeros exactly the weak
ancestors of one maximal zero. -/
theorem chainToC :
    score hit (edge 1 0,fan 0 0 0) ≤ score hit C := by
  apply byMark 0 (fun T m x => T.meet x m = x)
  · rintro T ⟨has,edgeNo,fanNo⟩
    obtain ⟨m,hm,last⟩ := lastZero has
    refine ⟨m,fun x => ⟨?_,ancestorColour edgeNo (by decide) hm⟩⟩
    intro hx
    by_contra left
    have right : T.meet x m ≠ m := by
      intro eq
      apply last x hx
      exact ⟨(T.comm m x).trans eq,fun h => left (eq.trans h)⟩
    have col := ancestorColour edgeNo (by decide) hx (meetLeft T x m)
    exact fanNo (forkAt col hx hm left right)
  · intro S T m n e x
    have h := meet_iff e x m
    rw [matched e] at h
    exact h

#print axioms hToC
#print axioms mixedToC
#print axioms subtreeToC
#print axioms chainToC

open NativeAddresses (root above)
open MultiOrder (Only)

private theorem notAboveRoot {T : Bi} (x : V T) : ¬ Above T x (root T) := by
  rintro ⟨le,ne⟩
  exact ne (StandardTree.anti le (above T x))

private theorem rootZero {T : Bi} (has : hit T) (no : ¬ E (edge 1 0) T) :
    T.colour (root T) = 0 := by
  obtain ⟨x,hx⟩ := zeroExists has
  exact ancestorColour no (by decide) hx (above T x)

private theorem strictImage {S T : Bi} (f : V S → V T)
    (inj : ∀ {x y}, f x = f y → x = y)
    (inf : ∀ x y, f (S.meet x y) = T.meet (f x) (f y))
    {x y : V S} (lt : Above S x y) : Above T (f x) (f y) := by
  refine ⟨(inf x y).symm.trans (congrArg f lt.1),fun e => lt.2 (inj e)⟩

section Leaves
variable {a b : Bit} {S T : Bi}

def leavesPair (a b : Bit) : Pair := (edge a b, path b a a)

/-- A mixed tree avoiding ab and baa has at least one a and every a
is a leaf below the root. -/
private theorem leaves (ne : a ≠ b) (h : after hit (leavesPair a b) S) (mix : ¬Only 0 S) :
    (∃ x, S.colour x = a) ∧
    (∀ x, S.colour x = a → x ≠ root S ∧ ∀ y, ¬Above S x y) := by
  obtain ⟨x,hx⟩ := zeroExists h.1
  have one : ∃ y, S.colour y = 1 := by
    by_contra none
    exact mix (fun y => (bit _).resolve_right (fun hy => none ⟨y,hy⟩))
  have avail (c : Bit) : ∃ z, S.colour z = c := by
    rcases bit c with rfl|rfl
    · exact ⟨x,hx⟩
    exact one
  obtain ⟨z,hz⟩ := avail b
  have base := ancestorColour h.2.1 (Ne.symm ne) hz (above S z)
  refine ⟨avail a,?_⟩
  intro w hw
  have wn : w ≠ root S := by
    rintro rfl
    exact ne (hw.symm.trans base)
  refine ⟨wn,?_⟩
  intro v e
  have wa : S.colour v = a := by
    by_contra no
    have vb : S.colour v = b := by
      rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
        rcases bit (S.colour v) with k|k <;> simp_all
    exact h.2.1 (edge_iff.mpr ⟨w,v,hw,vb,e⟩)
  exact h.2.2 (path_iff.mpr ⟨root S,w,v,base,hw,wa,⟨above S w,Ne.symm wn⟩,e⟩)

noncomputable def tint (a : Bit) (S : Bi) : Bi := by
  classical
  exact { S with colour := fun x =>
    if (Only 0 S) then (if x = root S then 0 else 1)
    else (if S.colour x = a then 0 else 1) }

theorem pureTint (a : Bit) (h : Only 0 S) (x : V S) :
    (tint a S).colour x = 0 ↔ x = root S := by
  simp [tint,h]

theorem mixedTint (a : Bit) (h : ¬Only 0 S) (x : V S) :
    (tint a S).colour x = 0 ↔ S.colour x = a := by
  simp [tint,h]

theorem fitsB (ne : a ≠ b) (h : after hit (leavesPair a b) S) :
    after hit B (tint a S) := by
  by_cases pure : Only 0 S
  · have z := pureTint a pure
    refine ⟨fun all => ?_,?_,?_⟩
    · have one := all (root S)
      rw [(z _).mpr rfl] at one
      contradiction
    · intro e
      obtain ⟨x,y,hx,hy,lt⟩ := edge_iff.mp e
      exact lt.2 (((z x).mp hx).trans ((z y).mp hy).symm)
    · intro e
      obtain ⟨x,y,_,_,hy,_,lt,_⟩ := path_iff.mp e
      have eq : y = root S := (z y).mp hy
      have hxy : Above S x y := lt
      rw [eq] at hxy
      exact notAboveRoot _ hxy
  obtain ⟨⟨x,hx⟩,endAt⟩ := leaves ne h pure
  have z := mixedTint a pure
  refine ⟨fun all => ?_,?_,?_⟩
  · have one := all x
    rw [(z _).mpr hx] at one
    contradiction
  · intro e
    obtain ⟨u,v,hu,_,lt⟩ := edge_iff.mp e
    exact (endAt u ((z u).mp hu)).2 v lt
  · intro e
    obtain ⟨_,u,v,_,hu,_,_,lt⟩ := path_iff.mp e
    exact (endAt u ((z u).mp hu)).2 v lt

theorem unTint (ne : a ≠ b) (hs : after hit (leavesPair a b) S)
    (ht : after hit (leavesPair a b) T) (e : E (tint a S) (tint a T)) : E S T := by
  obtain ⟨f⟩ := e
  have mapped {x y : V S} := strictImage (S:=S) (T:=T) f.f f.inj f.infimum (x:=x) (y:=y)
  have zero (x : V S) : (tint a T).colour (f.f x) = 0 ↔ (tint a S).colour x = 0 := by
    rw [f.label]
  by_cases singleton : ∀ z : V S, root S = z
  · obtain ⟨w,hw⟩ := zeroExists hs.1
    obtain ⟨v,hv⟩ := zeroExists ht.1
    refine ⟨⟨fun _ => v,fun {x y} _ => (singleton x).symm.trans (singleton y),?_,fun _ _ => (T.idem v).symm⟩⟩
    intro x
    exact hv.trans (hw.symm.trans (congrArg S.colour ((singleton w).symm.trans (singleton x))))
  refine ⟨⟨f.f,f.inj,?_,f.infimum⟩⟩
  intro x
  by_cases ps : Only 0 S
  · by_cases pt : Only 0 T
    · exact (pt _).trans (ps _).symm
    have z := ((zero (root S)).mpr ((pureTint a ps _).mpr rfl))
    have col := (mixedTint _ pt _).mp z
    exact (singleton (fun y => Classical.byContradiction (fun bad =>
      ((leaves ne ht pt).2 _ col).2 _ (mapped (x:=root S) (y:=y) ⟨above S y,bad⟩)))).elim
  by_cases pt : Only 0 T
  · obtain ⟨⟨y,hy⟩,loc⟩ := leaves ne hs ps
    have z := (zero y).mpr ((mixedTint _ ps _).mpr hy)
    have eq := (pureTint _ pt _).mp z
    have lt := mapped (x:=root S) (y:=y) ⟨above S y, Ne.symm (loc _ hy).1⟩
    rw [eq] at lt
    exact (notAboveRoot _ lt).elim
  exact sameBit (((mixedTint _ pt _).symm.trans (zero x)).trans (mixedTint _ ps x))

end Leaves

theorem leavesToB {a b : Bit} (ne : a ≠ b) : score hit (leavesPair a b) ≤ score hit B :=
  reduce (tint a) (fun hs ht => unTint ne hs ht) (fun _ _ => Nat.le_refl _)
    (fun _ h => fitsB ne h)

abbrev shortPair : Pair := (edge 1 0,path 0 0 0)

/-- Keep exactly those zeros with no further zero below them. -/
def lastAt (T : Bi) (x : V T) : Prop :=
  T.colour x = 0 ∧ ∀ y, T.colour y = 0 → ¬Above T x y

noncomputable def tips (T : Bi) : Bi := by
  classical
  exact { T with colour := fun x => if lastAt T x then 0 else 1 }

theorem tip_iff {T : Bi} {x : V T} : (tips T).colour x = 0 ↔ lastAt T x := by
  classical
  simp [tips]

theorem shallow {T : Bi} (h : after hit shortPair T) {x y z : V T}
    (hz : T.colour z = 0) (xy : Above T x y) (yz : Above T y z) : False := by
  have hy := ancestorColour h.2.1 (by decide) hz yz.1
  have hx := ancestorColour h.2.1 (by decide) hy xy.1
  exact h.2.2 (path_iff.mpr ⟨x,y,z,hx,hy,hz,xy,yz⟩)

theorem fitsA {T : Bi} (h : after hit shortPair T) : after hit A (tips T) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,hz,m⟩ := lastZero h.1
    intro all
    have o := all z
    rw [tip_iff.mpr ⟨hz,m⟩] at o
    contradiction
  · intro e
    obtain ⟨x,y,hx,hy,lt⟩ := edge_iff.mp e
    exact (tip_iff.mp hx).2 y (tip_iff.mp hy).1 lt
  · intro e
    obtain ⟨x,y,z,_,_,hz,xy,yz⟩ := path_iff.mp e
    exact shallow h (tip_iff.mp hz).1 xy yz

theorem recover {T : Bi} (h : after hit shortPair T) {x : V T}
    (hx : T.colour x = 0) :
    lastAt T x ∨ ∃ y, Above T x y ∧ lastAt T y := by
  by_cases next : ∃ y, Above T x y ∧ T.colour y = 0
  · obtain ⟨y,xy,hy⟩ := next
    exact .inr ⟨y,xy,hy,fun z hz yz => shallow h hz xy yz⟩
  exact .inl ⟨hx,fun y hy xy => next ⟨y,xy,hy⟩⟩

theorem unTip {S T : Bi} (hs : after hit shortPair S) (ht : after hit shortPair T)
    (e : E (tips S) (tips T)) : E S T := by
  obtain ⟨f⟩ := e
  have mapped {x y : V S} := strictImage (S:=S) (T:=T) f.f f.inj f.infimum (x:=x) (y:=y)
  have keep (x : V S) : lastAt T (f.f x) ↔ lastAt S x := by
    rw [←tip_iff,←tip_iff,f.label]
  refine ⟨⟨f.f,f.inj,?_,f.infimum⟩⟩
  intro x
  apply sameBit (c:=0)
  constructor
  · intro target
    rcases recover ht target with tip|⟨y,xy,hy⟩
    · exact ((keep x).mp tip).1
    have col := rootZero hs.1 hs.2.1
    by_cases eq : root S = x
    · exact eq ▸ col
    exact (shallow ht hy.1 (mapped (x:=root S) (y:=x) ⟨above S x,eq⟩) xy).elim
  · intro source
    rcases recover hs source with tip|⟨y,xy,hy⟩
    · exact ((keep x).mpr tip).1
    exact ancestorColour ht.2.1 (by decide) ((keep y).mpr hy).1 (mapped xy).1

theorem shortToA : score hit shortPair ≤ score hit A :=
  reduce tips (fun hs ht => unTip hs ht) (fun _ _ => Nat.le_refl _) (fun _ => fitsA)

#print axioms leavesToB
#print axioms shortToA
/-- When zeros are pairwise incomparable and every zero is comparable
to every one, one mark suffices. The other zeros are precisely the
vertices incomparable with the mark. No change to any meet is needed. -/
theorem antichainToC :
    score hit (edge 0 0,fan 1 0 1) ≤ score hit C := by
  apply byMark 1 (fun T m x => Above T m x ∨ Above T x m)
  · rintro T ⟨has,edgeNo,fanNo⟩
    obtain ⟨m,hm⟩ := zeroExists has
    refine ⟨m,fun x => ⟨?_,?_⟩⟩
    · intro hx
      have ne : m ≠ x := by rintro rfl; rw [hx] at hm; contradiction
      by_cases left : T.meet m x = m
      · exact .inl ⟨left,ne⟩
      by_cases right : T.meet m x = x
      · exact .inr ⟨(T.comm _ _).trans right,Ne.symm ne⟩
      rcases bit (T.colour (T.meet m x)) with zero|one
      · exact (edgeNo (edge_iff.mpr ⟨_,m,zero,hm,meetLeft ..,left⟩)).elim
      exact (fanNo (forkAt one hm hx left right)).elim
    · intro cmp
      apply (bit _).resolve_left
      intro hx
      rcases cmp with h|h
      · exact edgeNo (edge_iff.mpr ⟨m,x,hm,hx,h⟩)
      exact edgeNo (edge_iff.mpr ⟨x,m,hx,hm,h⟩)
  · intro S T m n e x
    have h := or_congr (above_iff e m x) (above_iff e x m)
    rw [matched e] at h
    exact h

abbrev D : Pair := (edge 0 0,fan 0 1 1)
abbrev E₀ : Pair := (edge 0 1,path 0 0 0)
abbrev F : Pair := (edge 0 1,path 1 1 0)
abbrev G : Pair := (edge 1 0,path 0 0 1)
abbrev I : Pair := (edge 1 0,fan 0 1 1)
abbrev J : Pair := (edge 0 0,path 0 1 1)
abbrev K : Pair := (edge 0 1,fan 0 0 0)

def ten : List Pair := [A,B,C,D,J,E₀,F,K,G,I]

theorem sub {p : Pair} (hp : p ∈ ten) : p ∈ raw := by
  simp only [ten,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;>
    simp only [raw,row,row00,row01,row10,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,A,B,C,D,J,E₀,F,K,G,I] <;>
    tauto

theorem covers (p : Pair) (hp : p ∈ raw) :
    ∃ q ∈ ten, score hit p ≤ score hit q := by
  simp only [raw,row,row00,row01,row10,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  have a : A ∈ ten := by simp [ten]
  have b : B ∈ ten := by simp [ten]
  have c : C ∈ ten := by simp [ten]
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · exact ⟨_,a,Nat.le_refl _⟩
  · exact ⟨_,b,Nat.le_refl _⟩
  · exact ⟨_,c,Nat.le_refl _⟩
  · exact ⟨D,by simp [ten],Nat.le_refl _⟩
  · exact ⟨J,by simp [ten],Nat.le_refl _⟩
  · exact ⟨_,c,antichainToC⟩
  · exact ⟨E₀,by simp [ten],Nat.le_refl _⟩
  · exact ⟨_,b,leavesToB (a:=0) (b:=1) (by decide)⟩
  · exact ⟨F,by simp [ten],Nat.le_refl _⟩
  · exact ⟨_,c,subtreeToC⟩
  · exact ⟨_,c,mixedToC⟩
  · exact ⟨K,by simp [ten],Nat.le_refl _⟩
  · exact ⟨_,a,shortToA⟩
  · exact ⟨G,by simp [ten],Nat.le_refl _⟩
  · exact ⟨_,b,leavesToB (a:=1) (b:=0) (by decide)⟩
  · exact ⟨_,c,chainToC⟩
  · exact ⟨_,c,hToC⟩
  · exact ⟨I,by simp [ten],Nat.le_refl _⟩

theorem colour : W 0 = 4 + best hit ten := by
  have le : best hit raw ≤ best hit ten := dominates covers
  have rev : best hit ten ≤ best hit raw :=
    dominates (fun p hp => ⟨p,sub hp,Nat.le_refl _⟩)
  exact Opening.colour.trans (congrArg (4+·) (Nat.le_antisymm le rev))

open OpeningLift
open FriedmanOrderBridge (TREE)

theorem joint :
    ∃ p ∈ ten, W 0 = 4 + score hit p ∧ BinarySplit.v 0 = 4 + score (wide 0) p ∧
      TREEn.u 0 = 4 + score (Front.allow 0) p ∧
      TREEn.w 0 = 4 + score (Collapse.external 0) p ∧
      TREE 3 = 3 + score anyTree p :=
  OpeningLift.joint (fun _ m => sub m) colour

#print axioms antichainToC
#print axioms colour
#print axioms joint

end TreeThree.OpeningHC
