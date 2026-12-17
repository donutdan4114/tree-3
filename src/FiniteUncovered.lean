import FamilyCover
import FiniteWarmup
import FiniteFunding

/-! A reflected monochrome domain cannot fit into monochrome trees of
uniformly bounded out-degree at uniformly linear cost. An extra fixed-arity
root allows the descending unary blocks to be decoded at arbitrary depth. -/
namespace FiniteUncovered
set_option autoImplicit false
set_option relaxedAutoImplicit false
open TreeResearch NativeComb CompilerMarkers
open NativeBranches (Enters graft real constructorLaw)
open GlobalExchange (peak peakSpec)
open FamilyCover (Avoids ContainsColour)
open PairNative (Degree)

private def wrap (d : Nat) (A : Mono) := graft 0 (fun _ : Fin (d+2) => A)

private theorem starIncl {a b : Nat} (h : a≤b) : Enters (marker a 1) (marker b 1) := by
  apply (constructorLaw ..).mpr; left
  exact ⟨rfl,fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩,
    fun _ _ eq => Fin.ext (congrArg (fun i : Fin b => i.val) eq),fun _ => ident _⟩

private theorem degreeUp {a b : Nat} {S : Mono} (le : a≤b) (cap : Degree a S) : Degree b S :=
  fun e => cap (compose (starIncl (Nat.succ_le_succ le)) e)

private theorem wrapForces (d : Nat) {A B : Mono} (bounds : Degree d B) (e : Enters (wrap d A) (wrap d B)) :
    Enters A B := by
  rcases (constructorLaw ..).mp e with ⟨_,_,_,sub⟩|⟨_,dive⟩
  · exact sub ⟨0,by omega⟩
  · have star : Enters (marker (d+2) 1) (wrap d A) :=
      (constructorLaw ..).mpr (Or.inl ⟨rfl,id,fun _ _ e => e,fun _ => leafAt _⟩)
    exact (degreeUp (Nat.le_succ d) bounds (compose star dive)).elim

private def stretch (d C : Nat) := 1+(d+2)*C

private theorem wrappedSize {d C n : Nat} (pos : 0<n) (A : Mono) (bound : A.nodes.length≤C*n) :
    (wrap d A).nodes.length≤stretch d C*n := by
  rw [wrap,MarkerRank.sizeGraft,List.map_const']
  simp only [List.length_finRange,List.sum_replicate_nat]
  have h := Nat.mul_le_mul_left (d+2) bound
  rw [←Nat.mul_assoc] at h
  unfold stretch; rw [Nat.add_mul 1 ((d+2)*C) n,Nat.one_mul]; omega

private theorem replay {d C t : Nat} (code : Tree 1 → Mono)
    (bound : ∀T, (code T).nodes.length≤C*T.n) (degree : ∀T, Degree d (code T))
    (reflect : ∀S T, Enters (code S) (code T) → Nonempty (Embedding S T))
    {xs : List (Tree 1)} (good : TreeLegal t xs) :
    ∃ ys, TreeLegal (stretch d C*(t+1)) ys ∧ ys.length=stretch d C*xs.length ∧
      ∀ U∈ys, ¬Nonempty (Embedding (real (marker (d+3) 1)) U) := by
  let block (T : Tree 1) := BinaryFunding.variants (wrap d (code T)) (stretch d C)
  have h := CompilerCore.blockReplay (R:=fun S T : Tree 1 => Nonempty (Embedding S T))
    (S:=fun S T : Tree 1 => Nonempty (Embedding S T)) (cost:=Tree.n) (mass:=Tree.n)
    (stretch d C) block (fun _ => BinaryFunding.width ..) (by
      intro x i fits; apply BinaryFunding.legal
      have h := wrappedSize (d:=d) x.nonempty (code x) (bound x)
      have other := Nat.mul_le_mul_left (stretch d C) fits
      rw [Nat.mul_succ]; omega) (by
      intro x y a ha b hb cmp
      obtain ⟨i,_,rfl⟩ := BinaryFunding.members ha
      obtain ⟨j,_,rfl⟩ := BinaryFunding.members hb
      have emb := compose (MarkerRank.intoStem i (wrap d (code x))) ((NativeBranches.exact ..).mpr cmp)
      apply reflect; apply wrapForces d (degree y)
      exact ColourWarmup.peel (J:=d+1) (by omega) (fun _ => code x) _ j emb) good
  refine ⟨_,h.1,h.2,?_⟩
  intro T ht
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ht
  obtain ⟨i,_,rfl⟩ := BinaryFunding.members hx
  have cap : Degree (d+2) (wrap d (code x)) :=
    PairNative.graftDegree _ (Nat.le_refl _) (fun _ => degreeUp (by omega) (degree x))
  exact fun e => PairNative.stemDegree (by omega : 1≤d+2) i cap ((NativeBranches.exact ..).mpr e)

theorem noMonochromeCompiler (d C : Nat) (code : Tree 1 → Mono)
    (bound : ∀T, (code T).nodes.length≤C*T.n) (degree : ∀T, Degree d (code T))
    (reflect : ∀S T, Enters (code S) (code T) → Nonempty (Embedding S T)) : False := by
  let M := stretch d C
  let K := max 64 (max (d+2) M)
  let t := 2*K
  have big : 64≤K := Nat.le_max_left ..
  have enough : d+2≤K := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have wide : M≤K := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have pos : 1≤M := Nat.le_add_right ..
  obtain ⟨xs,legal,_,long⟩ := (peakSpec t (fun _ : Tree 1 => True)).1
  obtain ⟨ys,play,size,small⟩ := replay code bound degree reflect legal
  obtain ⟨warm,open_,funded,hasStar⟩ := FiniteWarmup.warmup (j:=K) (W:=t) big (Nat.le_refl _) (Nat.le_refl _)
  have expo : 2≤8*K^2 := by have h := Nat.pow_le_pow_left big 2; omega
  have money : 2*M+2≤FiniteWarmup.multiplier K := by
    have mult := Nat.mul_le_mul_right (K+3) (show 2≤K+3 by omega)
    have hi : (K+3)^2≤FiniteWarmup.multiplier K := Nat.pow_le_pow_right (by omega) expo
    rw [Nat.pow_two] at hi; omega
  have got := Nat.mul_le_mul_right (K+2) money
  have budget : M*(t+1)≤t+warm.length := by
    dsimp [t] at *; rw [Nat.add_mul] at got
    have identity : (2*M)*(K+2)=M*(2*K+1)+3*M := by
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul]
      rw [Nat.mul_assoc 2 M K,Nat.mul_left_comm M 2 K]; omega
    rw [identity] at got; omega
  have active : 0<warm.length := by
    have strong := Nat.mul_le_mul_right (K+2) (show 2≤FiniteWarmup.multiplier K by omega)
    dsimp [t] at *; omega
  have joint := DecimalExchange.join open_ (relax play budget) (by
    intro a ha b hb hit
    obtain ⟨f⟩ := hasStar a ha; obtain ⟨g⟩ := hit
    have embed := (NativeBranches.exact ..).mp (starIncl (show d+3≤PairCode.ar K+1 by unfold PairCode.ar; omega))
    obtain ⟨sm⟩ := embed
    exact small _ hb ⟨(g.comp f).comp sm⟩)
  have over := (peakSpec t (fun _ : Tree 1 => True)).2 _ joint (fun _ _ => trivial)
  have more := Nat.mul_le_mul_right xs.length pos
  change ys.length=M*xs.length at size
  simp only [Nat.one_mul] at more; rw [List.length_append] at over; omega

/-- If colour c is missing from the list of pure obstructions, all trees
entirely coloured c survive. On these inputs a bounded-degree, linearly
size-bounded, comparison-reflecting monochrome code is impossible. -/
theorem impossible {q d C : Nat} (cuts : List (Tree q)) (c : Fin q) (missing : ¬ContainsColour cuts c)
    (code : Tree q → Mono) (sized : ∀T, Avoids cuts T → (code T).nodes.length≤C*T.n)
    (degree : ∀T, Avoids cuts T → Degree d (code T))
    (reflects : ∀S T, Avoids cuts S → Avoids cuts T → Enters (code S) (code T) → Nonempty (Embedding S T)) :
    False := by
  let img := FiniteFunding.paint c
  have alive (T : Tree 1) : Avoids cuts (img T) := by
    intro U hU embed; apply missing
    exact ⟨U,hU,FiniteCut.closed c U (img T) embed (fun _ => rfl)⟩
  apply noMonochromeCompiler d C (fun T => code (img T)) (fun T => sized _ (alive T)) (fun T => degree _ (alive T))
  intro S T comp
  obtain ⟨f⟩ := reflects _ _ (alive S) (alive T) comp
  exact ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩

#print axioms noMonochromeCompiler
#print axioms impossible
end FiniteUncovered
