import TreeThree.Amplify

/-!
Each term X of a bad history supplies a marker with four children.
Such a marker must dive through the joins and stems of every later
list. Comparison at the terminals would compare the original terms.
-/
namespace TreeThree.Marker
open NativeBranches NativeComb CompilerMarkers MarkerRank

def kids (X : Mono) (i : Fin 4) : Mono := if i.val=0 then X else leaf

def flag (X : Mono) := graft 0 (kids X)
def one (X A : Mono) := pair A (flag X)
def two (X A B : Mono) := pair A (pair B (flag X))

theorem sizeFlag (X : Mono) : (flag X).nodes.length = X.nodes.length+4 := by
  rw [flag,sizeGraft]
  have eq : List.finRange 4 = [0,1,2,3] := by decide
  rw [eq]
  change 1+(X.nodes.length+(1+(1+(1+0)))) = X.nodes.length+4
  omega

theorem sizeOne (X A : Mono) : (one X A).nodes.length = X.nodes.length+A.nodes.length+5 := by
  rw [one,sizePair,sizeFlag]; omega

theorem sizeTwo (X A B : Mono) :
    (two X A B).nodes.length = X.nodes.length+A.nodes.length+B.nodes.length+6 := by
  rw [two,sizePair,sizePair,sizeFlag]; omega

theorem payload (X : Mono) : Enters X (flag X) :=
  enterChild X (kids X) 0 (ident X)

theorem inOne (X A : Mono) : Enters (flag X) (one X A) :=
  enterChild _ (pairKids A (flag X)) 1 (ident _)

theorem inTwo (X A B : Mono) : Enters (flag X) (two X A B) :=
  enterChild _ (pairKids A (one X B)) 1 (inOne X B)

private theorem branch (X : Mono) (i : Fin 4) : Enters (kids X i) X := by
  unfold kids
  split
  · exact ident _
  · exact leafAt _

theorem reflectFlag {X Y : Mono} (e : Enters (flag X) (flag Y)) : Enters X Y := by
  rw [flag,flag,constructorLaw] at e
  rcases e with ⟨_,f,_,matchKids⟩|⟨i,dive⟩
  · exact compose (matchKids 0) (branch Y (f 0))
  · exact compose (payload X) (compose dive (branch Y i))

theorem star (X : Mono) : Enters (marker 3 1) (flag X) := by
  change Enters (graft 0 (fun _ : Fin 3 => leaf)) (graft 0 (kids X))
  apply (constructorLaw ..).mpr
  exact Or.inl ⟨rfl,fun i => i.castSucc,fun _ _ e => Fin.ext (congrArg (fun z : Fin 4 => z.val) e),
    fun _ => leafAt _⟩

theorem avoidsComb (X : Mono) (w : List Bool) :
    ¬Enters (flag X) (NativeComb.tree w) :=
  fun e => OuterReserveObstruction.avoidsStar w (compose (star X) e)

private theorem avoidPair {Y A B : Mono} (a : ¬Enters (flag Y) A) (b : ¬Enters (flag Y) B) :
    ¬Enters (flag Y) (pair A B) := by
  intro e
  obtain ⟨i,hit⟩ := forcedDive 0 0 (kids Y) (pairKids A B) (by decide) e
  unfold pairKids at hit
  split at hit
  · exact a hit
  · exact b hit

theorem noComb (X : Mono) (w : CombLevels.Word) : ¬Enters (flag X) (Amplify.data w) :=
  avoidsComb X (CombLevels.letters w)

theorem noList (X : Mono) (xs : List CombLevels.Word) :
    ¬Enters (flag X) (Amplify.encode xs) := by
  induction xs with
  | nil =>
    intro e
    have cap : (flag X).nodes.length ≤ 4 := embSize e
    rw [sizeFlag] at cap
    have := MarkerRank.positive X
    omega
  | cons w xs ih => exact avoidPair (avoidsComb X (CombLevels.letters w)) ih

theorem avoidOne {Y X A : Mono} (h : ¬Enters Y X) (a : ¬Enters (flag Y) A) :
    ¬Enters (flag Y) (one X A) :=
  avoidPair a (fun e => h (reflectFlag e))

theorem avoidTwo {Y X A B : Mono} (h : ¬Enters Y X)
    (a : ¬Enters (flag Y) A) (b : ¬Enters (flag Y) B) :
    ¬Enters (flag Y) (two X A B) :=
  avoidPair a (avoidOne h b)

theorem avoidStem {Y X : Mono} (h : ¬Enters Y X) (k : Nat) :
    ¬Enters (flag Y) (stem k (flag X)) := by
  induction k with
  | zero => exact fun e => h (reflectFlag e)
  | succ k ih =>
    intro e
    obtain ⟨_,hit⟩ := forcedDive 0 0 (kids Y) (fun _ : Fin 1 => stem k (flag X)) (by decide) e
    exact ih hit

private theorem tooLarge {A B : Mono} : ¬Enters (pair A B) B := by
  intro e
  have cap := embSize e
  rw [sizePair] at cap
  omega

theorem noOneStem {X A : Mono} (k : Nat) : ¬Enters (one X A) (stem k (flag X)) :=
  fun e => tooLarge (BinaryFunding.peel k A (flag X) (flag X) e)

theorem noStem {X A B : Mono} (k : Nat) : ¬Enters (two X A B) (stem k (flag X)) :=
  fun e => tooLarge (compose (enterChild (one X B) (pairKids A (one X B)) 1 (ident _))
    (BinaryFunding.peel k A (one X B) (flag X) e))

theorem oneReflect {X A C : Mono} (a : ¬Enters (flag X) C)
    (e : Enters (one X A) (one X C)) : Enters A C := by
  rcases (pairLaw ..).mp e with ⟨ok,_⟩|⟨_,bad⟩|bad|bad
  · exact ok
  · exact (a bad).elim
  · exact (a (compose (inOne X A) bad)).elim
  · exact (tooLarge bad).elim

theorem notTwoOne {X A B C : Mono} (a : ¬Enters (flag X) C) :
    ¬Enters (two X A B) (one X C) := by
  intro e
  rcases (pairLaw ..).mp e with ⟨_,bad⟩|⟨_,bad⟩|bad|bad
  · exact tooLarge bad
  · exact a (compose (inOne X B) bad)
  · exact a (compose (inTwo X A B) bad)
  · exact noStem 0 bad

theorem reflect {X A B C D : Mono} (a : ¬Enters (flag X) C) (b : ¬Enters (flag X) D)
    (e : Enters (two X A B) (two X C D)) : Enters A C ∧ Enters B D := by
  rcases (pairLaw ..).mp e with ⟨ok,t⟩|⟨_,bad⟩|bad|bad
  · exact ⟨ok,oneReflect b t⟩
  · exact (a (compose (inOne X B) bad)).elim
  · exact (a (compose (inTwo X A B) bad)).elim
  · exact (notTwoOne b bad).elim

#print axioms reflectFlag
#print axioms reflect
#print axioms noList
end TreeThree.Marker
