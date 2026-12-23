import TreeThree.DSibReflect

/-! Below the root use one record for each child branch. The four
types distinguish a whole blue-rooted tree, an unmarked branch,
a direct mark, and a branch with a common parent for its marks. -/
namespace TreeThree.DSib
open NativeBranches FundingShapes EJ DModel
open EChain (tag amt)

inductive Part where
  | blank
  | solid (T : Bi) (clear : ¬ Has T)
  | ordinary (T : Bi) (no : Free T) (lim : Limited T)
  | direct (T : Bi) (clear : ¬ Has T)
  | branch (X Y : Bi) (h : Track X Y)

def Part.kind : Part → Nat
  | .blank | .solid .. => 0
  | .ordinary .. => 1
  | .direct .. => 2
  | .branch .. => 3

def Part.orig : Part → Bi
  | .blank => leaf B
  | .solid T _ | .direct T _ => unary B T
  | .ordinary T _ _ => T
  | .branch X _ _ => X

def Part.payload : Part → Bi
  | .blank => leaf C
  | .solid T _ => unary C T
  | .ordinary T _ _ | .direct T _ => T
  | .branch _ Y _ => Y

def Part.code (r : Part) := stamp 1 4 r.kind r.payload

theorem Part.small (r : Part) : r.kind < 4 := by cases r <;> rw [kind] <;> decide

theorem Part.clear (r : Part) : ¬ Enters U r.payload := by
  cases r with
  | blank => exact noTag noGreen _
  | solid T no => exact noTagStem (noTag no _) 1
  | ordinary T h _ => exact noMore h (by decide)
  | direct T no => exact noTag no _
  | branch _ _ h => exact h.noU

theorem Part.limited (r : Part) : Limited r.code := by
  apply stampLimited (by decide)
  cases r with
  | blank => exact limitedGreen noGreen
  | solid T h => exact limitedStem (limitedGreen h) 1
  | ordinary T _ h => exact h
  | direct T h => exact limitedGreen h
  | branch _ _ h => exact h.limited

theorem Part.mark (r : Part) : Enters U r.code := high r.small _ _

private theorem plainSub {X Y : Bi} (cmp : Enters X Y) :
    Enters (unary B X) (unary B Y) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ v => v,fun _ => cmp⟩)

theorem partMatch {x y : Part} (cmp : Enters x.code y.code) :
    x.kind=y.kind ∧ Enters x.orig y.orig := by
  obtain ⟨eq,h⟩ := stampMatch x.small y.small y.clear cmp
  refine ⟨eq,?_⟩
  cases x <;> cases y <;> simp only [Part.kind] at eq <;> try contradiction
  · exact EChain.self _
  · exact hasRoot _
  · obtain ⟨j,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 1) h
    exact j.elim0
  · apply plainSub
    rcases (constructorLaw ..).mp h with ⟨_,_,_,a⟩|⟨_,dive⟩
    · exact a 0
    exact into (rootChild (a:=fun _ : Fin 1 => _) 0) dive
  · exact h
  · exact plainSub h
  · exact Track.compare (by assumption) (by assumption) h

inductive Plan where
  | single (p : Part) (pure : p.kind=0)
  | mixed {n : Nat} (xs : Fin n → Part) (pos : 0 < n) (ok : ∀ i, 0 < (xs i).kind)

def Plan.orig : Plan → Bi
  | .single p _ => p.orig
  | .mixed xs _ _ => graft C (fun i => (xs i).orig)

def Plan.n : Plan → Nat
  | .single .. => 1
  | @Plan.mixed n _ _ _ => n

def Plan.parts : (r : Plan) → Fin r.n → Part
  | .single p _ => fun _ => p
  | .mixed xs _ _ => xs

theorem Plan.pos (r : Plan) : 0 < r.n := by
  cases r with
  | single => exact Nat.zero_lt_one
  | mixed _ pos _ => exact pos

def Plan.arms (r : Plan) (d : Nat) :=
  EJ.join (fun i => (r.parts i).code) (fun _ : Fin d => leaf B)

def Plan.code (r : Plan) (d : Nat) := graft C (r.arms d)

theorem Plan.limited (r : Plan) (d : Nat) : Limited (r.code d) := by
  apply limitedNode
  intro i
  cases i using Fin.addCases with
  | left i => rw [arms,join_left]; exact Part.limited _
  | right j => rw [arms,join_right]; exact limitedTag (k:=0) (by decide)

theorem Plan.mark (r : Plan) (d : Nat) : Has (r.code d) := by
  let i : Fin r.n := ⟨0,r.pos⟩
  apply hasNode.mpr
  refine ⟨i.castAdd _,?_⟩
  rw [arms,join_left]
  exact into (hasRoot _) (r.parts i).mark

private theorem shortTag (k : Nat) : ¬ Enters (unary C U) (tag k) := by
  intro cmp
  cases k with
  | zero =>
    obtain ⟨j,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 1) cmp
    exact j.elim0
  | succ k =>
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact EChain.blue_not_stem _ k (into (rootChild (a:=fun _ : Fin 1 => U) 0) dive)

def deep := unary C (unary C U)

theorem Part.noDeep (r : Part) : ¬ Enters deep r.code := by
  have low (i : Fin (4+r.kind+1)) : ¬ Enters (unary C U) (kids 1 4 r.kind r.payload i) := by
    cases i using Fin.addCases with
    | left i => rw [kids,join_left,labels]; split <;> exact shortTag _
    | right i =>
      rw [kids,join_right]
      exact fun e => noTagStem r.clear _ (into (rootChild (a:=fun _ : Fin 1 => U) 0) e)
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,h⟩|⟨i,dive⟩
  · exact low (f 0) (h 0)
  exact low i (into (rootChild (a:=fun _ : Fin 1 => unary C U) 0) dive)

theorem Plan.deepHit (r : Plan) (d : Nat) : Enters deep (r.code d) := by
  let i : Fin r.n := ⟨0,r.pos⟩
  apply deeper (i:=i.castAdd d)
  rw [arms,join_left]
  obtain ⟨j,h⟩ := tagDive (r.parts i).mark
  exact deeper h

private theorem noLeaf (X : Bi) (h : Enters U X) : ¬ Enters X (leaf B) :=
  fun e => tagLt (by decide : 0 < 2) (into h e)

private theorem compareParts {s t : Plan}
    (c : Aligned (fun i => (s.parts i).code) (fun j => (t.parts j).code)) :
    Enters s.orig t.orig := by
  obtain ⟨f,inj,hit⟩ := c
  have each (i : Fin s.n) := partMatch (hit i)
  cases s with
  | single p eq =>
    have pair := each (0 : Fin 1)
    cases t with
    | single q _ => exact pair.2
    | mixed ys _ ok =>
      have zero : p.kind = (ys (f (0 : Fin 1))).kind := pair.1
      exact ((Nat.ne_of_gt (ok _)) (zero.symm.trans eq)).elim
  | mixed xs pos good =>
    cases t with
    | single q eq =>
      let i := (⟨0,pos⟩ : Fin _)
      have zero : (xs i).kind = q.kind := (each i).1
      exact ((Nat.ne_of_gt (good i)) (zero.trans eq)).elim
    | mixed ys _ _ =>
      exact (constructorLaw ..).mpr (.inl ⟨rfl,f,inj,fun i => (each i).2⟩)

theorem Plan.reflect {s t : Plan} {d e : Nat} (cmp : Enters (s.code d) (t.code e)) :
    Enters s.orig t.orig := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
  · apply compareParts
    exact strip (a:=fun _ : Fin d => leaf B) (b:=fun _ : Fin e => leaf B)
      ⟨f,inj,hit⟩ (fun i _ => noLeaf _ (s.parts i).mark)
  have h := into (s.deepHit d) dive
  cases i using Fin.addCases with
  | left j => rw [arms,join_left] at h; exact ((t.parts j).noDeep h).elim
  | right j =>
    rw [arms,join_right] at h
    obtain ⟨l,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 1) h
    exact l.elim0

#print axioms Plan.reflect
end TreeThree.DSib
