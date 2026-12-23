import TreeThree.ELOneModel

/-! A pure child receives two terminal zeros. A child carrying zero
stars receives just one, together with a green leaf and one green
chain per star. Four more zeros pin the original root. -/
namespace TreeThree.ELOne
open NativeBranches FundingShapes EJ
open EChain (star)
open EJPrelude (M)

def cleanKids (T : Bi) (i : Fin 3) := if i.val < 2 then leaf B else T
def clean (T : Bi) := graft C (cleanKids T)
def line (k : Nat) := stem C (k+1) (leaf C)
def extraArm (i : Fin 2) := if i.val = 0 then leaf B else leaf C
def arms {n : Nat} (ks : Fin n → Nat) :=
  EJ.join (fun i => line (ks i)) extraArm
def bundle {n : Nat} (ks : Fin n → Nat) := graft C (arms ks)

def Record.code : Record → Bi
  | .plain T _ => clean T
  | .bare k => bundle (fun _ : Fin 1 => k)
  | .chain d _ ks => stem C (d+1) (bundle ks)

def topKids {n : Nat} (ts : Fin n → Record) (d : Nat) :=
  EJ.join (fun i => (ts i).code) (fun _ : Fin (4+d) => leaf B)

def Plan.code : Plan → Nat → Bi
  | .pure k,d => M (61*k+d)
  | .mixed ts,d => graft C (topKids ts d)

noncomputable def code (d : Nat) (T : Small.Bi) := real ((plan T).code d)

theorem includeStem (T : Bi) (d : Nat) : Enters T (stem C d T) := by
  induction d with
  | zero => exact EChain.self _
  | succ d ih => exact into ih (rootChild (a:=fun _ : Fin 1 => stem C d T) 0)

theorem liftStem {X Y : Bi} (h : Enters X Y) {a b : Nat} (ab : a ≤ b) :
    Enters (stem C a X) (stem C b Y) := by
  induction a generalizing b with
  | zero => exact into h (includeStem Y b)
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [FundingShapes.stem,FundingShapes.stem]
      exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,fun _ => ih (by omega)⟩)

theorem hasStem {T : Bi} (h : Has T) (d : Nat) : Has (stem C d T) :=
  into h (includeStem T d)

theorem hasBundle {n : Nat} (ks : Fin n → Nat) : Has (bundle ks) := by
  apply hasNode.mpr
  refine ⟨Fin.natAdd n (0 : Fin 2),?_⟩
  rw [arms,join_right]
  exact EChain.self _

theorem hasClean (T : Bi) : Has (clean T) := hasNode.mpr ⟨0,EChain.self _⟩

theorem hasCode (t : Record) : Has t.code := by
  cases t with
  | plain T h => exact hasClean T
  | bare k => exact hasBundle _
  | chain d p ks => exact hasStem (hasBundle _) _

theorem hasTop {n : Nat} (ts : Fin n → Record) (d : Nat) :
    Has (graft C (topKids ts d)) := by
  apply hasNode.mpr
  refine ⟨Fin.natAdd n (⟨0,by omega⟩ : Fin (4+d)),?_⟩
  rw [topKids,join_right]
  exact EChain.self _

theorem notLeaf {n : Nat} {kids : Fin n → Bi} : ¬ Enters (graft C kids) (leaf B) := by
  intro h
  rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨i,_⟩
  · contradiction
  exact i.elim0

theorem codeNotLeaf (r : Record) : ¬ Enters r.code (leaf B) := by
  cases r with
  | plain => exact notLeaf
  | bare => exact notLeaf
  | chain d p ks => rw [Record.code,FundingShapes.stem]; exact notLeaf

theorem onlyZero {n : Nat} {ks : Fin n → Nat} {i : Fin (n+2)}
    (h : Has (arms ks i)) : i = Fin.natAdd n (0 : Fin 2) := by
  cases i using Fin.addCases with
  | left i =>
    rw [arms,join_left] at h
    exact (EChain.blue_not_stem Fin.elim0 (ks i+1) h).elim
  | right i =>
    rw [arms,join_right] at h
    rcases EJPrelude.twoCases i with rfl|rfl
    · rfl
    exact (noGreen h).elim

theorem missesArms {n m : Nat} {xs : Fin m → Bi} (mark : Has (graft C xs))
    (ks : Fin n → Nat) (i : Fin (n+2)) : ¬ Enters (graft C xs) (arms ks i) := by
  intro e
  have h := onlyZero (ks:=ks) (i:=i) (into mark e)
  rw [h,arms,join_right] at e
  exact notLeaf e

theorem missesClean {m : Nat} {xs : Fin m → Bi} (mark : Has (graft C xs))
    {T : Bi} (no : ¬ Has T) (i : Fin 3) : ¬ Enters (graft C xs) (cleanKids T i) := by
  rw [cleanKids]
  split
  · exact notLeaf
  exact fun e => no (into mark e)

/-- A fork with two distinct zero-bearing arms cannot occur in
a record where the only zero is the terminal anchor. -/
theorem twoZeros {m : Nat} {xs : Fin m → Bi} {i j : Fin m} (ne : i ≠ j)
    (a : Has (xs i)) (b : Has (xs j)) {n : Nat} (ks : Fin n → Nat) (d : Nat) :
    ¬ Enters (graft C xs) (stem C d (bundle ks)) := by
  induction d with
  | succ d ih =>
    intro e
    rw [FundingShapes.stem] at e
    obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by omega : 1 < m) e
    exact ih dive
  | zero =>
    intro e
    rcases (constructorLaw ..).mp e with ⟨_,f,inj,h⟩|⟨l,dive⟩
    · exact ne (inj i j ((onlyZero (ks:=ks) (i:=f i) (into a (h i))).trans
        (onlyZero (ks:=ks) (i:=f j) (into b (h j))).symm))
    exact missesArms (hasNode.mpr ⟨i,a⟩) ks l dive

theorem missesRecord {m : Nat} (ts : Fin m → Record) (d : Nat) (r : Record) :
    ¬ Enters (graft C (topKids ts d)) r.code := by
  have bound : 3 < m+(4+d) := by omega
  have reject {n : Nat} (ks : Fin n → Nat) (b : Nat) :
      ¬ Enters (graft C (topKids ts d)) (stem C b (bundle ks)) := by
    let i : Fin (4+d) := ⟨0,by omega⟩
    let j : Fin (4+d) := ⟨1,by omega⟩
    apply twoZeros (i:=Fin.natAdd m i) (j:=Fin.natAdd m j)
    · apply Fin.ne_of_val_ne
      simp [i,j]
    · rw [topKids,join_right]
      exact EChain.self _
    · rw [topKids,join_right]
      exact EChain.self _
  cases r with
  | plain T clear =>
    intro e
    obtain ⟨i,dive⟩ := forcedDive _ _ _ _ bound e
    exact missesClean (hasTop ts d) clear i dive
  | bare k => exact reject (fun _ : Fin 1 => k) 0
  | chain d p ks => exact reject ks _

end TreeThree.ELOne
