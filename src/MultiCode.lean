import PairContainers
import MultiClassify

/-! q-colour version of `PairCode` (Claude, independent track). -/

namespace MultiCode
open NativeBranches NativeComb CompilerMarkers PairTags PairContainers MultiClassify NativeChildren StandardTree

def ar (J : Nat) := J+3
def types (q J : Nat) := q+q*J
noncomputable def tag (J : Nat) (P : Patterns q) (t : Point q) (j : Branch t) :=
  match miss P t j with
  | none => 0
  | some i => typeID q J (colour t) (index (Source P t) i).val

noncomputable def fixed (J : Nat) (P : Patterns q) (t : Point q) :=
  item (ar J) (level P-2) (types q J) (colour t).val leaf
noncomputable def entry (J : Nat) (P : Patterns q) (t : Point q) (z : Branch t → Mono) (j : Branch t) :=
  item (ar J) (level P-2) (types q J) (tag J P t j) (z j)
noncomputable def labels (J : Nat) (P : Patterns q) (t : Point q) (z : Branch t → Mono) :=
  fixed J P t :: (classified P t).map (entry J P t z)
noncomputable def top (J : Nat) (P : Patterns q) (t : Point q) (z : Branch t → Mono) :=
  items (marker (ar J) (level P-1)) (labels J P t z)
noncomputable def side (J : Nat) (P : Patterns q) (t : Point q) (z : Branch t → Mono) (i : Fin J) :=
  if h : i.val<(regular P t).length then z ((regular P t).get ⟨i.val,h⟩) else marker (ar J) (level P)
noncomputable def build (J : Nat) (P : Patterns q) (t : Point q) (z : Branch t → Mono) :=
  shell (top J P t z) (side J P t z)
noncomputable def enc (J : Nat) (P : Patterns q) (t : Point q) : Mono :=
  build J P t (fun j => enc J (atChild P t (miss P t j)) (pointAt t j))
termination_by mass t
decreasing_by exact smaller t _

noncomputable def recCode (J : Nat) (P : Patterns q) (t : Point q) (j : Branch t) :=
  enc J (atChild P t (miss P t j)) (pointAt t j)
theorem unfoldCode (J : Nat) (P : Patterns q) (t : Point q) : enc J P t=build J P t (recCode J P t) := by
  rw [enc]; rfl

theorem lowerLevel (P : Patterns q) : level P-2+1=level P-1 ∧ level P-1+1=level P := by
  have := floor P; omega

theorem leafSmall (J h : Nat) (pos : 0<h) : ¬Enters (marker (ar J) h) leaf := by
  have : leaf=marker (ar J) 0 := rfl
  rw [this,MarkerRank.markerOrder]; unfold ar; omega

theorem tagRange (P : Patterns q) (t : Point q) (ok : Fits J P) (j : Branch t) :
    tag J P t j<types q J := by
  have qpos := (colour t).isLt
  unfold tag
  split
  · unfold types; omega
  · rename_i i _
    apply idRange
    have h := (index (Source P t) i).isLt
    have small := atMost (Source P t)
    have lim := ok (colour t)
    change mass (Source P t)≤J at lim; omega

theorem childPure {P : Patterns q} (pureP : Pure P) (t : Point q) (j : Branch t) :
    Pure (atChild P t (miss P t j)) := by
  cases miss P t j with
  | none => exact pureP
  | some i => exact replacePure pureP _ i

theorem childFits {P : Patterns q} (fit : Fits J P) (t : Point q) (j : Branch t) :
    Fits J (atChild P t (miss P t j)) := by
  cases miss P t j with
  | none => exact fit
  | some i => exact replaceFits fit _ i

def Ranks (d h : Nat) (t : Mono) := Enters (marker d h) t ∧ ¬Enters (marker d (h+1)) t

theorem sideRank {J : Nat} {P : Patterns q} {t : Point q} {z : Branch t → Mono}
    (children : ∀ j, Ranks (ar J) (level (atChild P t (miss P t j))) (z j)) (i : Fin J) :
    Ranks (ar J) (level P) (side J P t z i) := by
  unfold side
  split
  · rename_i h
    let j := (regular P t).get ⟨i.val,h⟩
    have none := (inRegular P t j).mp ((regular P t).get_mem _)
    change Ranks (ar J) (level P) (z j)
    have child := children j
    rw [none] at child
    exact child
  · refine ⟨ident _,?_⟩
    rw [MarkerRank.markerOrder]; unfold ar; omega

theorem classifiedSmall {P : Patterns q} {t : Point q} {j : Branch t} {z : Branch t → Mono}
    (children : ∀ j, Ranks (ar J) (level (atChild P t (miss P t j))) (z j))
    (cls : j∈classified P t) : ¬Enters (marker (ar J) (level P-2)) (z j) := by
  have h := (inClassified P t j).mp cls
  cases eq : miss P t j with
  | none => simp [eq] at h
  | some i =>
    have drop := replaceDrop P (colour t) i
    have small := (children j).2
    simp only [eq,atChild] at small
    exact MarkerRank.avoidUp (by simp [ar]) (by omega) small

theorem topSafe {J : Nat} (large : 1≤J) {P : Patterns q} {t : Point q} {z : Branch t → Mono}
    (children : ∀ j, Ranks (ar J) (level (atChild P t (miss P t j))) (z j)) :
    ¬Enters (marker (ar J) (level P)) (top J P t z) := by
  have levels := lowerLevel P
  have lo := floor P
  unfold top
  rw [←levels.2]
  apply safeList (by dsimp [ar]; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl|mem
  · rw [←levels.1]
    exact itemAvoid (by dsimp [ar]; omega) _ _ _ (leafSmall _ _ (by omega))
  · obtain ⟨j,clas,rfl⟩ := List.mem_map.mp mem
    rw [←levels.1]
    exact itemAvoid (by dsimp [ar]; omega) _ _ _ (classifiedSmall children clas)

theorem ranks {J : Nat} (large : 1≤J) (P : Patterns q) (t : Point q) :
    Ranks (ar J) (level P) (enc J P t) := by
  have children (j : Branch t) := ranks large (atChild P t (miss P t j)) (pointAt t j)
  rw [unfoldCode]
  let z := recCode J P t
  have h (j : Branch t) : Ranks (ar J) (level (atChild P t (miss P t j))) (z j) := children j
  have slots := sideRank h
  refine ⟨hasSlot ⟨0,by omega⟩ (slots _).1, shellAvoid (by dsimp [ar]; omega) _ _ ?_ (fun i => (slots i).2)⟩
  exact MarkerRank.avoidUp (by simp [ar]) (Nat.le_succ _) (topSafe large h)
termination_by mass t
decreasing_by exact smaller t _

theorem markerSmaller {J : Nat} (large : 1≤J) (P : Patterns q) (t : Point q) :
    (marker (ar J) (level P)).nodes.length<(enc J P t).nodes.length := by
  rw [unfoldCode]
  let z := recCode J P t
  let f := fields (top J P t z) (side J P t z)
  let i : Fin J := ⟨0,by omega⟩
  have child (j : Branch t) : Ranks (ar J) (level (atChild P t (miss P t j))) (z j) := ranks large _ _
  have below := embSize ((sideRank child i).1)
  have sub := memberBound (List.mem_map.mpr ⟨i.succ,memAll _,rfl⟩ :
    (f i.succ).nodes.length∈(List.finRange (J+1)).map (fun j => (f j).nodes.length))
  change (side J P t z i).nodes.length≤_ at sub
  change _< (graft 0 f).nodes.length
  rw [MarkerRank.sizeGraft]
  change _≤(side J P t z i).nodes.length at below
  omega

#print axioms ranks
#print axioms markerSmaller
end MultiCode
