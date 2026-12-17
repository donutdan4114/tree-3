import OuterReserveSaturation
import MarkedFrame

namespace DoubleMarks
open NativeComb (Mono leaf)
open NativeBranches (Enters)
open NativeCharts (arms)
open OuterReserveSaturation (getArm)

theorem nonleafChildBound {l e L E : Nat} {kids other : List Mono}
    (f : Fin (arms l e kids).length → Fin (arms L E other).length)
    (inj : ∀ i j, f i=f j → i=j)
    (enters : ∀ i, Enters ((arms l e kids).get i) ((arms L E other).get (f i))) :
    e≤E+other.length := by
  let arm (i : Fin e) : Fin (arms l e kids).length := ⟨l+i.val,by simp [arms]; omega⟩
  have notLeaf (i : Fin e) : L≤(f (arm i)).val := by
    apply Nat.le_of_not_gt; intro lands
    have sub := enters (arm i)
    rw [List.get_eq_getElem,List.get_eq_getElem,getArm,getArm] at sub
    have left : ¬(arm i).val<l := by dsimp [arm]; omega
    have mid : (arm i).val<l+e := by dsimp [arm]; omega
    simp only [if_neg left,dif_pos mid,if_pos lands] at sub
    exact (by decide : ¬2≤1) (CompilerMarkers.embSize sub)
  let dst (i : Fin e) : Fin (E+other.length) :=
    ⟨(f (arm i)).val-L,by
      have hi := (f (arm i)).isLt; have lo := notLeaf i
      simp only [arms,List.length_append,List.length_replicate] at hi; omega⟩
  apply NativeChildren.finiteInjection dst
  intro i j eq
  have a := notLeaf i; have b := notLeaf j
  have vals := congrArg Fin.val eq; dsimp [dst] at vals
  have same := inj (arm i) (arm j) (Fin.ext (by omega))
  exact Fin.ext (by have v := congrArg Fin.val same; dsimp [arm] at v; omega)

theorem allChildBound {l e L E : Nat} {kids other : List Mono}
    (f : Fin (arms l e kids).length → Fin (arms L E other).length)
    (inj : ∀ i j, f i=f j → i=j) :
    l+e+kids.length≤L+E+other.length := by
  simpa [arms,Nat.add_assoc] using NativeChildren.finiteInjection f inj

theorem doubleReflect {x y z w : Nat} (sorted : x≤y) (sorted' : z≤w)
    {kids other : List Mono} (small : other.length<1024)
    (f : Fin (arms (1024*(y-x)) (1024*x) kids).length →
      Fin (arms (1024*(w-z)) (1024*z) other).length)
    (inj : ∀ i j, f i=f j → i=j)
    (map : ∀ i, Enters ((arms _ _ kids).get i) ((arms _ _ other).get (f i))) :
    x≤z ∧ y≤w := by
  have count := allChildBound f inj
  have edge := nonleafChildBound f inj map
  omega

theorem doubleForces {x y l : Nat} {kids other : List Mono} (pos : 0<x)
    (small : other.length<1024)
    (f : Fin (arms (1024*(y-x)) (1024*x) kids).length → Fin (arms l 0 other).length)
    (inj : ∀ i j, f i=f j → i=j)
    (map : ∀ i, Enters ((arms _ _ kids).get i) ((arms _ _ other).get (f i))) : False := by
  have bound := nonleafChildBound f inj map
  omega

open MarkedFrame in
theorem fanAt {p q : Values} {a b : Fin 3} {fan : Fan}
    (pos : 0<p a) (sorder : p a≤p b) (torder : fan.Ordered q)
    {kids other : List Mono} (small : other.length<spacing)
    (f : Fin (arms ((Fan.double a b).leaves p) ((Fan.double a b).edges p) kids).length →
      Fin (arms (fan.leaves q) (fan.edges q) other).length)
    (inj : ∀ i j, f i=f j → i=j)
    (map : ∀ i, Enters ((arms _ _ kids).get i) ((arms _ _ other).get (f i))) :
    ∃ c d, fan=.double c d ∧ p a≤q c ∧ p b≤q d := by
  cases fan with
  | none => exact (doubleForces pos small f inj map).elim
  | single i => exact (doubleForces pos small f inj map).elim
  | double c d => exact ⟨c,d,rfl,doubleReflect sorder torder small f inj map⟩

#print axioms doubleReflect
#print axioms fanAt
end DoubleMarks
