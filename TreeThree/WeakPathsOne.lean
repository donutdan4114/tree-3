import TreeThree.WeakPathsCharge

/-! The one-fork case. A later fork at stem a and arms b ≤ c survives
the first path only if a+c ≤ h, for normalized allowance h. Reflect the
unaffordable points across b+c = h-a. -/
namespace TreeThree.WeakPaths
open TreeResearch GlobalExchange
open NativeBranches (Enters constructorLaw)
open NativeComb (Mono leaf compose ident)
open CompilerMarkers (pair pairKids pairLaw sizePair embSize)
open MarkerRank (stem unary intoStem)
open GreenStem (Run path branch code pathSize codeSize)
open Sorted (Triple ordered below cost Play)


variable {a b c d e f h : Nat} {X Y : Mono}

theorem unaryMono (s : Enters X Y) : Enters (unary X) (unary Y) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,fun _ => s⟩)

theorem unaryRight (X Y : Mono) : Enters (unary Y) (pair X Y) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => 1,fun i j _ => Subsingleton.elim i j,
    fun _ => ident Y⟩)

theorem stemMono (le : a ≤ b) (e : Enters X Y) : Enters (stem a X) (stem b Y) := by
  induction le with
  | refl =>
    induction a with
    | zero => exact e
    | succ a ih => exact unaryMono ih
  | step _ ih => exact compose ih (intoStem 1 _)

theorem branchMono (ad : a ≤ d) (be : b ≤ e) (cf : c ≤ f) :
    Enters (branch a b c) (branch d e f) :=
  stemMono ad ((pairLaw ..).mpr (.inl ⟨pathMono be,pathMono cf⟩))

theorem codeMono {x y : Triple} (h : below x y) : Enters (code x) (code y) :=
  branchMono h.1 h.2.1 h.2.2

theorem branchHeight (a b c : Nat) : Enters (path (a+c+1)) (branch a b c) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact unaryRight _ _
  | succ a ih =>
    rw [show a+1+c+1 = a+c+1+1 by omega]
    exact unaryMono ih

theorem heightLimit (s : Same (branch a b c) X) (no : ¬ Enters (path (h+2)) X) :
    a+c ≤ h := by
  by_contra bad
  exact no (compose (pathMono (by omega : h+2 ≤ a+c+1)) (compose (branchHeight a b c) s.1))

theorem branchSize (s : Same (branch a b c) X) : 3+cost (a,b,c) ≤ X.nodes.length :=
  (codeSize (a,b,c)).symm.le.trans (embSize s.1)

def mirror (h : Nat) (x : Triple) : Triple := (x.1,h-x.1-x.2.2,h-x.1-x.2.1)

theorem mirrored (bc : b ≤ c) (lim : a+c ≤ h) (big : h < a+b+c) :
    ordered (mirror h (a,b,c)) ∧ cost (mirror h (a,b,c)) < h ∧
    below (mirror h (a,b,c)) (a,b,c) ∧ mirror h (mirror h (a,b,c)) = (a,b,c) := by
  simp [mirror,ordered,cost,below]
  omega

def oneChart : Chart One where
  body := code
  valid := ordered
  rel := below
  less := id
  mono := fun _ _ e => codeMono e
  repr := by
    rintro X ⟨a,b,c,bc,s⟩
    exact ⟨(a,b,c),bc,branchSize s,s⟩

theorem oneCover (h : Nat) : oneChart.Covers h := by
  refine ⟨fun i x => if i then code (mirror h x) else code x,?_⟩
  rintro X ⟨a,b,c,bc,s⟩ no
  by_cases lit : a+b+c ≤ h
  · exact ⟨false,(a,b,c),bc,lit,s.1,s⟩
  obtain ⟨v,l,m,r⟩ := mirrored bc (heightLimit s no) (by omega)
  refine ⟨true,mirror h (a,b,c),v,l.le,compose (codeMono m) s.1,?_⟩
  change Same (code (mirror h (mirror h (a,b,c)))) X
  rw [r]
  exact s

theorem one (bound : ∀ xs, Play 3 xs → 3+xs.length+1 ≤ 422212465065980)
    {xs : List Mono} (ok : Run 6 xs) (all : ∀ X ∈ xs, Path X ∨ One X) :
    6+xs.length ≤ 844424930131964 :=
  paired (d:=3) oneChart bound (fun h _ => oneCover h) ok all

#print axioms one
end TreeThree.WeakPaths
