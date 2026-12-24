import TreeThree.FanState
import TreeThree.FanBudget

/-! Recursion on the forbidden pattern. All child compilers can use the
same absent marker once their respective markers have been joined.
The empty family of child states works unchanged at a leaf. -/
namespace TreeThree.FanCut
open NativeComb (Mono ident compose)
open NativeBranches (graft Enters)
open CompilerMarkers (embSize enterChild)
variable {d j h : Nat} {P R Z A : Mono} {F : Mono → Mono}

private theorem changeMarker (s : Sound d j h P Z F) (e : Enters Z A) :
    Sound d j h P A F := by
  refine ⟨?_,s.2⟩
  intro X dom
  obtain ⟨low,hit,branch,fee,avoid⟩ := s.1 X dom
  exact ⟨low,hit,branch,fee,fun cmp => avoid (compose e cmp)⟩

private theorem changePattern (s : Sound d j h R Z F) (e : Enters P R) :
    Sound d j h P Z F := by
  have lift {X : Mono} (a : Domain d P X) : Domain d R X :=
    ⟨a.1,fun cmp => a.2 (compose e cmp)⟩
  exact ⟨fun X a => s.1 X (lift a),fun X Y a b => s.2 X Y (lift a) (lift b)⟩

theorem compileAt (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d)
    (large : 1000*d ≤ h)
    (write : ∀ {m} {p : Fin m → Mono} (s : State d j h p), ∃ F, Sound d j h (graft 0 p) s.Z F)
    (P : Mono) (fit : P.nodes.length ≤ h) (low : Low d (j-1) P) :
    ∃ Z, Low d (j-1) Z ∧ Z.nodes.length ≤ charge h P.nodes.length ∧
      ∃ F, Sound d j h P Z F := by
  obtain ⟨m,p,into,back⟩ := splitMono P
  have root := dive back low
  have md := arity root.1
  have smaller (i : Fin m) : (p i).nodes.length < P.nodes.length :=
    (shrink p i).trans_le (embSize back)
  have each (i : Fin m) :
      ∃ Z, Low d (j-1) Z ∧ Z.nodes.length ≤ charge h (p i).nodes.length ∧
        ∃ F, Sound d j h (p i) Z F :=
    compileAt hd hj le large write (p i) ((smaller i).le.trans fit)
      (dive (enterChild _ p i (ident _)) root)
  choose Ts info using each
  choose sub sound using fun i => (info i).2.2
  have prices (i : Fin m) : (Ts i).nodes.length ≤ charge h (P.nodes.length-1) := by
    have lt := smaller i
    exact (info i).2.1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have nd : width d m ≤ d := by unfold width; split <;> omega
  obtain ⟨bill,cost⟩ := stateCharge (a:=live d j m) hd large (MarkerRank.positive P)
    fit md nd prices
  let A := baseJoin d Ts
  let B := bump (width d m) (live d j m) A
  let C := bump (width d m) (live d j m) B
  let s : State d j h p :=
    { hd := hd
      hj := hj
      le := le
      md := md
      low := root
      A := A
      B := B
      C := C
      Z := bump (width d m) (live d j m) C
      b := rfl
      c := rfl
      z := rfl
      cost := cost
      la := baseLow hd hj le (fun i => (info i).1)
      da := baseIn d Ts
      sub := sub
      sound := fun i => changeMarker (sound i) (baseChild d Ts i) }
  obtain ⟨F,spec⟩ := write s
  exact ⟨s.Z,s.lz,bill,F,changePattern spec into⟩
termination_by P.nodes.length
decreasing_by exact smaller i

theorem compile (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d)
    (write : ∀ {h m} {p : Fin m → Mono} (s : State d j h p), ∃ F, Sound d j h (graft 0 p) s.Z F) :
    Compilation d j := by
  intro h large P fit low
  obtain ⟨_,_,_,F,spec⟩ := compileAt hd hj le large write P fit low
  refine ⟨F,?_,spec.2⟩
  intro X dom
  obtain ⟨l,u,b,f,_⟩ := spec.1 X dom
  exact ⟨l,u,b,f⟩

#print axioms compileAt
#print axioms compile
end TreeThree.FanCut
