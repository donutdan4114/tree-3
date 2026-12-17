import PairTags
namespace BinaryTags
open NativeBranches NativeComb CompilerMarkers MarkerRank
open PairTags (arm armSize armContains armReflect armAvoid typeReflect)

def tag (h K i : Nat) := pair (arm 2 h i) (arm 2 h (2*K-i))

def item (h K i : Nat) (s : Mono) := pair (tag h K i) s

theorem tagSize {K i : Nat} (hi : i<K) (h : Nat) :
    (tag h K i).nodes.length=1+2*(marker 2 h).nodes.length+2*K := by
  rw [tag,sizePair,armSize,armSize]; omega

theorem itemSize {K i : Nat} (hi : i<K) (h : Nat) (s : Mono) :
    (item h K i s).nodes.length=2+2*(marker 2 h).nodes.length+2*K+s.nodes.length := by
  rw [item,sizePair,tagSize hi]; omega

theorem tagContains (h K i : Nat) : Enters (marker 2 (h+1)) (tag h K i) :=
  (binaryRule ..).mpr (Or.inl ⟨armContains ..,armContains ..⟩)

theorem tagAvoid (h K i : Nat) : ¬Enters (marker 2 (h+2)) (tag h K i) := by
  intro e
  have ab := armAvoid (by decide : 2≤2) h i
  have bb := armAvoid (by decide : 2≤2) h (2*K-i)
  have later {T : Mono} (p : ¬Enters (marker 2 (h+1)) T) :=
    avoidUp (by decide : 0<2) (by omega : h+1≤h+2) p
  rcases (binaryRule ..).mp e with ⟨a,_⟩|a|b
  · exact ab a
  · exact later ab a
  · exact later bb b

theorem tagReflect {h K i j : Nat} (hi : i<K) (hj : j<K) (e : Enters (tag h K i) (tag h K j)) : i=j := by
  rcases (pairLaw ..).mp e with ⟨a,b⟩|⟨a,b⟩|dive|dive
  · exact typeReflect hi hj (Or.inl ⟨armReflect a,armReflect b⟩)
  · exact typeReflect hi hj (Or.inr ⟨armReflect a,armReflect b⟩)
  · have cap := embSize dive
    change (tag h K i).nodes.length≤(arm 2 h j).nodes.length at cap
    rw [tagSize hi,armSize] at cap; omega
  · have cap := embSize dive
    change (tag h K i).nodes.length≤(arm 2 h (2*K-j)).nodes.length at cap
    rw [tagSize hi,armSize] at cap; omega

theorem itemContains (h K i : Nat) (s : Mono) : Enters (marker 2 (h+1)) (item h K i s) :=
  enterChild _ (pairKids (tag h K i) s) 0 (tagContains ..)

theorem itemAvoid {h K i : Nat} {s : Mono} (small : ¬Enters (marker 2 h) s) :
    ¬Enters (marker 2 (h+2)) (item h K i s) := by
  have p1 := avoidUp (by decide : 0<2) (by omega : h≤h+1) small
  have p2 := avoidUp (by decide : 0<2) (by omega : h≤h+2) small
  intro e
  rcases (binaryRule ..).mp e with ⟨_,a⟩|a|a
  · exact p1 a
  · exact tagAvoid h K i a
  · exact p2 a

theorem itemReflect {h K i j : Nat} {s t : Mono} (hi : i<K) (hj : j<K)
    (small : ¬Enters (marker 2 h) t) (e : Enters (item h K i s) (item h K j t)) :
    i=j ∧ Enters s t := by
  have no := avoidUp (by decide : 0<2) (by omega : h≤h+1) small
  rcases (pairLaw ..).mp e with ⟨tg,p⟩|⟨bad,_⟩|dive|dive
  · exact ⟨tagReflect hi hj tg,p⟩
  · exact False.elim (no (compose (tagContains ..) bad))
  · have cap := embSize dive
    change (item h K i s).nodes.length≤(tag h K j).nodes.length at cap
    rw [itemSize hi,tagSize hj] at cap; omega
  · exact False.elim (no (compose (itemContains ..) dive))

def label (h : Nat) (xs : List Mono) := listCode (marker 2 (h+2)) xs
def outer (h : Nat) (xs : List Mono) := listCode (marker 2 (h+3)) xs

theorem labelAvoid {h : Nat} {xs : List Mono} (safe : ∀ x∈xs, ¬Enters (marker 2 (h+2)) x) :
    ¬Enters (marker 2 (h+3)) (label h xs) := (binaryList (h+2) xs safe).2

theorem outerAvoid {h : Nat} {xs : List Mono} (safe : ∀ x∈xs, ¬Enters (marker 2 (h+3)) x) :
    ¬Enters (marker 2 (h+4)) (outer h xs) := (binaryList (h+3) xs safe).2

#print axioms itemReflect
#print axioms outerAvoid
end BinaryTags
