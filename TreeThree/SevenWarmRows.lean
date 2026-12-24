import TreeThree.SevenTargetTypes
import TreeThree.PrefixReplay

/-! Use one fixed upper tag for a short row and the full payload.
The two strict middle arms in the earlier moves prevent their entry
into the long row, whose last arm has minimum size. -/
noncomputable section
namespace TreeThree.SevenWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush chain bushSize upSize upIn)
open QuadPhase (Trio Play Match cost)
open StarWarm (A B X J opening graft high price smallNo noSmall
  more short shortSize shortPlay mapped leaves noLarger noStem)
open SevenTarget (Good)
open MixedWarm (Kit)
variable {k : Nat} {C P Q D N T U V W : Tree 1} {F : Tree 1 → Tree 1} {x y : Trio}

/-- The initial move has two upper arms. In each later move, the
unique upper arm occurs at zero and is a prescribed tag. -/
structure Tagged (k : Nat) (C P Q T : Tree 1) (x : Trio) : Prop where
  safe : Good k C P Q x
  upper : E (B k) T
  tag : x 0 = T
  fixed : ∀ i, E (B k) (x i) → i=0

theorem Tagged.first (h : Tagged k C P Q T x) : ¬ Match (opening k) x := by
  rintro ⟨p,inj,g⟩
  exact (by decide : (1:Fin 3) ≠ 2)
    (inj ((h.fixed _ (g 1)).trans (h.fixed _ (g 2)).symm))

theorem Tagged.separate (h : Tagged k C P Q T x) (g : Tagged k C P Q U y)
    (miss : ¬ E T U) : ¬ Match x y := by
  rintro ⟨p,_,r⟩
  have e := r 0
  rw [h.tag] at e
  rw [g.fixed _ (ProfileTrees.law.trans h.upper e),g.tag] at e
  exact miss e

theorem tagged (top : E (B k) T) (has : E (bush (k+3)) T ∨ E P T ∨ E Q T)
    (ch : E (A k) C) (left : E C U) (right : E (A k) V)
    (a : ¬ E (B k) U) (b : ¬ E (B k) V) : Tagged k C P Q T ![T,U,V] := by
  refine ⟨⟨?_,.inr ⟨0,1,by decide,has,left⟩⟩,top,rfl,?_⟩
  · intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact ProfileTrees.law.trans (StarWarm.fitsA k) top
    · exact ProfileTrees.law.trans ch left
    exact right
  intro i e
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · rfl
  · exact (a e).elim
  exact (b e).elim

theorem smaller (k : Nat) : ¬ E (B k) (A k) :=
  smallNo (by rw [A,bushSize]; omega)

private theorem strict (l : (A k).n < U.n) (r : (A k).n < V.n) (top : E (B k) Q) :
    ¬ Match ![Q,U,V] ![Q,W,A k] := by
  rintro ⟨f,inj,h⟩
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj 2
  have g := h i
  rw [hi] at g
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact smaller k (ProfileTrees.law.trans top g)
  · exact noSmall l g
  exact noSmall r g

private theorem lastCancel (h : Match ![Q,C,U] ![Q,C,V]) : E U V := by
  have eq (T) : ![Q,C,T] = TagTail.put ![Q,C,C] 2 T := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq U,eq V] at h
  exact Second.putCancel h

private theorem midCancel (h : Match ![Q,U,W] ![Q,V,W]) : E U V := by
  have eq (T) : ![Q,T,W] = TagTail.put ![Q,Q,W] 1 T := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq U,eq V] at h
  exact Second.putCancel h

private def small (k : Nat) (Q C W : Tree 1) : Trio := ![Q,C,graft k W]
private def large (k : Nat) (Q : Tree 1) (F : Tree 1 → Tree 1) (V : Tree 1) : Trio :=
  ![Q,F V,A k]

private theorem smallPlay (p : Kit k C N D F) (Q : Tree 1) :
    Play (Q.n+2*k+6+1) (short.map (small k Q C)) := by
  refine mapped (i:=Q.n+2*k+4) (f:=small k Q C)
    (fun h => StarWarm.reflect (lastCancel h)) ?_ shortPlay (by omega)
  intro W
  change Q.n+C.n+(graft k W).n ≤ _
  rw [price,p.ms]
  omega

private theorem largePlay (p : Kit k C N D F) (Q : Tree 1) {us} (ok : TreeLegal 7 us) :
    Play (Q.n+2*k+6+1+(short.map (small k Q C)).length) (us.map (large k Q F)) := by
  refine mapped (i:=Q.n+2*k+4) (f:=large k Q F)
    (fun h => p.cancel _ _ (midCancel h)) ?_ ok ?_
  · intro V
    change Q.n+(F V).n+(A k).n ≤ _
    rw [A,bushSize]
    have := p.fee V
    omega
  rw [List.length_map,show short.length = 4 by rfl]
  omega

theorem rows (hk : 6 ≤ k) (p : Kit k C N D F) (top : E (B k) Q) (P : Tree 1) :
    ∃ ws, Play (Q.n+2*k+6) ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ x ∈ ws, Tagged k C P Q Q x := by
  obtain ⟨us,ok,len,low⟩ := StarWarm.payload
  have miss (V) (m : V ∈ us) : ¬ E (A k) V :=
    fun e => (low _ m).2 (ProfileTrees.law.trans (more (by omega : 7 ≤ k+1)) e)
  have lowW (W) (m : W ∈ short) : ¬ E (A k) W :=
    smallNo (by have := (shortSize m).2; omega)
  have big : (A k).n < C.n := by rw [A,bushSize,p.ms]; omega
  let tail := short.map (small k Q C) ++ us.map (large k Q F)
  have play : Play (Q.n+2*k+6+1) tail := by
    apply DecimalExchange.join (smallPlay p Q) (largePlay p Q ok)
    intro x m y n
    obtain ⟨W,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨V,_,rfl⟩ := List.mem_map.mp n
    exact strict big (V:=graft k W)
      (by rw [price,A,bushSize]; have := (shortSize w).1; omega) top
  have h : E (bush (k+3)) Q ∨ E P Q ∨ E Q Q := .inr (.inr (ProfileTrees.law.refl _))
  refine ⟨![Q,C,X k]::tail,⟨?_,?_,play⟩,?_,?_⟩
  · change Q.n+C.n+(X k).n ≤ _
    rw [p.ms,X,A,upSize,bushSize]
    omega
  · intro x m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨W,w,rfl⟩ := List.mem_map.mp l
      exact fun e => noStem (lowW _ w) (lastCancel e)
    obtain ⟨V,_,rfl⟩ := List.mem_map.mp r
    exact strict big (V:=X k) (by rw [X,upSize]; omega) top
  · unfold tail
    rw [List.length_cons,List.length_append,List.length_map,List.length_map]
    omega
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact tagged top h p.mh (ProfileTrees.law.refl _) (upIn _) p.bm (StarWarm.notBX k)
  rcases List.mem_append.mp m with l|r
  · obtain ⟨W,w,rfl⟩ := List.mem_map.mp l
    exact tagged top h p.mh (ProfileTrees.law.refl _) (high _ _) p.bm (noLarger (lowW _ w))
  obtain ⟨V,v,rfl⟩ := List.mem_map.mp r
  exact tagged top h p.mh (p.hit _ (low _ v).1) (ProfileTrees.law.refl _)
    (p.ban _ (miss _ v)) (smaller k)

#print axioms Tagged.first
#print axioms Tagged.separate
#print axioms tagged
#print axioms smaller
#print axioms rows
end TreeThree.SevenWarm
end
