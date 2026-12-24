import TreeThree.SecondReady
import TreeThree.SecondBetween

/-! Recover both initial shapes from the layer two costs higher. -/
noncomputable section
namespace TreeThree.Second
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}

/-- The candidate is below no selected shape of the indicated cost. -/
def Outside (P : Trio → Prop) (s : Nat) (xs : List Trio) (z : Trio) :=
  ∀ a, P a → cost a = s → Present Match xs a → ¬ Match z a

theorem Outside.up (h : Outside P s xs z) (e : Match z w) :
    Outside P s xs w := fun _ p c m g => h _ p c m (law.trans e g)

theorem Outside.ready (r : Rule P b) (m : Maxed Match cost P t xs)
    (pz : P z) (cz : cost z = s) (h : Outside P (s+1) xs z) :
    Ready Match cost xs s z := by
  intro a mem g
  by_contra! high
  obtain ⟨v,f,e⟩ := between r pz (m.2.1 _ mem) g (cz.trans_lt high)
  exact h v f.1 (f.2.2.trans (congrArg (·+1) cz))
    (m.downward law TrioNext.mono f.1 mem e) f.2.1

theorem selected (opt : Opt t P (x::y::xs)) (pz : P z) (c : cost z = t+2) :
    Present Match (x::y::xs) z ↔ ¬ Match x z ∧ ¬ Match y z := by
  have first := opt.1.1
  have second := opt.1.2.2.1
  constructor
  · rintro ⟨a,m,e,_⟩
    have ge := TrioNext.mono e
    rcases List.mem_cons.mp m with rfl|h
    · omega
    rcases List.mem_cons.mp h with rfl|h
    · omega
    exact ⟨fun k => opt.1.2.1 _ (.tail _ h) (law.trans k e),
      fun k => opt.1.2.2.2.1 _ h (law.trans k e)⟩
  rintro ⟨h,g⟩
  have l : Live P [x,y] z := ⟨pz,by simp [h,g]⟩
  have suffix : Opt (t+2) (Live P [x,y]) xs := Opt.suffix (pre:=[x,y]) opt
  obtain ⟨a,m,e,f⟩ := suffix.maxed.initial law l c.le
  exact ⟨a,.tail _ (.tail _ m),e,f⟩

theorem firstOut (opt : Opt t P (x::y::xs)) : Outside P (t+2) (x::y::xs) x :=
  fun _ p c m => ((selected opt p c).mp m).1

theorem secondOut (opt : Opt t P (x::y::xs)) : Outside P (t+2) (x::y::xs) y :=
  fun _ p c m => ((selected opt p c).mp m).2

/-- The missing part of the downward shadow is exactly the upper
neighbourhood of the first move together with the second move. -/
theorem shadow (r : Rule P b) (opt : Opt t P (x::y::xs))
    (pz : P z) (cz : cost z = t+1) :
    Outside P (t+2) (x::y::xs) z ↔ Match x z ∨ shape y = shape z := by
  constructor
  · intro out
    by_cases no : Match x z
    · exact Or.inl no
    have eq := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
    have a := afterOne opt
    have ready := out.ready r opt.maxed pz cz
    exact Or.inr (uniqueFull r (opt.2.1 _ (.head _)) eq a.maxed (live pz no) cz
      (fun u mem => ready u (.tail _ mem)) (a.2.1 _ (.head _)) (secondCost r opt)
      (TagPeak.headReady a))
  rintro (e|e)
  · exact (firstOut opt).up e
  exact (secondOut opt).up (shapeEq.mp e).1

theorem root (r : Rule P b) (big : b < t) (opt : Opt t P (x::y::xs))
    (pz : P z) (cz : cost z = t) :
    Outside P (t+2) (x::y::xs) z ↔ shape x = shape z := by
  constructor
  · intro out
    have eq := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
    by_cases e : Match x z
    · exact shapeEq.mpr ⟨e,reverseMatch e (eq.trans cz.symm)⟩
    obtain ⟨a,c,ha,hc,ne,f,g⟩ := SecondLift.above r pz (eq.trans cz.symm) (by omega) e
    have chosen {u} (h : Lift P z u) (avoid : ¬ Match x u) : shape y = shape u :=
      ((shadow r opt h.1 (h.2.2.trans (congrArg (·+1) cz))).mp
        (out.up h.2.1)).resolve_left avoid
    exact (ne (shapeEq.mp ((chosen ha f).symm.trans (chosen hc g))).1).elim
  exact fun e => (firstOut opt).up (shapeEq.mp e).1

variable {u v : Trio}

theorem opening (r : Rule P b) (big : b < t)
    (a : Opt t P (x::y::xs)) (c : Opt t P (u::v::ys)) :
    shape x = shape u ∧ shape y = shape v ↔
      TagPeak.SameNext P (t+1) (x::y::xs) (u::v::ys) := by
  constructor
  · rintro ⟨e,f⟩ z p d
    rw [selected a p d,selected c p d]
    have flip {i j k} (h : shape i = shape j) : Match i k ↔ Match j k :=
      ⟨law.trans (shapeEq.mp h).2,law.trans (shapeEq.mp h).1⟩
    rw [flip e,flip f]
  intro same
  have back {z} (miss : Outside P (t+2) (u::v::ys) z) :
      Outside P (t+2) (x::y::xs) z :=
    fun q p d h => miss q p d ((same q p d).mp h)
  have first := (root r big a (c.2.1 _ (.head _))
    (TagPeak.full r c.maxed (.head _) (TagPeak.headReady c))).mp (back (firstOut c))
  have no : ¬ Match x v := fun e => c.1.2.1 v (.head _) (law.trans (shapeEq.mp first).2 e)
  exact ⟨first,((shadow r a (c.2.1 _ (.tail _ (.head _))) (secondCost r c)).mp
    (back (secondOut c))).resolve_left no⟩

#print axioms Outside.ready
#print axioms selected
#print axioms shadow
#print axioms root
#print axioms opening
end TreeThree.Second
end
