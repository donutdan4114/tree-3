import TreeThree.SecondMinSwap

/-! Recovery of the first two moves from the selected shapes two costs
higher, including starts at the minimum allowances 7 and 9. -/
noncomputable section
namespace TreeThree.SecondMin
open TreeResearch TrioNext TagTail
open QuadPhase (Trio Match cost)
open Profile (Ready)
open TagPeak (Lift)
open Second (Outside selected shadow firstOut secondOut secondCost)
open scoped Classical
variable {x y z u v : Trio} {xs ys : List Trio} {P : Trio → Prop} {b t : Nat}

/-- At the minimum start, exchange rules out the exceptional case where
all but one of the extensions of a rival first move have been blocked. -/
theorem root (r : Rule P b) (opt : Opt t P (x::y::xs)) (pz : P z) (cz : cost z = t) :
    Outside P (t+2) (x::y::xs) z ↔ shape x = shape z := by
  rcases ((r.floor pz).trans cz.le).eq_or_lt with eq|big
  · subst b
    constructor
    · intro out
      have cx := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
      by_cases e : Match x z
      · exact shapeEq.mpr ⟨e,reverseMatch e (cx.trans cz.symm)⟩
      have rich := (eitherRich r (opt.2.1 _ (.head _)) pz cx cz e).resolve_right
        (noSwap r opt pz cz e out)
      obtain ⟨a,c,ha,hc,ne,f,g⟩ := rich
      have chosen {w} (h : Lift P z w) (avoid : ¬ Match x w) : shape y = shape w :=
        ((shadow r opt h.1 (h.2.2.trans (congrArg (·+1) cz))).mp
          (out.up h.2.1)).resolve_left avoid
      exact (ne (shapeEq.mp ((chosen ha f).symm.trans (chosen hc g))).1).elim
    exact fun e => (firstOut opt).up (shapeEq.mp e).1
  exact Second.root r big opt pz cz

/-- The only ready shape in the continuation after x is its first move. -/
theorem suffixUnique (r : Rule P b) (opt : Opt t P (x::y::xs))
    (mem : z ∈ y::xs) (rz : Ready Match cost (y::xs) (t+1) z) :
    shape y = shape z := by
  have p := (Second.afterOne opt).2.1 _ mem
  have out : Outside P (t+2) (x::y::xs) z := by
    rintro a _ ca ⟨w,m,f,_⟩ h
    have := TrioNext.mono f
    rcases List.mem_cons.mp m with rfl|m
    · have := opt.1.1
      omega
    have := rz w m (law.trans h f)
    omega
  have cz : cost z = t+1 := by
    apply le_antisymm (rz z mem (law.refl _))
    by_contra! low
    have cx := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
    obtain ⟨w,pw,e,cw⟩ := Second.reachFirst r p (by omega)
    have eq := (root r opt pw.1 (cw.trans cx)).mp (out.up e)
    exact pw.2 _ (.head _) (shapeEq.mp eq).1
  exact ((shadow r opt p.1 cz).mp out).resolve_left (p.2 _ (.head _))

theorem twoReady (r : Rule P b) (opt : Opt t P (x::y::xs)) :
    Profile.number Match cost (x::y::xs) (t+1) = 2 := by
  have first : Ready Match cost (x::y::xs) (t+1) x :=
    fun a m f => (TagPeak.headReady opt a m f).trans (Nat.le_succ _)
  have second : Ready Match cost (x::y::xs) (t+1) y := by
    intro a m f
    rcases List.mem_cons.mp m with rfl|m
    · exact opt.1.1.trans (Nat.le_succ _)
    exact TagPeak.headReady (Second.afterOne opt) _ m f
  have no : xs.countP (fun v => decide (Ready Match cost (x::y::xs) (t+1) v)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z h e
    have rz : Ready Match cost (y::xs) (t+1) z :=
      fun a m f => of_decide_eq_true e a (.tail _ m) f
    have l := suffixUnique r opt (.tail _ h) rz
    exact opt.1.2.2.2.1 z h (shapeEq.mp l).1
  unfold Profile.number
  rw [List.countP_cons,List.countP_cons,no]
  simp [first,second]

theorem opening (r : Rule P b)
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
  have first := (root r a (c.2.1 _ (.head _))
    (TagPeak.full r c.maxed (.head _) (TagPeak.headReady c))).mp (back (firstOut c))
  have no : ¬ Match x v := fun e => c.1.2.1 v (.head _) (law.trans (shapeEq.mp first).2 e)
  exact ⟨first,((shadow r a (c.2.1 _ (.tail _ (.head _))) (secondCost r c)).mp
    (back (secondOut c))).resolve_left no⟩

#print axioms root
#print axioms suffixUnique
#print axioms twoReady
#print axioms opening
end TreeThree.SecondMin
end
