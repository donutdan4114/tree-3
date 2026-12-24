import TreeThree.SecondActual
import TreeThree.SecondCap

/-! The third move always uses the full allowance. In fact, we can arbitrarily restrict the shapes beyond that allowance. -/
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
variable {Q : Trio → Prop}

theorem cheapReady (a : Opt t Q (x::y::z::xs)) (cheap : cost z ≤ t+1) :
    Ready Match cost (y::z::xs) (t+1) z := by
  intro u m e
  rcases List.mem_cons.mp m with rfl|m
  · exact a.1.2.2.1
  rcases List.mem_cons.mp m with rfl|m
  · exact cheap
  exact (a.1.2.2.2.2.2.1 u m e).elim

theorem thirdCost (r : Rule P b) (a : Opt t P (x::y::z::xs)) : cost z = t+2 := by
  apply le_antisymm a.1.2.2.2.2.1
  by_contra! low
  have eq := SecondMin.suffixUnique r a (.tail _ (.head _)) (cheapReady a (by omega))
  exact a.1.2.2.2.1 z (.head _) (shapeEq.mp eq).1

theorem selectedThird (a : Opt t P (x::y::z::xs)) (p : P w) (eq : cost w = t+3) :
    Present Match (x::y::z::xs) w ↔ ¬ Match x w ∧ ¬ Match y w ∧ ¬ Match z w := by
  have u := a.1.1
  have v := a.1.2.2.1
  have d := a.1.2.2.2.2.1
  constructor
  · rintro ⟨l,m,e,_⟩
    have ge := TrioNext.mono e
    rcases List.mem_cons.mp m with rfl|h
    · omega
    rcases List.mem_cons.mp h with rfl|h
    · omega
    rcases List.mem_cons.mp h with rfl|h
    · omega
    exact ⟨fun k => a.1.2.1 _ (.tail _ (.tail _ h)) (law.trans k e),
      fun k => a.1.2.2.2.1 _ (.tail _ h) (law.trans k e),
      fun k => a.1.2.2.2.2.2.1 _ h (law.trans k e)⟩
  rintro ⟨f,g,h⟩
  have ok : Live P [x,y,z] w := ⟨p,by simp [f,g,h]⟩
  have suf : Opt (t+3) (Live P [x,y,z]) xs := Opt.suffix (pre:=[x,y,z]) a
  obtain ⟨l,m,e,o⟩ := suf.maxed.initial law ok eq.le
  exact ⟨l,.tail _ (.tail _ (.tail _ m)),e,o⟩

private theorem waitOne (p : Play t xs) : Play (t+1) xs := by
  induction xs generalizing t with
  | nil => trivial
  | cons u us ih => exact ⟨p.1.trans (Nat.le_succ _),p.2.1,ih p.2.2⟩

/-- At the floor, two lifts of x escaping z allow z to replace x
and both lifts to be taken before x, gaining a move. -/
theorem thirdSwap (inc : ∀ u, P u → cost u ≤ t+2 → Q u)
    (a : Opt t Q (x::y::z::xs)) (cx : cost x = t) (cz : cost z = t)
    (rich : SecondMin.Rich P z x) : False := by
  obtain ⟨u,v,hu,hv,ne,nu,nv⟩ := rich
  have cu := hu.2.2
  have cv := hv.2.2
  have miss := a.1.2.1 z (.tail _ (.head _))
  have nx : ¬ Match z x := fun e => miss (reverseMatch e (cz.trans cx.symm))
  have tail (w) (m : w ∈ xs) := a.1.2.1 w (.tail _ (.tail _ m))
  have pay : Play t (z::u::v::x::xs) := by
    refine ⟨cz.le,?_,by omega,?_,by omega,?_,by omega,tail,waitOne a.1.2.2.2.2.2.2⟩
    · intro w m
      simp only [List.mem_cons] at m
      rcases m with rfl|rfl|rfl|m
      · exact nu
      · exact nv
      · exact nx
      exact a.1.2.2.2.2.2.1 w m
    · intro w m e
      simp only [List.mem_cons] at m
      rcases m with rfl|rfl|m
      · exact ne e
      · have := TrioNext.mono e
        omega
      exact tail w m (law.trans hu.2.1 e)
    intro w m e
    rcases List.mem_cons.mp m with rfl|m
    · have := TrioNext.mono e
      omega
    exact tail w m (law.trans hv.2.1 e)
  have ok : ∀ w ∈ z::u::v::x::xs, Q w := by
    intro w m
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|rfl|rfl|m
    · exact a.2.1 _ (.tail _ (.tail _ (.head _)))
    · exact inc _ hu.1 (by omega)
    · exact inc _ hv.1 (by omega)
    · exact a.2.1 _ (.head _)
    exact a.2.1 _ (.tail _ (.tail _ (.tail _ m)))
  have := a.2.2 _ pay ok
  simp at this

theorem threeCosts (r : Rule P b) (sub : ∀ u, Q u → P u)
    (inc : ∀ u, P u → cost u ≤ t+2 → Q u) (a : Opt t Q (x::y::z::xs)) :
    cost x = t ∧ cost y = t+1 ∧ cost z = t+2 := by
  obtain ⟨px,py,cx,cy,_⟩ := SecondCap.prefixUnder r sub inc a
  refine ⟨cx,cy,le_antisymm a.1.2.2.2.2.1 ?_⟩
  by_contra! low
  have rz := cheapReady a (by omega)
  have tail := afterOne a
  have m := tail.maxed
  have ry := TagPeak.headReady tail
  have p := tail.2.1 z (.tail _ (.head _))
  have q := tail.2.1 y (.head _)
  have pz := sub z p.1
  have nz := p.2 x (.head _)
  have ny := q.2 x (.head _)
  have notyz := tail.1.2.1 z (.head _)
  have iffLive (u) (pu : P u) (cu : cost u = t+2) (miss : ¬ Match x u) :
      Match z u ↔ Match y u := by
    have liveU := live (inc u pu cu.le) miss
    exact (readyOmission m p (by omega) rz liveU cu).trans
      (readyOmission m q cy.le ry liveU cu).symm
  rcases (show cost z ≤ t+1 by omega).eq_or_lt with eq|lt
  · have e := sameLive r px pz py (by omega) (cy.trans eq.symm) nz ny
      (fun u pu cu => iffLive u pu (by omega))
    exact notyz (shapeEq.mp e).1
  obtain ⟨w,pw,ew,cw⟩ := reachFirst r (live pz nz) (by omega)
  have rich : SecondMin.Rich P x w := by
    rcases ((r.floor px).trans cx.le).eq_or_lt with e|big
    · subst b
      have cz : cost z = t := le_antisymm (by omega) (r.floor pz)
      exact (SecondMin.eitherRich r px pw.1 cx (cw.trans cx) (pw.2 x (.head _))).resolve_right
        (fun g => thirdSwap inc a cx cz (by
          obtain ⟨u,v,hu,hv,d,nu,nv⟩ := g
          have f := reverseMatch ew (cz.trans (cw.trans cx).symm)
          exact ⟨u,v,hu,hv,d,fun h => nu (law.trans f h),fun h => nv (law.trans f h)⟩))
    exact SecondLift.above r pw.1 cw.symm (by omega) (pw.2 x (.head _))
  obtain ⟨u,v,hu,hv,ne,nu,nv⟩ := rich
  have same {l} (h : Lift P w l) (no : ¬ Match x l) : shape y = shape l := by
    apply sameLive r px h.1 py (by rw [h.2.2,cw]) (by rw [h.2.2,cw,cx,cy]) no ny
    intro k pk ck avoid
    have bound := h.2.2
    have g : Live Q [x] k := live (inc _ pk (by omega)) avoid
    exact (readyOmission m (live (inc _ h.1 (by omega)) no) (by omega)
      (fun _ j d => rz _ j (law.trans ew (law.trans h.2.1 d))) g (by omega)).trans
        (readyOmission m q cy.le ry g (by omega)).symm
  exact ne (shapeEq.mp ((same hu nu).symm.trans (same hv nv))).1

theorem thirdActual (play : Play Trio.initial xs) (ok : ∀ z ∈ xs, Three z)
    (len : xs.length = triple Trio.initial) :
    ∃ x y z tail, xs = x::y::z::tail ∧ cost x = Trio.initial ∧
      cost y = Trio.initial+1 ∧ cost z = Trio.initial+2 := by
  have long : 3 ≤ xs.length := by
    rw [len]
    exact le_trans ((show 3 ≤ 6 by decide).trans (Nat.le_add_left _ _)) GuardTriple.actual
  obtain _|⟨x,_|⟨y,_|⟨z,tail⟩⟩⟩ := xs
  · simp at long
  · simp at long
  · simp at long
  have opt := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have r : Rule Three 9 := .inr ⟨rfl,rfl⟩
  exact ⟨x,y,z,tail,rfl,threeCosts r (fun _ h => h) (fun _ h _ => h) opt⟩

#print axioms thirdCost
#print axioms selectedThird
#print axioms thirdSwap
#print axioms threeCosts
#print axioms thirdActual
end TreeThree.Second
end
