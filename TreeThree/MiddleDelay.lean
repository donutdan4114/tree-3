import TreeThree.StarDelay

/-! A second family of forced shapes in uncapped Three. A triple with
the smaller star and two middle arms is postponed, even when one of
those arms is replaced by the next larger star. -/
noncomputable section
namespace TreeThree.MiddleDelay
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (leaves)
open FullCode (full)
open StarHigh (fee)
variable {d n t : Nat} {C D : Tree 1} {pre xs ws : List Trio} {x : Trio}

theorem funds (hd : 6 ≤ d) :
    StarTypes.Funded d n (fee d (n+1)) := by
  have high : (bush d).n ≤ (full d (2*(n+1))).n :=
    ProfileTrees.mono (FullCode.fullIn (by omega : 0 < d) (by omega : 1 ≤ 2*(n+1)))
  rw [bushSize] at high
  have l := Nat.mul_le_mul_right (full d (2*(n+1))).n hd
  have r := Nat.mul_le_mul_left d (show 6 ≤ (full d (2*(n+1))).n by omega)
  unfold StarTypes.Funded StarTypes.factor fee
  rw [bushSize]
  constructor <;> omega

theorem delay (hd : 6 ≤ d) (small : d+1 ≤ 2^48) (ht : d+1 ≤ t)
    (warm : Play t ws) (allowed : ∀ y ∈ ws, Three y)
    (len : 2^(1000*t) ≤ ws.length)
    (stay : ∀ y ∈ ws, StarTypes.Warm (bush d) (bush (d+1)) y)
    (opt : Opt t Three (pre++x::xs)) (k : pre.length < t)
    (cs : C.n ≤ 2*t) (ds : D.n ≤ 2*t)
    (c : ¬ E (bush (d+1)) C) (g : (¬ E (bush (d+1)) D) ∨ E D (bush (d+1))) :
    ¬ Match x ![bush d,C,D] := by
  obtain ⟨budget,long⟩ := StarHigh.pay small ht k len
  have eq : 2*t-1+1 = 2*t := by omega
  have a := FullSize.fit c cs
  have b := g.imp_left fun h => FullSize.fit h ds
  rw [← eq] at a b budget
  apply StarTypes.excludeAt (n:=2*t-1) (by omega) a b (funds hd)
    warm allowed _ long stay opt
  omega

/-- Exclude every early blocker of either target. -/
theorem early (opt : Opt Trio.initial Three (pre++x::xs)) (k : pre.length < Trio.initial)
    (cs : C.n ≤ 2*Trio.initial) (ds : D.n ≤ 2*Trio.initial)
    (c : ¬ E (bush (leaves+1)) C) (g : (¬ E (bush (leaves+1)) D) ∨ E D (bush (leaves+1))) :
    ¬ Match x ![bush leaves,C,D] := by
  obtain ⟨ws,ok,all,len,good⟩ := StarWarm.actual
  exact delay (by decide : 6 ≤ leaves) (by decide) (by decide) ok all len
    (fun _ m => ⟨(good _ m).1,(good _ m).2.2⟩) opt k cs ds c g

/-- Force every affordable eligible target and every eligible shape below it. -/
theorem forced (opt : Opt Trio.initial Three xs) (p : Three x)
    (cs : C.n ≤ 2*Trio.initial) (ds : D.n ≤ 2*Trio.initial)
    (c : ¬ E (bush (leaves+1)) C) (g : (¬ E (bush (leaves+1)) D) ∨ E D (bush (leaves+1)))
    (target : Match x ![bush leaves,C,D]) (fit : cost x ≤ 2*Trio.initial) :
    Profile.Present Match xs x := by
  have live : TrioNext.Live Three (xs.take Trio.initial) x := by
    refine ⟨p,?_⟩
    intro y m h
    obtain ⟨ls,rs,e⟩ := List.append_of_mem m
    have eq : xs = ls ++ y::(rs ++ xs.drop Trio.initial) := by
      conv => lhs; rw [←List.take_append_drop Trio.initial xs,e,List.append_assoc]
      rfl
    have a := congrArg List.length e
    rw [List.length_take,List.length_append,List.length_cons] at a
    exact early (pre:=ls) (xs:=rs ++ xs.drop Trio.initial) (eq ▸ opt) (by omega)
      cs ds c g (TrioNext.law.trans h target)
  have affordable : cost x ≤ Trio.initial+(xs.take Trio.initial).length := by
    have ht : 42 ≤ Trio.initial := by decide
    have := BinaryDelay.reach ht
    have := BinaryDelay.length ht opt
    rw [List.length_take]
    omega
  have e : Opt Trio.initial Three (xs.take Trio.initial ++ xs.drop Trio.initial) := by
    rw [List.take_append_drop]
    exact opt
  obtain ⟨y,m,u,v⟩ := e.suffix.maxed.initial TrioNext.law live affordable
  exact ⟨y,List.mem_of_mem_drop m,u,v⟩

#print axioms funds
#print axioms delay
#print axioms early
#print axioms forced
end TreeThree.MiddleDelay
end
