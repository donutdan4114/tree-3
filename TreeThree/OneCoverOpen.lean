import TreeThree.OneCoverStart

/-! One spare unit forces an upper of size h+1 together with both
minimum middle arms. If this upper enters every larger-than-minimum
upper, the entire remaining game is exactly one fixed row. -/
noncomputable section
namespace TreeThree.OneCover
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}

theorem opening (eq : k = leaves-1) (a : Class k L P) (budget : s = L.n+2*(k+3)+1)
    (big : Enough k s) (opt : Opt s (Game k P) xs) :
    ∃ x tail W, xs = x::tail ∧ LeastUpper.Cover L P W ∧ Both x ![W,J k,J k] := by
  cases xs with
  | nil =>
    obtain ⟨ys,p,h,len⟩ := a.start (by subst k; decide : 6 ≤ k) (ys:=[]) trivial (by simp)
    rw [←budget] at p
    have := opt.2.2 ys p h
    simp [len] at this
  | cons x xs =>
    obtain ⟨W,T,V,g,w,t,v⟩ := opt.2.1 x (.head _)
    have cap := opt.1.1
    rw [g.price] at cap
    have l := (a.good w).2
    have hn := ProfileTrees.mono l
    have tn := ProfileTrees.mono t.1
    have vn := ProfileTrees.mono v.1
    have js := jSize k
    by_cases m : W.n ≤ L.n
    · have r := TrioNext.reverse l (by omega)
      by_cases u : T.n ≤ k+3
      · have b := TrioNext.reverse t.1 (by omega)
        exact (exclude eq a budget big opt v
          ⟨TrioNext.law.trans g.1 (MixOrder.vec r b (ProfileTrees.law.refl _)),
           TrioNext.law.trans (MixOrder.vec l t.1 (ProfileTrees.law.refl _)) g.2⟩).elim
      have b := TrioNext.reverse v.1 (by omega)
      exact (exclude eq a budget big opt t
        ⟨TrioNext.law.trans g.1 (MixOrder.either r (.inr ⟨ProfileTrees.law.refl _,b⟩)),
          TrioNext.law.trans (MixOrder.either l (.inr ⟨v.1,ProfileTrees.law.refl _⟩)) g.2⟩).elim
    have b := TrioNext.reverse t.1 (by omega)
    have c := TrioNext.reverse v.1 (by omega)
    exact ⟨x,xs,W,rfl,⟨w,by omega⟩,
      TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) b c),
      TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) t.1 v.1) g.2⟩

theorem rest (a : Class k L P) (w : LeastUpper.Cover L P W)
    (g : Both x ![W,J k,J k]) :
    Live (Game k P) [x] = Game k (fun U => P U ∧ ¬ E W U) := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨U,T,V,h,u,t,v⟩,miss⟩
    exact ⟨_,_,_,h,⟨u,fun e => miss _ (.head _)
      (TrioNext.law.trans g.1 (TrioNext.law.trans (MixOrder.vec e t.1 v.1) h.2))⟩,t,v⟩
  rintro ⟨U,T,V,h,⟨u,m⟩,t,v⟩
  refine ⟨⟨_,_,_,h,u,t,v⟩,?_⟩
  intro z i e
  rw [List.mem_singleton.mp i] at e
  exact m (((MarkedCut.order (a.good w.1).1 t v).mp
    (TrioNext.law.trans g.2 (TrioNext.law.trans e h.1))).1)

theorem reduce (eq : k = leaves-1) (a : Class k L P) (budget : s = L.n+2*(k+3)+1)
    (big : Enough k s) (opt : Opt s (Game k P) xs) :
    ∃ x tail W, xs = x::tail ∧ LeastUpper.Cover L P W ∧ Both x ![W,J k,J k] ∧
      Opt (s+1) (Game k (fun U => P U ∧ ¬ E W U)) tail := by
  obtain ⟨x,tail,W,rfl,w,g⟩ := opening eq a budget big opt
  have t := TrioNext.Opt.suffix (pre:=[x]) (tail:=tail) opt
  rw [rest a w g] at t
  exact ⟨x,tail,W,rfl,w,g,t⟩

#print axioms opening
#print axioms rest
#print axioms reduce
end TreeThree.OneCover
end
