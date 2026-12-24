import TreeThree.PairStartSupply

/-! Two units above the pair minimum already force the split. -/
noncomputable section
namespace TreeThree.PairStart
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open MiddleCut (Pairs bTop literal)
open MiddleSingle (Large Single Tall tall line)
open RayShape (chain chainSize)
open StarWarm (graft price reflect noLarger)

theorem delayed (eq : k = leaves-1) (big : 3*(k+3)+2 ≤ s)
    (opt : Opt s (Pairs k) (pre++y::xs)) (single : Single k y) :
    5*(k+3)+5 ≤ s+pre.length := by
  by_contra! small
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨D,g,d⟩ := single.view
  have sub := TrioNext.Opt.suffix (pre:=pre) (tail:=y::xs) opt
  obtain ⟨ws,play,n,h⟩ := run eq
  have size := (TrioNext.mono g.2).trans sub.1.1
  obtain ⟨ys,p,len,l⟩ := MiddleSingle.replay hk d size sub.1.2.2
    (fun v m => (sub.2.1 v (.tail _ m)).1)
    (fun v m e => sub.1.2.1 v m (TrioNext.law.trans g.1 e))
    (r:=s+ws.length) (by omega)
  have joined := DecimalExchange.join (relax play big) p
    (fun u i v j e => (l v j).1.2 ((h u i).2.map e))
  have cap := opt.2.2 _ joined (List.forall_mem_append.mpr
    ⟨fun u i => (h u i).1,fun v j => (l v j).1.1⟩)
  rw [List.length_append,len,List.length_append,List.length_cons] at cap
  omega

theorem split (eq : k = leaves-1) (big : 3*(k+3)+2 ≤ s) (opt : Opt s (Pairs k) xs) :
    ∃ pre tail, xs = pre++tail ∧ Opt s (Large k) pre ∧
      Opt (s+pre.length) (Single k) tail := by
  have hk : 6 ≤ k := by subst k; decide
  apply TrioCutOpt.cut (H:=Tall k) (fun a b => a.map b) (MiddleSingle.expand hk) opt
  rintro pre y rest rfl prior miss z m a
  have sub := TrioNext.Opt.suffix (pre:=pre) (tail:=y::rest) opt
  have h := delayed eq big opt ⟨(sub.2.1 _ (.head _)).1,miss⟩
  exact MiddleSingle.affordable hk h prior sub miss (sub.2.1 _ (.tail _ m)) a

theorem factor (eq : k = leaves-1) (big : 3*(k+3)+2 ≤ s) (opt : Opt s (Pairs k) xs) :
    ∃ m, Trio.Maximum (Large k) s m ∧
      xs.length = m + peak (s+m-2*(k+3)) (mid k) := by
  obtain ⟨pre,tail,rfl,l,r⟩ := split eq big opt
  exact ⟨pre.length,⟨⟨_,l.1,l.2.1,rfl⟩,l.2.2⟩,by
    rw [List.length_append,MiddleSingle.length (by subst k; decide : 6 ≤ k) r]⟩

#print axioms delayed
#print axioms split
#print axioms factor
end TreeThree.PairStart
end
