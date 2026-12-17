import ColourWarmup
import Funding
namespace ColourOrder
open TreeResearch StandardTree FundingShapes FundingTail GlobalExchange
def Only (c : Fin 2) (T : Tree 2) := ∀ i, T.colour i=c

theorem eitherColour (i : Fin 2) : i=B ∨ i=C := by
  rcases i with ⟨v,h⟩
  rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem marked {T : Tree 2} : ¬Only C T ↔ hasB T := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Classical.not_forall.mp h
    exact ⟨x,(eitherColour _).resolve_right hx⟩
  · rintro ⟨x,h⟩ m
    exact (by decide : B≠C) (h.symm.trans (m x))

theorem ideal (T U : Tree 2) (e : Nonempty (Embedding T U)) (m : Only C U) : Only C T := by
  obtain ⟨f⟩ := e
  exact fun i => (f.label i).symm.trans (m _)

def ink (k i : Fin 2) : Fin 2 := if i=k then B else C
theorem inkInj (k : Fin 2) : ∀ {i j}, ink k i=ink k j → i=j := by
  intro i j
  rcases eitherColour k with rfl|rfl <;> rcases eitherColour i with rfl|rfl <;>
    rcases eitherColour j with rfl|rfl <;> decide
def paint (k : Fin 2) (T : Tree 2) := OpeningEquivalence.labels T (fun i => ink k (T.colour i))
theorem paintLegal {t k} {xs : List (Tree 2)} (good : TreeLegal t xs) :
    TreeLegal t (xs.map (paint k)) :=
  TreeResearch.transfer (paint k) (fun ⟨f⟩ => ⟨⟨f.f,f.inj,fun x => inkInj k (f.label x),f.infimum⟩⟩)
    (fun _ => Nat.le_refl _) good

theorem orientation {t} (xs : List (Tree 2)) (good : TreeLegal t xs) :
    ∃ ys, TreeLegal t ys ∧ ys.length=xs.length ∧
      (Permit hasB ys ∨ ∃ pre y rest, ys=pre++y::rest ∧ Permit hasB pre ∧
        (∃ p∈pre, Only B p) ∧ Only C y) := by
  classical
  obtain ⟨as,tail,rfl,none,last⟩ := splitAt (fun T => ∃ k, Only k T) xs
  rcases last with rfl|⟨p,bs,rfl,k,m⟩
  · exact ⟨_,good,rfl,Or.inl (by
      intro T ht
      exact marked.mp (fun h => none T (by simpa using ht) ⟨C,h⟩))⟩
  let f := paint k
  have a : Permit hasB (as.map f) := by
    intro T ht
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp ht
    apply Classical.byContradiction
    intro neg
    apply none S hs
    let i : Fin S.n := ⟨0,S.nonempty⟩
    refine ⟨S.colour i,fun j => inkInj k ?_⟩
    have pure : Only C (f S) := Classical.byContradiction (fun h => neg (marked.mp h))
    exact (pure j).trans (pure i).symm
  have bp : Only B (f p) := fun j => by change ink k (p.colour j)=B; simp [ink,m j]
  have present : hasB (f p) := ⟨⟨0,p.nonempty⟩,bp _⟩
  have total := paintLegal (k:=k) good
  obtain ⟨gap,post,cut,between,next⟩ := splitAt (Only C) (bs.map f)
  let pre := as.map f++(f p)::gap
  have eq : (as++p::bs).map f=pre++post := by
    simp only [List.map_append,List.map_cons,pre,List.append_assoc,List.cons_append,cut]
  have allowed : Permit hasB pre := by
    intro T ht
    rcases List.mem_append.mp ht with ha|hb
    · exact a T ha
    · rcases List.mem_cons.mp hb with rfl|hh
      · exact present
      · exact marked.mp (between T hh)
  refine ⟨_,total,List.length_map _,?_⟩
  change Permit hasB ((as++p::bs).map f) ∨ _
  rw [eq]
  rcases next with rfl|⟨y,rest,rfl,hy⟩
  · exact Or.inl (by simpa using allowed)
  · exact Or.inr ⟨pre,y,rest,rfl,allowed,⟨f p,List.mem_append_right _ (by simp),bp⟩,hy⟩

theorem purePeak (t : Nat) :
    peak t (Inside (fun _ : Tree 2 => True) (Only C))=peak t (fun _ : Tree 1 => True) := by
  obtain ⟨⟨xs,legal,pr,len⟩,bound⟩ := peakSpec t (Inside (fun _ : Tree 2 => True) (Only C))
  obtain ⟨⟨ys,ok,_,size⟩,cap⟩ := peakSpec t (fun _ : Tree 1 => True)
  apply Nat.le_antisymm
  · obtain ⟨zs,v,h⟩ := (OpeningEquivalence.history B xs t).mp ⟨legal,fun T ht i same =>
      (by decide : B≠C) (same.symm.trans ((pr T ht).2 i))⟩
    have lim := cap zs v (fun _ _ => trivial)
    have := congrArg List.length h
    simp only [List.length_map] at this
    omega
  · obtain ⟨v,absent⟩ := (OpeningEquivalence.history B _ t).mpr ⟨ys,ok,rfl⟩
    have lim := bound _ v (fun T ht => ⟨trivial,fun i => (eitherColour _).resolve_left (absent T ht i)⟩)
    simp only [List.length_map] at lim
    omega

theorem outside : Outside (fun _ : Tree 2 => True) (Only C)=hasB := by
  funext T
  apply propext
  exact ⟨fun h => marked.mp h.2,fun h => ⟨trivial,marked.mpr h⟩⟩

#print axioms orientation
#print axioms purePeak
end ColourOrder
