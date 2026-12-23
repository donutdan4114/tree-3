import TreeThree.TwoCoordCount
import TreeThree.PhasePaths

/-! Transfer the duplicate-free list of optimal coordinate histories
to the one-fork layer of the actual tree game, with arbitrary vertex names. -/
namespace TreeThree.TwoCoord
open TreeResearch GlobalExchange OrdinaryQuadrant
open Fixed (layer)
open Phase (Block Best)
open StandardTree (Permit)
open FinalLines (comp)
open scoped Classical

def shape (x : Cell) := OneFork.Shape.fork x.1 x.2
noncomputable def render (x : Cell) := NativeEndgame.realize (shape x)

theorem represented {x : Tree 1} (ok : layer 1 x) :
    ∃ v, NativeEndgame.Represents x (shape v) := by
  obtain ⟨⟨i,ys⟩,rep,h⟩ := ok
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show ys.length=1 from h)
  exact ⟨(i,j),Phase.nativeSingle.mpr rep⟩

noncomputable def read (x : Tree 1) : Cell :=
  if h : layer 1 x then (represented h).choose else (0,0)

theorem readSpec {x : Tree 1} (ok : layer 1 x) :
    NativeEndgame.Represents x (shape (read x)) := by
  rw [read,dif_pos ok]
  exact (represented ok).choose_spec

theorem order (v w : Cell) :
    Nonempty (Embedding (render v) (render w)) ↔ below v w :=
  NativeEndgame.order (shape v) (shape w)

theorem renderLayer (v : Cell) : layer 1 (render v) := by
  have h : NativeEndgame.Represents (render v) (shape v) :=
    ⟨rfl,⟨NativeEndgame.idEmb _⟩,⟨NativeEndgame.idEmb _⟩⟩
  exact ⟨_,Phase.nativeSingle.mp h,rfl⟩

theorem inverse (v : Cell) : read (render v) = v := by
  have h := readSpec (renderLayer v)
  have a := (order v (read (render v))).mp h.2.1
  have b := (order (read (render v)) v).mp h.2.2
  exact Prod.ext (Nat.le_antisymm b.1 a.1) (Nat.le_antisymm b.2 a.2)

theorem shapeUnique {x y : Tree 1} (a : layer 1 x) (b : layer 1 y) :
    read x = read y ↔ Nonempty (Embedding x y) ∧ Nonempty (Embedding y x) := by
  have hx := readSpec a
  have hy := readSpec b
  constructor
  · intro h
    rw [h] at hx
    exact ⟨comp hx.2.1 hy.2.2,comp hy.2.1 hx.2.2⟩
  rintro ⟨f,g⟩
  have u := (order (read x) (read y)).mp (comp hx.2.2 (comp f hy.2.1))
  have v := (order (read y) (read x)).mp (comp hy.2.2 (comp g hx.2.1))
  exact Prod.ext (Nat.le_antisymm u.1 v.1) (Nat.le_antisymm u.2 v.2)

theorem readSize {x : Tree 1} (ok : layer 1 x) : x.n = weight (read x)+2 := by
  rw [(readSpec ok).1,NativeEndgame.cost,shape,OneFork.weight,weight]
  omega

theorem readPlay {xs : List (Tree 1)} {w : Nat} (play : TreeLegal (w+2) xs)
    (allow : Permit (layer 1) xs) : Play w (xs.map read) := by
  induction xs generalizing w with
  | nil => trivial
  | cons x xs ih =>
    have h := allow x (.head _)
    have cap := play.1
    rw [readSize h] at cap
    refine ⟨Nat.le_of_add_le_add_right cap,?_,ih (w:=w+1) ?_ (fun z m => allow z (.tail _ m))⟩
    · intro y hy e
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact play.2.1 z hz (comp (readSpec h).2.1
        (comp ((order _ _).mpr e) (readSpec (allow z (.tail _ hz))).2.2))
    rw [show w+1+2=w+2+1 by omega]
    exact play.2.2

theorem renderPlay {xs : List Cell} {w : Nat} (play : Play w xs) :
    TreeLegal (w+2) (xs.map render) := by
  induction xs generalizing w with
  | nil => trivial
  | cons x xs ih =>
    have cap := play.1
    rw [List.map_cons]
    refine ⟨?_,?_,?_⟩
    · rw [readSize (renderLayer x),inverse]
      exact Nat.add_le_add_right cap _
    · intro y hy e
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact play.2.1 z hz ((order _ _).mp e)
    rw [show w+2+1=w+1+2 by omega]
    exact ih play.2.2

theorem renderBlock {d : Nat} {xs : List Cell} (h : Optimal d xs) :
    Block (d+3) (layer 1) (xs.map render) := by
  have ok : TreeLegal (d+3) (xs.map render) := renderPlay h.1
  have allowed : Permit (layer 1) (xs.map render) := by
    intro x m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact renderLayer v
  apply Phase.layerBlock _ (by omega)
  refine ⟨ok,allowed,Nat.le_antisymm ((peakSpec _ _).2 _ ok allowed) ?_⟩
  obtain ⟨ys,play,perm,len⟩ := (peakSpec (d+3) (layer 1)).1
  have bound := allUpper (readPlay (w:=d+1) play perm)
  rw [List.length_map] at bound ⊢
  have eq := h.2
  rw [Nat.pow_succ,Nat.pow_succ] at eq
  omega

theorem blockCount (d : Nat) :
    (histories d).Nodup ∧ (histories d).length=2^d ∧
      ∀ xs, xs ∈ histories d ↔
        ∃ ys, Block (d+3) (layer 1) ys ∧ ys.map read = xs := by
  obtain ⟨no,len,all⟩ := count d
  refine ⟨no,len,?_⟩
  intro xs
  rw [all]
  constructor
  · intro h
    refine ⟨xs.map render,renderBlock h,?_⟩
    rw [List.map_map]
    simp [Function.comp_def,inverse]
  rintro ⟨ys,opt,rfl⟩
  have good := readPlay (w:=d+1) opt.1.1 opt.1.2.1
  refine ⟨good,?_⟩
  obtain ⟨examplePlay,play,eq⟩ := (OrdinaryQuadrant.exactClock (d+1)).1
  have alt := renderBlock (d:=d) (xs:=examplePlay) ⟨play,eq⟩
  have len' := alt.1.2.2
  rw [List.length_map] at len' ⊢
  rw [opt.1.2.2,←len']
  exact eq

#print axioms shapeUnique
#print axioms blockCount
end TreeThree.TwoCoord
