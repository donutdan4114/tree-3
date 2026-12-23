import TreeThree.TwoCoordEnd

/-! Every longest play has the same sequence of vertex counts from turn z. -/
namespace TreeThree.TwoCoord
open TreeResearch OrdinaryQuadrant
open Phase (z countdown)
open FriedmanOrderBridge (TREE)
open MultiOrder (mono)

def size (x : Cell) := weight x+2

private theorem lineSizes {b e : Bool} {u v : Cell} (sum : u.1+u.2=v.1+v.2)
    (m : Nat) :
    (line (arm b u) m).map size = (line (arm e v) m).map size := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [line,line,List.map_cons,List.map_cons,ih]
    congr 1
    cases b <;> cases e <;> simp [size,weight,arm] <;> omega

theorem walkSizes {a b : List Bool} (len : a.length=b.length) (t : Nat) :
    (walk t a).map size = (walk t b).map size := by
  induction a generalizing b t with
  | nil =>
    have := List.length_eq_zero_iff.mp len.symm
    subst b
    rfl
  | cons c a ih =>
    cases b with
    | nil => simp at len
    | cons e b =>
      have h := Nat.succ.inj len
      have sum := (countSum a).trans (h.trans (countSum b).symm)
      rw [walk,walk,List.map_append,List.map_append,ih h,lineSizes (b:=c) (e:=e) sum]

theorem historySizes {a b : List Bool} (len : a.length=b.length) :
    (history a).map size=(history b).map size := by
  rw [history,history,List.map_cons,List.map_cons,walkSizes len]
  have x := countSum a
  have y := countSum b
  congr 1
  unfold size weight
  omega

noncomputable def sizes (r : Nat) :=
  (history (List.replicate (z r-3) true)).map size ++ countdown (2^(z r-1))

theorem fixedSizes {r : Nat} {xs : List (TreeResearch.Tree (r+3))}
    (legal : TreeLegal 1 xs) (opt : xs.length = TREE (r+3)) :
    (xs.drop (z r-1)).map Tree.n = sizes r := by
  obtain ⟨colour,cells,⟨pre,b,c,rfl,start,allow,coords,_,_,paths⟩,m⟩ := every legal opt
  obtain ⟨bs,h,rfl⟩ := List.mem_map.mp m
  have sum : b.map Tree.n = (history bs).map size := by
    rw [←coords,List.map_map]
    exact List.map_congr_left (fun x hx => readSize (allow x hx))
  have map : Tree.n ∘ mono colour = Tree.n := rfl
  have len : bs.length = (List.replicate (z r-3) true).length :=
    (wordsMem.mp h).trans (List.length_replicate ..).symm
  rw [show z r-1=pre.length by omega,List.drop_left,List.map_map,map,List.map_append,
    paths,sum,historySizes len]
  rfl

/-- The two possible final lines, one along each axis. -/
theorem finalLines (r : Nat) : endings r 1 =
    [line (fun i => (i,0)) (2^(z r-2)-1), line (fun i => (0,i)) (2^(z r-2)-1)] := by
  have big := large r
  have := linearPow (z r-2)
  have e : span r 1+1=2^(z r-2)-1 := by unfold span; rw [show z r-1-1=z r-2 by omega]; omega
  have f : arm false (0,0) = fun i => (i,0) := by funext i; simp [arm]
  have g : arm true (0,0) = fun i => (0,i) := by funext i; simp [arm]
  simp only [endings,words,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    walk,counts,e,f,g,List.append_nil]

#print axioms fixedSizes
#print axioms finalLines
end TreeThree.TwoCoord
