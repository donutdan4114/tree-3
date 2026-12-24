import TreeThree.FanCode

/-! Stretch a coded suffix with distinct unary paddings in descending order. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

open BinaryFunding (convert width variants members legal)
variable {rest : List (Tree 1)}

theorem replay (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d)
    (code : Codes d j h T) (play : TreeLegal (h+1) rest)
    (ok : ∀ x ∈ rest, Domain d T (present x)) :
    ∃ ys, TreeLegal (rate h*(h+2)) ys ∧ ys.length = rate h*rest.length ∧
      ∀ y ∈ ys, classAt d j y ∧ below d j y := by
  obtain ⟨f,p,r⟩ := code
  let A := {x : Tree 1 // Domain d T (present x)}
  let g (x : A) := f (present x.val)
  let block (x : A) := variants (g x) (rate h)
  obtain ⟨rs,map,good⟩ := convert play ok
  have z := CompilerCore.blockReplay (R:=fun x y : A => E x.val y.val)
      (S:=fun x y : Tree 1 => E x y) (cost:=fun x => x.val.n) (mass:=Tree.n)
      (rate h) block (fun x => width ..) (by
        intro x i fit
        change x.val.n ≤ i at fit
        apply legal
        have cost := (p _ x.property).2.2.2
        rw [NativeAddresses.size] at cost
        have q := Nat.mul_le_mul_left (rate h) fit
        change (g x).nodes.length + rate h ≤ _
        rw [Nat.mul_succ]; unfold g; omega) (by
        intro x y B inB C inC e
        obtain ⟨u,_,rfl⟩ := members inB
        obtain ⟨v,_,rfl⟩ := members inC
        have a := compose (MarkerRank.intoStem u (g x)) ((NativeBranches.exact ..).mpr e)
        exact RayShape.convertE.mp (r _ _ x.property y.property
          (peel (p _ x.property).2.2.1 a))) good
  have count := congrArg List.length map
  simp only [List.length_map] at count
  refine ⟨rs.flatMap block,z.1,by rw [z.2,count],?_⟩
  intro y i
  obtain ⟨x,_,a⟩ := List.mem_flatMap.mp i
  obtain ⟨k,_,rfl⟩ := members a
  exact allowed hj le ((p _ x.property).1.pad hd k)
    (compose (p _ x.property).2.1 (MarkerRank.intoStem _ _))

#print axioms replay
end TreeThree.FanCut
end
