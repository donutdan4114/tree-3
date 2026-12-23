import TreeThree.CapacityBox
import TreeThree.OpeningOffset

/-! A concrete 196-digit shift in the optimum on the indicated residual.
All arithmetic below is checked by the kernel. -/
namespace TreeThree.Capacity
open GlobalExchange

/-- Evaluate the small lower argument by a falling factorial. Computing
Pascal's triangle up to the upper argument would be prohibitive. -/
def fast (d : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => (fast d h + d).descFactorial d / Nat.factorial d

theorem fast_eq (d h : Nat) : cells d h = fast d h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [cells,fast,ih,Nat.choose_eq_descFactorial_div_factorial]

def quick (d h : Nat) := fast d (h+1)

theorem C_eq (d h : Nat) : C d h = quick d h := fast_eq d (h+1)

theorem amount_eq (d h e k : Nat) : amount d h e k =
    quick d h - quick e h + quick e k := by
  rw [amount,C_eq,C_eq,C_eq]

theorem early_eq (d h e : Nat) : C d h - C e h =
    quick d h - quick e h := by rw [C_eq,C_eq]

def shift : Nat :=
  8646728181026489602610406537158318670928372786737024641130379069394221138489756289944296330853108439746408444630373658868823907541453775859744327673240477427893456613318946575230023494718471251073

theorem shortCount :
    C 3 5 - C 2 5 = 167321084032306100365938146775920 := by
  rw [early_eq]
  decide +kernel

theorem total : amount 3 5 2 10 = shift := by
  rw [amount_eq]
  decide +kernel

theorem digits : 10^195 ≤ shift ∧ shift < 10^196 := by decide +kernel

/-- The two finite parts are exhausted in that order. The residual
whose zeros are all leaves starts with the enlarged budget. -/
theorem certified : peak 365 (Region 3 5 2 10) =
    shift + peak (365 + shift) Leaves := by
  rw [←total]
  apply rectangleJump (by decide) (by decide) (by decide)
  rw [shortCount]
  decide +kernel

open StandardTree BinaryNative ProfileTrees
open NativeAddresses (above)
open Small (Bi hit edge edge_iff path path_iff fan three_iff)
open Opening (after)
open OpeningOffset (D)

variable {d h e k : Nat} {T : Bi}

theorem Rectangle.rootOnly (x : Rectangle d h T) (i : Fin T.n) (zero : T.colour i = 0) :
    i = (top T).root := by
  by_contra ne
  obtain ⟨j,child,ji⟩ := branchExists (above T i) (Ne.symm ne)
  let b : Branch (top T) := ⟨j,child⟩
  have sub : Below ⟨T,i⟩ (pointAt (top T) b) :=
    ⟨⟨id,fun a => trans ji a,fun _ _ eq => eq,fun _ => rfl,fun _ _ => rfl⟩⟩
  have bad : T.colour i = 1 := (Box.closed _ _ sub (x.2.2 b)).colour
  rw [zero] at bad
  contradiction

theorem Rectangle.eligible (x : Rectangle d h T) : after hit D T := by
  refine ⟨fun all => ?_,fun bad => ?_,fun bad => ?_⟩
  · have h : (0 : Fin 2) = 1 := x.1.symm.trans (all _)
    contradiction
  · obtain ⟨i,j,hi,hj,_,ne⟩ := edge_iff.mp bad
    exact ne ((x.rootOnly i hi).trans (x.rootOnly j hj).symm)
  · obtain ⟨i,j,k,hi,_,_,ij,ik,_,meet⟩ := three_iff.mp bad
    change T.meet j k = i at meet
    have eq := x.rootOnly i hi
    rw [eq] at ij ik meet
    obtain ⟨a,ha,aj⟩ := branchExists (above T j) ij.2
    obtain ⟨b,hb,bk⟩ := branchExists (above T k) ik.2
    let p := top T
    let u : Branch p := ⟨a,ha⟩
    let v : Branch p := ⟨b,hb⟩
    have one (i : Branch p) : (NativeChildren.index p i).val = 0 := by
      have l := (NativeChildren.index p i).isLt
      have s : (branches p).length = 1 := x.2.1
      omega
    have same : NativeChildren.index p u = NativeChildren.index p v :=
      Fin.ext ((one u).trans (one v).symm)
    have ab : a=b := congrArg Subtype.val
      ((NativeChildren.getIndex p u).symm.trans
        ((congrArg (branches p).get same).trans (NativeChildren.getIndex p v)))
    have ak : Anc T a k := ab.symm ▸ bk
    have topa := glb aj ak
    rw [meet] at topa
    exact ha.2.1 (anti ha.1 topa)

theorem Rectangle.miss (x : Rectangle d h T) : ¬ E (path 1 0 1) T := by
  intro cmp
  obtain ⟨i,j,_,_,z,_,ij,_⟩ := path_iff.mp cmp
  have below : Anc T j i := by rw [x.rootOnly j z]; exact above T i
  exact ij.2 (anti ij.1 below)

theorem Region.eligible (a : Region d h e k T) : after hit D T := by
  rcases a with x|x|x
  · exact x.eligible
  · exact x.eligible
  · refine ⟨x.1,x.2.1,fun bad => ?_⟩
    obtain ⟨i,j,_,hi,hj,_,ij,_⟩ := three_iff.mp bad
    exact x.2.2 (edge_iff.mpr ⟨i,j,hi,hj,ij⟩)

theorem Region.miss (a : Region d h e k T) : ¬ E (path 1 0 1) T := by
  rcases a with x|x|x
  · exact x.miss
  · exact x.miss
  · intro cmp
    obtain ⟨_,j,k,_,hj,hk,_,jk⟩ := path_iff.mp cmp
    exact x.2.2 (edge_iff.mpr ⟨j,k,hj,hk,jk⟩)

/-- Any 361-move D prefix consisting of supertrees of 101 leaves room
for this full shift followed by the terminal-zero game. -/
theorem replay (xs : List Bi) (legal : TreeResearch.TreeLegal 4 xs)
    (ok : ∀ x ∈ xs, after hit D x) (mixed : ∀ x ∈ xs, E (path 1 0 1) x)
    (len : xs.length = 361) :
    361 + (shift + peak (365 + shift) Leaves) ≤ Opening.score hit D := by
  obtain ⟨ys,l,p,m⟩ := (peakSpec 365 (Region 3 5 2 10)).1
  have tail : TreeResearch.TreeLegal (4+xs.length) ys := by rw [len]; exact l
  have both := DecimalExchange.join legal tail
    (fun x hx y hy cmp => (p _ hy).miss (law.trans (mixed x hx) cmp))
  have bound := (peakSpec 4 (after hit D)).2 _ both (fun x hx =>
    (List.mem_append.mp hx).elim (ok x) (fun h => (p x h).eligible))
  rwa [List.length_append,len,m,certified] at bound

#print axioms total
#print axioms certified
#print axioms replay

end TreeThree.Capacity
