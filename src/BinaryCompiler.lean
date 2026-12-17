import BinaryBudget
namespace BinaryCompiler
open StandardTree NativeChildren NativeBranches NativeComb CompilerMarkers
open BinarySpine BinaryClassification BinaryBudget

/-- With H fixed globally, each recursive payload has room to pay for its
attachment to its parent. The recursive theorem below constructs this data. -/
structure Compilation (H : Nat) (p : TreePoint) where
  code : TreePoint → Mono
  branching : ∀ t, ∃ x y, code t=pair x y
  binary : ∀ t, ¬Below p t → BinaryCode (code t)
  rank : ∀ t, ¬Below p t → ¬Enters (marker 2 (level p+4)) (code t)
  reflects : ∀ s t, ¬Below p s → ¬Below p t → Enters (code s) (code t) → Below s t
  size : ∀ t, ¬Below p t → (code t).nodes.length+edge H≤unit H*mass t

abbrev Children (H : Nat) (p : TreePoint) := (i : Branch p) → Compilation H (pointAt p i)
def Missing (p t : TreePoint) (i : Branch t) := ∃ r : Branch p, ¬Below (pointAt p r) (pointAt t i)

noncomputable def token {p : TreePoint} (rec : Children H p) (t : TreePoint) (i : Branch t) : Mono := by
  classical exact if h : Missing p t i then
    BinaryTags.item (level p) 2 (index p h.choose).val ((rec h.choose).code (pointAt t i))
    else leaf

noncomputable def frameCode {p : TreePoint} (rec : Children H p) (t : TreePoint) : Mono :=
  BinaryTags.label (level p) ((sides p t).map (token rec t))

noncomputable def assembled {p : TreePoint} (rec : Children H p) (t : TreePoint) : Mono :=
  BinaryTags.outer (level p) ((spine (next p) t).map (frameCode rec))

private theorem tokenRank {p t : TreePoint} (rec : Children H p) {i : Branch t} (h : Missing p t i) :
    ¬Enters (marker 2 (level p+2)) (token rec t i) := by
  classical
  simp only [token,dif_pos h]
  exact BinaryTags.itemAvoid (MarkerRank.avoidUp (by decide : 0<2) (childLevel p h.choose)
    ((rec h.choose).rank _ h.choose_spec))

private theorem tokenBinary {p t : TreePoint} (rec : Children H p) {i : Branch t} (h : Missing p t i) :
    BinaryCode (token rec t i) := by
  classical simp only [token,dif_pos h]; exact binaryItem _ _ _ ((rec h.choose).binary _ h.choose_spec)

private theorem tagLt {p : TreePoint} (b : IsBinary p) (r : Branch p) : (index p r).val<2 :=
  Nat.lt_of_lt_of_le (index p r).isLt (BinaryClassification.atRoot p b)

private theorem tokenReflect {p s t : TreePoint} (rec : Children H p) (bin : IsBinary p)
    {i : Branch s} {j : Branch t} (a : Missing p s i) (b : Missing p t j)
    (emb : Enters (token rec s i) (token rec t j)) : Below (pointAt s i) (pointAt t j) := by
  classical
  simp only [token,dif_pos a,dif_pos b] at emb
  have safe := MarkerRank.avoidUp (by decide : 0<2) (childLevel p b.choose) ((rec b.choose).rank _ b.choose_spec)
  obtain ⟨label,cmp⟩ := BinaryTags.itemReflect (tagLt bin _) (tagLt bin _) safe emb
  have eq := indexInj p label
  exact (rec a.choose).reflects _ _ a.choose_spec (by rw [eq]; exact b.choose_spec) (by
    rw [eq]; rw [eq] at cmp; exact cmp)

private theorem mappedPositions {α β γ : Type} {R : γ → γ → Prop} (f : α → γ) (g : β → γ)
    (xs : List α) (ys : List β) (sub : NativeWQO.Sub R (xs.map f) (ys.map g)) :
    ∃ v : Fin xs.length → Fin ys.length, (∀ i j, v i=v j → i=j) ∧
      ∀ i, R (f (xs.get i)) (g (ys.get (v i))) := by
  obtain ⟨u,inj,rel⟩ := subPositions sub
  let source (i : Fin xs.length) : Fin (xs.map f).length := ⟨i.val,by simp [i.isLt]⟩
  let v (i : Fin xs.length) : Fin ys.length := ⟨(u (source i)).val,by simpa using (u (source i)).isLt⟩
  refine ⟨v,?_,?_⟩
  · intro i j eq
    have eqv : (v i).val=(v j).val := congrArg Fin.val eq
    have same : u (source i)=u (source j) := Fin.ext eqv
    exact Fin.ext (congrArg (fun z : Fin (xs.map f).length => z.val) (inj _ _ same))
  intro i
  simpa only [List.get_eq_getElem,List.getElem_map] using rel (source i)

private theorem missingSide {p t : TreePoint} (b : IsBinary p) (avoid : ¬Below p t) (i : Branch t)
    (mem : i∈sides p t) : Missing p t i := offSpine b avoid i ((memSides i).mp mem)

private theorem frameReflect {p s t : TreePoint} (rec : Children H p) (b : IsBinary p)
    (a : ¬Below p s) (c : ¬Below p t) (e : Enters (frameCode rec s) (frameCode rec t)) :
    Frame (next p) s t := by
  have sub := listReflect (marker 2 (level p+2)) _ _ (by
    intro y hy; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact tokenRank rec (missingSide b c i hi)) e
  let xs := sides p s
  let ys := sides p t
  obtain ⟨g,inj,comp⟩ := mappedPositions (token rec s) (token rec t) xs ys sub
  have seek (i : Side (next p) s) := List.get_of_mem ((memSides i.val).mpr i.property)
  let ix (i : Side (next p) s) : Fin xs.length := (seek i).choose
  have src (i) : xs.get (ix i)=i.val := (seek i).choose_spec
  let dst (i : Side (next p) s) : Side (next p) t :=
    ⟨ys.get (g (ix i)),(memSides _).mp (ys.get_mem _)⟩
  refine ⟨dst,?_,?_⟩
  · intro i j eq
    have same : g (ix i)=g (ix j) := getInj (sidesNodup p t) (congrArg Subtype.val eq)
    exact Subtype.ext ((src i).symm.trans ((congrArg xs.get (inj _ _ same)).trans (src j)))
  · intro i
    have cmp := comp (ix i); rw [src] at cmp
    exact tokenReflect rec b (offSpine b a _ i.property) (offSpine b c _ (dst i).property) cmp

private theorem frameRank {p t : TreePoint} (rec : Children H p) (b : IsBinary p) (no : ¬Below p t) :
    ¬Enters (marker 2 (level p+3)) (frameCode rec t) := by
  apply BinaryTags.labelAvoid; intro x hx
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hx
  exact tokenRank rec (missingSide b no i mem)

private theorem reflection {p s t : TreePoint} (rec : Children H p) (b : IsBinary p)
    (a : ¬Below p s) (c : ¬Below p t) (emb : Enters (assembled rec s) (assembled rec t)) : Below s t := by
  apply recover (next p)
  have matching := listReflect (marker 2 (level p+3)) _ _ (by
    intro z hz; obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hz
    exact frameRank rec b (spineAvoid _ _ _ c x mem)) emb
  exact strengthen (pullSub _ matching) (fun x hx y hy e =>
    frameReflect rec b (spineAvoid _ _ _ a _ hx) (spineAvoid _ _ _ c _ hy) e)

private theorem rank {p t : TreePoint} (rec : Children H p) (b : IsBinary p) (no : ¬Below p t) :
    ¬Enters (marker 2 (level p+4)) (assembled rec t) := by
  apply BinaryTags.outerAvoid; intro x hx
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
  exact frameRank rec b (spineAvoid _ _ _ no y mem)

private theorem binary {p t : TreePoint} (rec : Children H p) (b : IsBinary p) (no : ¬Below p t) :
    BinaryCode (assembled rec t) := by
  apply BinaryBudget.binaryList (binaryMarker _); intro x hx
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hx
  apply BinaryBudget.binaryList (binaryMarker _); intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact tokenBinary rec (missingSide b (spineAvoid _ _ _ no z mem) i hi)

private theorem tokenCost {p t : TreePoint} (rec : Children H p) (b : IsBinary p)
    (limit : mass p≤H) {i : Branch t} (h : Missing p t i) :
    1+(token rec t i).nodes.length≤unit H*mass (pointAt t i) := by
  classical simp only [token,dif_pos h]
  rw [BinaryTags.itemSize (tagLt b _)]
  have budget := (rec h.choose).size _ h.choose_spec
  have mark := boundedMarker limit (by omega : level p≤level p+4)
  unfold edge at budget; omega

private theorem frameCost {p t : TreePoint} (rec : Children H p) (b : IsBinary p)
    (limit : mass p≤H) (no : ¬Below p t) : (frameCode rec t).nodes.length≤
      bar H+unit H*((sides p t).map (fun i => mass (pointAt t i))).sum := by
  have localBudget := listCharge (xs:=sides p t) (marker 2 (level p+2)) (token rec t)
    (fun i => mass (pointAt t i)) (unit H) (fun i m => tokenCost rec b limit (missingSide b no i m))
  exact Nat.le_trans localBudget (Nat.add_le_add_right (boundedMarker limit (by omega)) _)

private theorem estimate {p : TreePoint} (rec : Children H p) (b : IsBinary p)
    (limit : mass p≤H) (t : TreePoint) (no : ¬Below p t) :
    (assembled rec t).nodes.length+edge H≤unit H*mass t := by
  have fc := frameCost rec b limit no
  have sizes := sideSplit (p:=p) (t:=t)
  have out := boundedMarker limit (by omega : level p+3≤level p+4)
  change (listCode _ ((spine _ t).map _)).nodes.length+_≤_
  rw [unfoldSpine,List.map_cons,listCode,sizePair]
  cases ht : next p t with
  | none =>
    simp only [rest,ht,List.map_nil,listCode]
    simp only [ht,Option.elim_none,Nat.add_zero] at sizes
    rw [sizes,Nat.mul_add,Nat.mul_one]
    have enough : 1+bar H+bar H+edge H≤unit H := by unfold unit; omega
    omega
  | some j =>
    simp only [rest,ht]
    change 1+(frameCode rec t).nodes.length+(assembled rec (pointAt t j)).nodes.length+edge H≤_
    have child := estimate rec b limit (pointAt t j) (avoidChild no j)
    simp only [ht,Option.elim_some] at sizes
    rw [sizes,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have enough : 1+bar H≤unit H := by unfold unit; omega
    omega
termination_by mass t
decreasing_by exact smaller ..

private noncomputable def assemble {p : TreePoint} (rec : Children H p) (b : IsBinary p)
    (limit : mass p≤H) : Compilation H p where
  code := assembled rec
  branching t := by
    unfold assembled BinaryTags.outer; rw [unfoldSpine,List.map_cons,listCode]; exact ⟨_,_,rfl⟩
  binary _ := binary rec b
  rank _ := rank rec b
  reflects _ _ := reflection rec b
  size t := estimate rec b limit t

noncomputable def compile (H : Nat) (p : TreePoint) (b : IsBinary p) (limit : mass p≤H) :
    Compilation H p :=
  assemble (fun i => compile H (pointAt p i) (binaryChild b i) (Nat.le_trans (Nat.le_of_lt (smaller p i)) limit)) b limit
termination_by mass p
decreasing_by exact smaller ..

#print axioms compile
end BinaryCompiler
