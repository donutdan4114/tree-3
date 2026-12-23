import TreeThree.SevenClocks

/-! A replay for a seventh move, allowing one exceptional tree to
be moved into the fixed prefix. Low and marked terms may interleave. -/
namespace TreeThree.LeafReplay
open TreeResearch GlobalExchange
open NativeBranches FundingShapes EJ
open DModel (Obj raw view)
open Small (E hit)
open T5 (Setup Good pair)
open DGoal (Eligible)
open PayloadCode (Free)

variable {p q Y T : Small.Bi} {a z y X : Bi} {i j : Fin 2}
  {k d t : Nat} {α : Type} {old code : α → Bi} {low : Bi → Bi}
  {front : List Bi} {xs : List Small.Bi}

def Double (z : Bi) (T : Small.Bi) := Same (pair z z) (raw (view T))

theorem trim (P : Small.Bi → Prop) (a : ∀ T, P T → Opening.after hit OpeningHC.D T)
    (z : Bi) (k : Nat) (ok : TreeLegal t xs) (all : ∀ T ∈ xs, P T) :
    ∃ ys, TreeLegal (t+k) ys ∧ xs.length ≤ ys.length+k ∧
      ∀ T ∈ ys, (T ∈ xs ∧ P T) ∧ ¬ (1 ≤ k ∧ Double z T) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,Nat.zero_le _,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    have post := fun U (m : U ∈ xs) => all U (.tail _ m)
    by_cases e : 1 ≤ k ∧ Double z T
    · refine ⟨xs,relax ok.2.2 (Nat.add_le_add_left e.1 _),?_,fun U m => ⟨⟨.tail _ m,post _ m⟩,?_⟩⟩
      · rw [List.length_cons]; omega
      rintro ⟨_,b⟩
      exact ok.2.1 U m (ProfileTrees.law.trans (DModel.original (a T h)).1
        (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into e.2.2 b.1))
          (DModel.original (a U (post _ m))).2))
    obtain ⟨ys,good,l,mem⟩ := ih (t:=t+1) ok.2.2 post
    refine ⟨T::ys,⟨ok.1.trans (Nat.le_add_right _ _),?_,by rw [show t+k+1=t+1+k by omega]; exact good⟩,
      by simp only [List.length_cons]; omega,?_⟩
    · intro U m
      exact ok.2.1 U (mem _ m).1.1
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨⟨.head _,h⟩,e⟩
    exact ⟨⟨.tail _ (mem U m).1.1,(mem U m).1.2⟩,(mem U m).2⟩

structure Rules (p q : Small.Bi) (a z y : Bi) (i j : Fin 2) (k d : Nat)
    (front : List Bi) {α : Type} (old code : α → Bi) (low : Bi → Bi) : Prop where
  setup : Setup p q a z y
  step : Fifth.Follow p (real (unary B y))
  rev : E p (real (unary B a))
  room : 8+k+d ≤ 5+front.length
  play : Legal Enters (fun t => t.nodes.length) 5 front
  prefixOK : ∀ {X}, X ∈ front → Good a X ∧ Enters z X
  prefixSep : ∀ {X}, X ∈ front → ∀ u, ¬ Enters X (code u)
  classify : ∀ {x : Obj}, Free p x → Free (real (unary B y)) x → ¬ Enters (T5.high z) (raw x) →
    ¬ Enters (SixClass.twoSides z i j) (raw x) → Enters z (raw x) →
    (1 ≤ k ∧ Same (pair z z) (raw x)) ∨ ∃ u, Same (old u) (raw x)
  fee : ∀ u, (code u).nodes.length ≤ (old u).nodes.length + d
  mark : ∀ u, Enters z (code u)
  good : ∀ u, Good a (old u) → Eligible p (real (code u))
  reflect : ∀ u v, Enters (code u) (code v) → Enters (old u) (old v)
  price : ∀ A, (low A).nodes.length ≤ A.nodes.length + d
  avoid : ∀ {A}, ¬ Enters z A → ¬ Enters z (low A)
  eligible : ∀ {A}, Good a A → Eligible p (real (low A))
  cancel : ∀ {A D}, Enters (low A) (low D) → Enters A D
  cross : ∀ {A} u, Has A → Enters (low A) (code u) → Enters A (old u)

def Image (z : Bi) (old code : α → Bi) (low : Bi → Bi) (x : Obj) (V : Bi) :=
  (¬ Enters z (raw x) ∧ V = low (raw x)) ∨
  ∃ u, Same (old u) (raw x) ∧ V = code u

variable (r : Rules p q a z y i j k d front old code low)

include r

theorem represent (h : Seven.permit hit p (real (unary B y)) z i j T)
    (no : ¬ (1 ≤ k ∧ Double z T)) : ∃ V, Image z old code low (view T) V := by
  have back := (DModel.original h.1.1.1.1).2
  by_cases has : Enters z (raw (view T))
  · rcases r.classify (x:=view T)
      (fun e => h.1.1.1.2 (ProfileTrees.law.trans e back))
      (fun e => h.1.1.2 (ProfileTrees.law.trans e back))
      (fun e => h.1.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back))
      (fun e => h.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back)) has with e|⟨u,h⟩
    · exact (no e).elim
    exact ⟨_,.inr ⟨u,h,rfl⟩⟩
  exact ⟨_,.inl ⟨has,rfl⟩⟩

theorem reflect {x u : Obj} {A D : Bi} (h : Image z old code low x A)
    (g : Image z old code low u D) (mem : Has (raw x)) (e : Enters A D) :
    Enters (raw x) (raw u) := by
  rcases h with ⟨_,rfl⟩|⟨v,h,rfl⟩ <;> rcases g with ⟨n,rfl⟩|⟨w,g,rfl⟩
  · exact r.cancel e
  · exact into (r.cross w mem e) g.1
  · exact (r.avoid n (into (r.mark v) e)).elim
  exact into h.2 (into (r.reflect v w e) g.1)

theorem valid {A : Bi} (h : Image z old code low (view T) A) (g : Eligible p T) :
    A.nodes.length ≤ T.n+d ∧ Eligible p (real A) ∧ ∀ X ∈ front, ¬ Enters X A := by
  have good := SixCode.pull r.rev g
  rw [←DModel.size g.1]
  rcases h with ⟨n,rfl⟩|⟨v,h,rfl⟩
  · exact ⟨r.price _,r.eligible good,fun _ m e => r.avoid n (into (r.prefixOK m).2 e)⟩
  exact ⟨(r.fee v).trans (Nat.add_le_add_right (EChain.mono h.1) d),
    r.good v ⟨fun e => good.1 (into e h.1),fun e => good.2.1 (into e h.1),
      fun e => good.2.2 (into e h.1)⟩,fun _ m => r.prefixSep m v⟩

theorem replay (ok : TreeLegal t xs)
    (all : ∀ T ∈ xs, Seven.permit hit p (real (unary B y)) z i j T ∧ ¬ (1 ≤ k ∧ Double z T)) :
    ∃ vs : List Bi, Legal Enters (fun t => t.nodes.length) (t+d) vs ∧ vs.length = xs.length ∧
      ∀ V ∈ vs, Eligible p (real V) ∧ (∀ X ∈ front, ¬ Enters X V) ∧
        ∃ T ∈ xs, Image z old code low (view T) V := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨h,n⟩ := all T (.head _)
    obtain ⟨V,hv⟩ := represent r h n
    obtain ⟨fee,el,sep⟩ := valid r hv h.1.1.1
    obtain ⟨vs,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨V::vs,⟨fee.trans (Nat.add_le_add_right ok.1 _),?_,?_⟩,by simp [len],?_⟩
    · intro U m e
      obtain ⟨D,mD,hD⟩ := (each U m).2.2
      have cmp := reflect r hv hD (DModel.mark h.1.1.1.1) e
      exact ok.2.1 _ mD (ProfileTrees.law.trans (DModel.original h.1.1.1.1).1
        (ProfileTrees.law.trans ((NativeBranches.exact ..).mp cmp)
          (DModel.original (all D (.tail _ mD)).1.1.1.1.1).2))
    · rw [show t+d+1=t+1+d by omega]
      exact leg
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨el,sep,T,.head _,hv⟩
    obtain ⟨a,b,D,n,l⟩ := each U m
    exact ⟨a,b,D,.tail _ n,l⟩

theorem bound :
    front.length + SevenClocks.value hit p (real (unary B y)) z i j ≤ DFour.residual p + k := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 8 (Seven.permit hit p (real (unary B y)) z i j)).1
  obtain ⟨ys,h,l,post⟩ := trim _ (fun _ m => m.1.1.1.1) z k ok all
  obtain ⟨vs,leg,lv,each⟩ := replay r h (fun T m => ⟨(post T m).1.2,(post T m).2⟩)
  have init : TreeLegal 5 (front.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) r.play
  have after : TreeLegal (5+(front.map real).length) (vs.map real) := by
    rw [List.length_map]
    exact transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _)
      (relax leg r.room)
  have joined := DecimalExchange.join init after (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨D,j,rfl⟩ := List.mem_map.mp n
    exact (each D j).2.1 _ h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 5 (Eligible p)).2 _ joined (by
    intro X m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨U,n,rfl⟩ := List.mem_map.mp h
      obtain ⟨g,e⟩ := r.prefixOK n
      exact (T5.readyAt r.setup g e).1
    obtain ⟨U,n,rfl⟩ := List.mem_map.mp h
    exact (each _ n).1)
  change _ ≤ DFour.residual p at cap
  change xs.length = SevenClocks.value hit p (real (unary B y)) z i j at len
  rw [List.length_append,List.length_map,List.length_map,lv] at cap
  omega

#print axioms bound
end TreeThree.LeafReplay
