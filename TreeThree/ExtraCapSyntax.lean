import TreeThree.TrimBound

/-! Extend the projection argument of TrimProjection to compare two
Trim calculations. Extra tags and a free product coordinate are harmless. -/
namespace TreeThree.ExtraCap.Syntax
open Upper
open Trim (cuts bags roots root_cases Split bound_le_iff)

def Zero (c : Code) := ∃ x, Valid c x ∧ cost x = 0 ∧ Emb x x

inductive Fits : Code → Code → Prop where
  | empty {p} : Fits .empty p
  | unit : Fits .unit .unit
  | sum {a b c d} : Fits a c → Fits b d → Fits (.sum a b) (.sum c d)
  | prod {a b c d} : Fits a c → Fits b d → Fits (.prod a b) (.prod c d)
  | bag {a b} : Fits a b → Fits (.bag a) (.bag b)
  | tree {a b xs ys} : Fits a b → Across Fits xs ys → Fits (.tree a xs) (.tree b ys)
  | addLeft {a b c} : Fits a b → Fits a (.sum b c)
  | addRight {a b c} : Fits a c → Fits a (.sum b c)
  | free {a b c} : Zero b → Fits a c → Fits a (.prod b c)

abbrev Slots := Across Fits

private theorem fromIndex {xs ys : List Code} (len : xs.length = ys.length)
    (atI : ∀ i, i < xs.length → Fits (xs[i]?.getD .empty) (ys[i]?.getD .empty)) :
    Slots xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Slots,Across.nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact .cons (atI 0 (Nat.succ_pos _))
        (ih (Nat.succ.inj len) (fun i h => atI (i+1) (Nat.succ_lt_succ h)))

private theorem atIndex {xs ys : List Code} (h : Slots xs ys) (i : Nat) :
    Fits (xs[i]?.getD .empty) (ys[i]?.getD .empty) := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (h.len ▸ hi : i < ys.length)]
    exact h.get ⟨i,hi⟩
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  exact .empty

private theorem filling {a b xs ys vs ws} (g : Fits a b) (old : Slots xs ys) (sub : Slots vs ws) :
    Slots (fill a xs vs) (fill b ys ws) := by
  refine fromIndex (by simp only [length_fill,old.len,sub.len]) ?_
  intro i hi
  rw [length_fill] at hi
  rw [get_fill a xs vs i hi,get_fill b ys ws i (by rwa [←old.len,←sub.len])]
  simp only [Option.getD_some,fillAt]
  have h := atIndex old i
  by_cases hv : i < vs.length
  · have hw : i < ws.length := by rwa [←sub.len]
    rw [List.getElem?_eq_getElem hv,List.getElem?_eq_getElem hw]
    exact .sum h (.prod g (.bag (sub.get ⟨i,hv⟩)))
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hv),
    List.getElem?_eq_none (by rw [←sub.len]; omega : ws.length ≤ i)]
  exact h

private theorem separate {lo b hi ys} (h : Slots (lo ++ b :: hi) ys) :
    ∃ pre d post, ys = pre ++ d::post ∧ Slots lo pre ∧ Fits b d ∧ Slots hi post := by
  induction lo generalizing ys with
  | nil =>
    cases h with
    | cons g rest => exact ⟨[],_,_,rfl,.nil,g,rest⟩
  | cons x xs ih =>
    cases h with
    | cons g rest =>
      obtain ⟨pre,d,post,rfl,k,l,m⟩ := ih rest
      exact ⟨_::pre,d,post,rfl,.cons g k,l,m⟩

private theorem concat {as bs xs ys} (h : Slots as bs) (k : Slots xs ys) :
    Slots (as ++ xs) (bs ++ ys) := by
  induction h with
  | nil => exact k
  | cons g _ ih => exact .cons g ih

def Maps (_a : Code) (s : Split) (v : Split) := Fits s.1 v.1 ∧ Fits s.2 v.2

private theorem bagsFits {a vs ws} (h : Across (Maps a) vs ws) :
    Fits (bags vs) (bags ws) := by
  induction h with
  | nil => exact .empty
  | @cons s v vs ws m _ ih =>
    cases s
    cases v
    exact .sum (.bag m.1) (.prod m.2 ih)

private theorem onlyFirst {a vs ws} (h : Across (Maps a) vs ws) :
    Slots (vs.map Prod.fst) (ws.map Prod.fst) := by
  induction h with
  | nil => exact .nil
  | cons m _ ih => exact .cons m.1 ih

private theorem poolMap {a : Code} {f : Nat → List Split} {g : Nat → List Split} {n vs}
    (m : vs ∈ Joint.pool f n) (step : ∀ i, ∀ s ∈ f i, ∃ v ∈ g i, Maps a s v) :
    ∃ ws ∈ Joint.pool g n, Across (Maps a) vs ws := by
  induction vs generalizing n with
  | nil => exact ⟨[],Joint.nil_mem ..,.nil⟩
  | cons s vs ih =>
    obtain ⟨i,pos,le,h,rest⟩ := Joint.cons_mem.mp m
    obtain ⟨v,k,ok⟩ := step i s h
    obtain ⟨ws,mem,all⟩ := ih rest
    exact ⟨v::ws,Joint.cons_mem.mpr ⟨i,pos,le,k,mem⟩,.cons ok all⟩

private theorem rootMap {a b xs ys vs ws q} {f : Code → List Split} {g : Code → List Split}
    (root : Fits a b) (slots : Slots xs ys) (sub : Slots vs ws)
    (m : q ∈ roots a xs vs f)
    (step : ∀ {c d}, Fits c d → ∀ s ∈ f c, ∃ v ∈ g d, Maps d s v) :
    ∃ r ∈ roots b ys ws g, Fits q r := by
  rcases root_cases.mp m with ⟨s,ms,rfl⟩|⟨lo,c,hi,s,rfl,ar,ms,rfl⟩
  · obtain ⟨v,mv,h,k⟩ := step root s ms
    exact ⟨_,root_cases.mpr (.inl ⟨v,mv,rfl⟩),.tree h (filling k slots sub)⟩
  · obtain ⟨pre,d,post,rfl,l,u,r⟩ := separate slots
    obtain ⟨v,mv,h,k⟩ := step u s ms
    have len := sub.len.symm.trans (ar.trans l.len)
    exact ⟨_,root_cases.mpr (.inr ⟨pre,d,post,v,rfl,len,mv,rfl⟩),
      .tree root (concat (filling k l sub) (.cons h r))⟩

theorem project {p q : Code} {s : Split} {n : Nat} (rel : Fits p q) (m : s ∈ cuts p n) :
    ∃ v ∈ cuts q n, Maps q s v := by
  cases rel with
  | empty => rw [cuts] at m; contradiction
  | unit =>
    rw [cuts,List.mem_singleton] at m
    subst s
    rw [cuts]
    exact ⟨_,.head _,.empty,.unit⟩
  | @sum a b c d l r =>
    rw [cuts] at m
    rw [cuts]
    rcases List.mem_append.mp m with m|m
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,mx,h,g⟩ := project l mz
      exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem mx)),.sum h r,.sum g .empty⟩
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,mx,h,g⟩ := project r mz
      exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem mx)),.sum l h,.sum .empty g⟩
  | @prod a b c d l r =>
    rw [cuts] at m
    rw [cuts]
    obtain ⟨i,mi,m⟩ := List.mem_flatMap.mp m
    obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,mv,h,g⟩ := project l mx
    obtain ⟨w,mw,k,j⟩ := project r my
    exact ⟨_,List.mem_flatMap.mpr ⟨i,mi,List.mem_flatMap.mpr ⟨v,mv,List.mem_map.mpr
      ⟨w,mw,rfl⟩⟩⟩,.sum (.prod h r) (.prod g k),.prod g j⟩
  | @bag a b h =>
    rw [cuts] at m
    rw [cuts]
    obtain ⟨vs,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨ws,mw,all⟩ := poolMap (a:=b) (g:=fun i => cuts b (min i n)) mem
      (fun _ _ mi => project h mi)
    exact ⟨_,List.mem_map.mpr ⟨ws,mw,rfl⟩,bagsFits all,.bag h⟩
  | @tree a b xs ys root slots =>
    cases n with
    | zero => rw [cuts] at m; contradiction
    | succ n =>
      rw [cuts] at m
      rw [cuts]
      obtain ⟨i,mi,m⟩ := List.mem_flatMap.mp m
      obtain ⟨vs,mem,m⟩ := List.mem_flatMap.mp m
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      have h := Fits.tree root slots
      obtain ⟨ws,mw,all⟩ := poolMap (a:=.tree b ys)
        (g:=fun j => cuts (.tree b ys) (min j n)) mem (fun _ _ mj => project h mj)
      obtain ⟨w,kw,ok⟩ := rootMap (g:=fun c => cuts c (min i n))
        root slots (onlyFirst all) mr (fun u _ k => project u k)
      exact ⟨(w,.tree b ys),List.mem_flatMap.mpr ⟨i,mi,List.mem_flatMap.mpr ⟨ws,mw,List.mem_map.mpr ⟨_,kw,rfl⟩⟩⟩,ok,h⟩
  | @addLeft a b c h =>
    obtain ⟨v,k,x,y⟩ := project h m
    rw [cuts]
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem k)),.addLeft x,.addLeft y⟩
  | @addRight a b c h =>
    obtain ⟨v,k,x,y⟩ := project h m
    rw [cuts]
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem k)),.addRight x,.addRight y⟩
  | @free a b c cost h =>
    obtain ⟨v,k,x,y⟩ := project h m
    obtain ⟨z,g,l,self⟩ := cost
    obtain ⟨w,mw,_,guard⟩ := Trim.descent (n:=min 0 n) g (by omega)
    have zero : Zero w.2 := ⟨z,guard _ g self,l,self⟩
    rw [cuts]
    exact ⟨_,List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨w,mw,List.mem_map.mpr ⟨v,k,rfl⟩⟩⟩,
      .addRight (.free zero x),.free zero y⟩
termination_by (n, sizeOf q)
decreasing_by
  all_goals subst q
  all_goals (simp_wf; omega)

theorem mono {p q : Code} (h : Fits p q) (n : Nat) : Trim.bound p n ≤ Trim.bound q n := by
  induction p using Trim.wf.induction generalizing q n with
  | h p ih =>
    refine bound_le_iff.mpr ⟨Trim.base ..,?_⟩
    intro s m
    obtain ⟨v,k,r,_⟩ := project h m
    exact (ih _ ⟨n,s,m,rfl⟩ r (n+1)).trans (Trim.step k)


def afterRed := Code.sum .empty (.sum .unit .unit)
def green := Code.sum .empty (.sum .empty .unit)
def blue := Code.sum .empty (.sum .unit .empty)
def base := Code.tree afterRed []
def both := Code.tree green [.sum .empty (.prod blue (.bag (.tree green [])))]

theorem two : Trim.bound D 3 ≤ Trim.bound three 1 := by
  have m : (base,three) ∈ cuts three 1 := by
    rw [three,cuts]
    refine List.mem_flatMap.mpr ⟨0,by simp,List.mem_flatMap.mpr ⟨[],Joint.nil_mem ..,
      List.mem_map.mpr ⟨base,root_cases.mpr (.inl ⟨(afterRed,.sum .unit .empty),?_,rfl⟩),rfl⟩⟩⟩
    rw [cuts]
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(.empty,.unit),by rw [cuts]; exact .head _,rfl⟩))
  have l (n) : (green,blue) ∈ cuts afterRed n := by
    unfold afterRed
    rw [cuts]
    refine List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(.sum .empty .unit,.sum .unit .empty),?_,rfl⟩))
    rw [cuts]
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(.empty,.unit),by rw [cuts]; exact .head _,rfl⟩))
  have c : (.tree green [],base) ∈ cuts base 1 := by
    unfold base
    rw [cuts]
    exact List.mem_flatMap.mpr ⟨0,by simp,List.mem_flatMap.mpr ⟨[],Joint.nil_mem ..,
      List.mem_map.mpr ⟨_,root_cases.mpr (.inl ⟨_,l _,rfl⟩),rfl⟩⟩⟩
  have t : (both,base) ∈ cuts base 2 := by
    unfold base
    rw [cuts]
    exact List.mem_flatMap.mpr ⟨0,by simp,List.mem_flatMap.mpr ⟨[(.tree green [],base)],
      Joint.cons_mem.mpr ⟨1,by decide,by decide,c,Joint.nil_mem ..⟩,
      List.mem_map.mpr ⟨_,root_cases.mpr (.inl ⟨_,l _,rfl⟩),rfl⟩⟩⟩
  have u : Fits .unit green := .addRight (.addRight .unit)
  have z : Zero blue := ⟨_,.right (.left .unit),by simp [cost],.right (.left .unit)⟩
  have f : Fits D both :=
    .tree u (.cons (.addRight (.free z (.bag (.tree u .nil)))) .nil)
  exact (mono f 3).trans ((Trim.step t).trans (Trim.step m))

theorem fork : Trim.bound OpeningCeiling.fork 4 ≤ Trim.bound D 3 := by
  have c : (OpeningCeiling.void,U) ∈ cuts U 1 := by
    unfold U; rw [cuts]
    exact List.mem_flatMap.mpr ⟨0,by simp,List.mem_flatMap.mpr ⟨[],Joint.nil_mem ..,
      List.mem_map.mpr ⟨_,root_cases.mpr (.inl ⟨(.empty,.unit),by rw [cuts]; exact .head _,rfl⟩),rfl⟩⟩⟩
  let vs := [(OpeningCeiling.void,U),(OpeningCeiling.void,U)]
  have m : (bags vs,.bag U) ∈ cuts (.bag U) 2 := by
    rw [cuts]
    exact List.mem_map.mpr ⟨vs,Joint.cons_mem.mpr ⟨1,by decide,by decide,c,
      Joint.cons_mem.mpr ⟨1,by decide,by decide,c,Joint.nil_mem ..⟩⟩,rfl⟩
  apply Trim.step (s:=(OpeningCeiling.fork,D))
  unfold D; rw [cuts]
  exact List.mem_flatMap.mpr ⟨2,by simp,List.mem_flatMap.mpr ⟨[],Joint.nil_mem ..,
    List.mem_map.mpr ⟨_,root_cases.mpr (.inr ⟨[],.bag U,[],_,rfl,rfl,m,rfl⟩),rfl⟩⟩⟩

#print axioms mono
#print axioms two
#print axioms fork
end TreeThree.ExtraCap.Syntax
