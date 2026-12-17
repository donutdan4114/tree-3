import MarkedConflict
import MarkedSelection
namespace MarkedAnnotation
open MarkedLocations MarkedSelection
open NativeCharts (Form)
abbrev Ink := Site → Option (Fin 3)
def key (s : Fin 3) : Site := ([],s)
def paint (L n : Nat) (f : Ink) (j : Fin 3) := if L<n then f (key j) else none

mutual
  def select (L : Nat) (f : Ink) (t : Form) : Pick :=
    match t with
    | .node k l e kids => .node k l e (paint L k f 0) (paint L l f 1) (paint L e f 2) (children L f 0 kids)
  termination_by sizeOf t
  def children (L : Nat) (f : Ink) (i : Nat) (ks : List Form) : List Pick :=
    match ks with
    | [] => []
    | a::as => select L (f ∘ under i) a::children L f (i+1) as
  termination_by sizeOf ks
end

def here (r a b : Option (Fin 3)) : List Site :=
  r.toList.map (fun _ => key 0) ++ a.toList.map (fun _ => key 1) ++ b.toList.map (fun _ => key 2)
def occupied : Pick → List Site
  | .node _ _ _ r a b ks => here r a b++forest 0 (ks.map occupied)
def active (f : Ink) (p : Site) := (f p).isSome

theorem rootLabels (L k l e : Nat) (f : Ink) :
    (paint L k f 0).toList++(paint L l f 1).toList++(paint L e f 2).toList=(atNode L k l e).filterMap f := by
  by_cases a : L<k <;> by_cases b : L<l <;> by_cases c : L<e <;>
    simp [paint,atNode,a,b,c,key,List.filterMap_cons] <;>
    cases f ([],0) <;> cases f ([],1) <;> cases f ([],2) <;> rfl
theorem rootSites (L k l e : Nat) (f : Ink) :
    here (paint L k f 0) (paint L l f 1) (paint L e f 2)=(atNode L k l e).filter (active f) := by
  by_cases a : L<k <;> by_cases b : L<l <;> by_cases c : L<e <;>
    simp [here,paint,atNode,a,b,c,key,active,List.filter_cons] <;>
    cases f ([],0) <;> cases f ([],1) <;> cases f ([],2) <;> rfl

mutual
  theorem correct (t : Form) (L : Nat) (f : Ink) :
      erase (select L f t)=t ∧ Valid L (select L f t) ∧
      labels (select L f t)=(hot L t).filterMap f ∧ occupied (select L f t)=(hot L t).filter (active f) := by
    cases t with
    | node k l e ks =>
      obtain ⟨back,ok,lab,site⟩ := correctChildren ks L f 0
      rw [select,erase,back]
      simp only [Valid,labels,occupied,hot,List.filterMap_append,List.filter_append]
      refine ⟨trivial,⟨?_,?_,?_,ok⟩,?_,?_⟩
      · by_cases h : L<k <;> simp [paint,h]
      · by_cases h : L<l <;> simp [paint,h]
      · by_cases h : L<e <;> simp [paint,h]
      · rw [rootLabels,lab]
      · rw [rootSites,site]
  termination_by sizeOf t
  theorem correctChildren (ks : List Form) (L : Nat) (f : Ink) (i : Nat) :
      (children L f i ks).map erase=ks ∧ (∀ c∈children L f i ks, Valid L c) ∧
      (children L f i ks).flatMap labels=(forest i (ks.map (hot L))).filterMap f ∧
      forest i ((children L f i ks).map occupied)=(forest i (ks.map (hot L))).filter (active f) := by
    cases ks with
    | nil => simp [children,forest]
    | cons a as =>
      obtain ⟨ea,va,la,sa⟩ := correct a L (f ∘ under i)
      obtain ⟨eb,vb,lb,sb⟩ := correctChildren as L f (i+1)
      simp only [children,List.map_cons,List.flatMap_cons,forest,List.filterMap_append,List.filter_append,
        List.filterMap_map,List.filter_map,ea,eb,List.mem_cons]
      exact ⟨trivial,fun x hx => hx.elim (fun e => e ▸ va) (vb _),
        by rw [la,lb],by rw [sa,sb]; rfl⟩
  termination_by sizeOf ks
end

theorem commonLength (p : Pick) : (occupied p).length=(labels p).length := by
  cases p with
  | node k l e r a b ks =>
    have aux (xs : List Pick) (eq : ∀ x∈xs, (occupied x).length=(labels x).length) :
        ((xs.map occupied).map List.length).sum=(xs.flatMap labels).length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
        rw [eq x List.mem_cons_self,ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))]
    simp only [occupied,labels,here,List.length_append,List.length_map,forestCount]
    rw [aux ks (fun x _ => commonLength x)]
termination_by sizeOf p
decreasing_by decreasing_tactic

#print axioms correct
end MarkedAnnotation
