import TreeThree.JointHorizon

/-! A cut records both a code for nonmatches and a restriction on matches.
For sums, a match must have the same tag. For products, both coordinates
must match. At a first failure we retain these constraints on all earlier
successful comparisons. -/
namespace TreeThree.Trim
open Upper
open Joint (pool)

abbrev Split := Code × Code

def bags : List Split → Code
  | [] => .empty
  | (x,u)::vs => .sum (.bag x) (.prod u (bags vs))

def roots (a : Code) (xs vs : List Code) (f : Code → List Split) : List Code :=
  (f a).map (fun z => .tree z.1 (fill z.2 xs vs)) ++
    match xs.drop vs.length with
    | [] => []
    | b::hi => (f b).map (fun z => .tree a (fill z.2 (xs.take vs.length) vs ++ z.1::hi))

def cuts : Code → Nat → List Split
  | .empty, _ => []
  | .unit, _ => [(.empty,.unit)]
  | .sum a b, n =>
      (cuts a n).map (fun s => (.sum s.1 b,.sum s.2 .empty)) ++
      (cuts b n).map (fun s => (.sum a s.1,.sum .empty s.2))
  | .prod a b, n => (List.range (n+1)).flatMap (fun i =>
      (cuts a (min i n)).flatMap (fun x =>
        (cuts b (n-i)).map (fun y =>
          (.sum (.prod x.1 b) (.prod x.2 y.1),.prod x.2 y.2))))
  | .bag a, n =>
      (pool (fun i => cuts a (min i n)) n).map (fun vs => (bags vs,.bag a))
  | .tree _ _, 0 => []
  | .tree a xs, n+1 => (List.range (n+1)).flatMap (fun i =>
      (pool (fun j => cuts (.tree a xs) (min j n)) (n-i)).flatMap (fun vs =>
        (roots a xs (vs.map Prod.fst) (fun b => cuts b (min i n))).map
          (fun q => (q,.tree a xs))))
termination_by p n => (n, sizeOf p)
decreasing_by all_goals (simp_wf; omega)

theorem root_cases {a q : Code} {xs vs : List Code} {f : Code → List Split} :
    q ∈ roots a xs vs f ↔
    (∃ z ∈ f a, Code.tree z.1 (fill z.2 xs vs) = q) ∨
    (∃ lo b hi z, xs = lo ++ b::hi ∧ vs.length = lo.length ∧
      z ∈ f b ∧ Code.tree a (fill z.2 lo vs ++ z.1::hi) = q) := by
  rw [roots,List.mem_append,List.mem_map]
  refine or_congr Iff.rfl ?_
  constructor
  · intro mem
    cases h : xs.drop vs.length with
    | nil => rw [h] at mem; contradiction
    | cons b hi =>
      rw [h] at mem
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
      have len := congrArg List.length h
      rw [List.length_drop,List.length_cons] at len
      exact ⟨xs.take vs.length,b,hi,c,by rw [←h,List.take_append_drop],
        by rw [List.length_take]; omega,hc,eq⟩
  · rintro ⟨lo,b,hi,c,rfl,arity,hc,rfl⟩
    rw [arity,List.drop_left,List.take_left]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩

/-- A smaller code is obtained by erasing subexpressions, keeping tags
and slot lengths. The relation is about syntax, not tree embeddings. -/
inductive Thin : Code → Code → Prop where
  | empty {p} : Thin .empty p
  | unit : Thin .unit .unit
  | sum {a b c d} : Thin a c → Thin b d → Thin (.sum a b) (.sum c d)
  | prod {a b c d} : Thin a c → Thin b d → Thin (.prod a b) (.prod c d)
  | bag {a b} : Thin a b → Thin (.bag a) (.bag b)
  | tree {a b xs ys} : Thin a b → Across Thin xs ys → Thin (.tree a xs) (.tree b ys)

end TreeThree.Trim
