import TreeThree

-- Evaluate only small cases. Reducibility is not needed for the large bounds.
#guard Search.solve 1 (fun _ : TreeResearch.Tree 1 => true) == 1
#guard Search.solve 1 (fun _ : TreeResearch.Tree 2 => true) == 3
#guard Search.solve 2 (fun _ : TreeResearch.Tree 1 => true) == 2
#guard (Alphabet.symbols 2 3).length == 82
#guard Patterns.test (Patterns.realize (CompilerMarkers.marker 3 1))
#guard Patterns.test (Patterns.realize OuterReserveObstruction.doubleEdge)
#guard Patterns.test (Patterns.realize (NativeComb.tree [true,true,true]))
#guard !(Patterns.test (Patterns.realize (NativeComb.tree [true,true])))

#check Residual.three
#check TreeThree.diagonal_lower
#check TreeThree.lower
#check TreeThree.suffix
#print axioms Search.correct
#print axioms Collapse.height
#print axioms Residual.three
#print axioms Amplify.amplified
#print axioms TreeThree.Layers.height
#print axioms TreeThree.lower
#print axioms TreeThree.diagonal_lower
#print axioms TreeThree.suffix
