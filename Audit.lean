import Proofs

/-!
# Axiom audit

For each of the 18 formalized results this file checks that the proof has *exactly* the
type of the corresponding statement in `Spec/` (via `example`), and prints the axioms the
proof depends on. Expected output for every line: `[propext, Classical.choice, Quot.sound]`
(the three standard axioms of Lean/Mathlib); no `sorryAx`, no user-declared axioms.
Run with `lake build Audit` or `lake env lean Audit.lean`.
-/

open Ulam.P164 Ulam.P165

-- Problem 164
example : Prop1Statement := prop1
example : Thm2Statement := thm2
example : NegativeAnswerStatement := negativeAnswer
example : Prop3Statement := prop3
example : SharpOrderStatement := sharpOrder

-- Problem 165
example : MinimizersExistStatement := minimizersExist
example : BoundedExtendsStatement := boundedExtends
example : Thm4DiffeoStatement := thm4Diffeo
example : Thm4GreedyStepStatement := thm4GreedyStep
example : Thm4DivergenceStatement := thm4Divergence
example : Remark5RobustStatement := remark5Robust
example : Remark5OrientationStatement := remark5Orientation
example : CircleContinuationExistsStatement := circleContinuationExists
example : Thm6DiffeoStatement := thm6Diffeo
example : Thm6GreedyStepStatement := thm6GreedyStep
example : Thm6NoInteriorToBoundaryStatement := thm6NoInteriorToBoundary
example : Thm6DivergenceStatement := thm6Divergence
example : BallContinuationExistsStatement := ballContinuationExists

#print axioms prop1
#print axioms thm2
#print axioms negativeAnswer
#print axioms prop3
#print axioms sharpOrder
#print axioms minimizersExist
#print axioms boundedExtends
#print axioms thm4Diffeo
#print axioms thm4GreedyStep
#print axioms thm4Divergence
#print axioms remark5Robust
#print axioms remark5Orientation
#print axioms circleContinuationExists
#print axioms thm6Diffeo
#print axioms thm6GreedyStep
#print axioms thm6NoInteriorToBoundary
#print axioms thm6Divergence
#print axioms ballContinuationExists

-- The topological ingredients proved from scratch
#print axioms Ulam.InvDom.brouwer
#print axioms Ulam.InvDom.no_C1_retraction
#print axioms Ulam.InvDom.image_closedBall_mem_nhds
