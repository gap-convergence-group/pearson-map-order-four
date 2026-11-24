import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.GC4Coords

/-!
# Two small facts for the order-four outline

`posDefSet` is the set of coordinates of the positive definite matrices, and `euclidDimH_eq` says that
the outline's Hausdorff dimension (Euclidean metric) is Mathlib's `dimH` for the supremum metric of
`Fin 6 → ℝ`: the two metrics are related by a continuous linear equivalence.
-/

open Matrix

namespace FixedPoints.Helpers.N4

/-- The coordinates `v` for which `GC4.corrOfVec v` is positive definite. -/
def posDefSet : Set (Fin 6 → ℝ) := {v | (GC4.corrOfVec v).PosDef}

theorem euclidDimH_eq (S : Set (Fin 6 → ℝ)) : GC4.euclidDimH S = dimH S := by
  unfold GC4.euclidDimH
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.dimH_image S

end FixedPoints.Helpers.N4
