import Mathlib

/-! Helper for the definition cards of `n4_outline`: Hausdorff dimension in `ℝ⁶` for the Euclidean
metric. It has no card of its own, because the outline fixes it in the sentence that also fixes
the measure (ledger `01a1c6ca-0b7c-7643-8f63-433865f71a97`, carried by the card of
`GC4.corrOfVec`).

Card bodies cannot carry comments, so the conditions under which the values of the outline's
definition cards mean what the outline says are recorded here. Each statement that uses one of
these has to carry its condition.

* `GC4.coordMap v`: `v ∈ GC4.coordDomain`, the outline's `U`. Only there are the four centered row
  lengths positive, so that `GC4.corrOfVec (GC4.coordMap v) = pearson (GC4.corrOfVec v)`. Elsewhere
  a row length is `0`, Lean's inverse of `0` is `0`, and the value means nothing.
* `GC4.hullDist n R`: `R` is a correlation matrix of order `n ≥ 1`, so that the infimum over the
  compact simplex is the outline's minimum, and is nonnegative. For `n = 0` the set is empty and
  the value is `0`.
* `GC4.curveC t`: `0 ≤ t ≤ 1/3`, so that both square roots are of nonnegative numbers.
* `GC4.supportThreeVolume R` (its kernel condition is recorded in `FixedPoints.GC4Defs`): `R` is
  also positive semidefinite, as every correlation matrix is, so that the product of the three
  principal minors is nonnegative and the real power `^ (1 / 3)` is the cube root.
* `GC4.euclidDimH S`: no condition. Lebesgue measure on `ℝ⁶` is `MeasureTheory.volume` on
  `Fin 6 → ℝ`; the type `Fin 6 → ℝ` carries the supremum metric, so the dimension is taken after
  moving `S` to `EuclideanSpace ℝ (Fin 6)`.
-/

namespace FixedPoints.GC4

/-- The outline's `dim_H S` for `S ⊆ ℝ⁶`: Hausdorff dimension for the Euclidean metric. -/
noncomputable def euclidDimH (S : Set (Fin 6 → ℝ)) : ENNReal :=
  dimH ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S)

end FixedPoints.GC4
