import FixedPoints.Base

/-! Helper for the definition cards of `global_convergence_n4`: the draft's matrix form `R(a,b,c)`.
It has no card of its own, because the draft introduces it inside a claim sentence.

Card bodies cannot carry comments, so the conditions under which their values mean what the draft
says are recorded here. Each statement that uses one of these has to carry its condition.

* `GC4.rownorm A`: every row of `A` is nonzero. A zero row stays zero, by Lean's division by zero.
* `GC4.supportThreeVolume R`: `ker R` is spanned by a vector positive on coordinates 0, 1, 2 and
  zero on coordinate 3. The draft reaches this form by a permutation.
* `GC4.mu R`: `R` is a correlation matrix, so that the infimum over the compact simplex is the
  draft's minimum, and is nonnegative.
* `GC4.nu R`: `R` is symmetric, as every correlation matrix is. Otherwise the value is `0`. The
  eigenvalues `eigenvalues₀` are sorted in decreasing order and counted with multiplicity.
* `GC4.antipodalMax a b` takes the parameters of `antipodalForm a b c`, not a matrix.
* `GC4.ApproachesLowerDimBoundary R s`: `R` is an orbit of rank-three matrices whose kernel vector
  has positive support of size `s`, with `s` equal to 3 or 4.
* `GC4.conditionNumber M`: `M` is positive definite. Then it is `λ_max(M) / λ_min(M)`, the draft's
  `κ(M)` in Lemma `condition`. Otherwise the value is `0` when `M` is not symmetric, and the
  quotient of the extreme eigenvalues, which need not mean anything, when it is.
-/

open Matrix

namespace FixedPoints.GC4

/-- The draft's matrix form `R(a,b,c)` of the antipodal sector, with rows 1 and 2 opposite. -/
noncomputable def antipodalForm (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, a, b; -1, 1, -a, -b; a, -a, 1, c; b, -b, c, 1]

/-- The draft's condition number `κ(M) = λ_max(M) / λ_min(M)` of a 3×3 metric (Lemma `condition`).
`eigenvalues₀` lists the eigenvalues in decreasing order, so index 0 is the largest and 2 the
smallest. Meaningful only for a positive-definite `M`; see the module docstring. -/
noncomputable def conditionNumber (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := by
  classical
  exact if h : M.IsHermitian then h.eigenvalues₀ ⟨0, by simp⟩ / h.eigenvalues₀ ⟨2, by simp⟩ else 0

end FixedPoints.GC4
