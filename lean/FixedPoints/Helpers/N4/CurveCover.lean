import Mathlib
import FixedPoints.Helpers.N4.Small

/-!
# Every matrix of the fixed curve is a relabelling of some `curveC t` with `0 ≤ t ≤ 1/3`

`FPC.A` is defined through `CFP.R u` with `1/3 ≤ u ≤ 1`. With `v = (-u + √(12 - 8u²))/3` as in the
definition of `CFP.R`, the number `t = (u - v)/2` lies in `[-1/3, 1/3]` and `CFP.R u = curveC t`;
and `curveC (-t)` is `curveC t` with the indices `0, 1` exchanged with `2, 3`.
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4CurveCover

/-- Coordinates adapted to the two pairs of indices of the fixed curve. -/
lemma curve_parameters (u : ℝ) (hu : u ∈ Set.Icc (1 / 3 : ℝ) 1) :
    ∃ t s : ℝ, -(1 / 3) ≤ t ∧ t ≤ 1 / 3 ∧ 0 ≤ s ∧
      2 * s ^ 2 + t ^ 2 = 1 ∧ u = t + s ∧
      (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 = s - t := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.2]
  have hrad : 0 ≤ 3 - 2 * u ^ 2 := by linarith
  let r := Real.sqrt (3 - 2 * u ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 3 - 2 * u ^ 2 := Real.sq_sqrt hrad
  have hroot : Real.sqrt (12 - 8 * u ^ 2) = 2 * r := by
    apply (Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity)).mpr
    nlinarith only [hr2]
  have hrlo : 2 * u - 1 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (show 0 ≤ 3 * u + 1 by linarith)
      (show 0 ≤ 1 - u by linarith [hu.2])]
  have hrhi : r ≤ 2 * u + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 3 * u - 1 by linarith [hu.1])
        (show 0 ≤ u + 1 by linarith)]
  refine ⟨(2 * u - r) / 3, (u + r) / 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · positivity
  · nlinarith only [hr2]
  · ring
  · rw [hroot]
    ring

/-- The conic identity converts all entries, including the square-root entries. -/
lemma R_eq_curve_of_parameters (u t s : ℝ) (hs : 0 ≤ s)
    (hconic : 2 * s ^ 2 + t ^ 2 = 1) (hu : u = t + s)
    (hv : (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 = s - t) :
    CFP.R u = GC4.curveC t := by
  have hsqrt : Real.sqrt ((1 - t ^ 2) / 2) = s := by
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith [sq_nonneg s]) hs).mpr
    linarith
  have hA : 2 * u ^ 2 - 1 = t ^ 2 + 4 * t * s := by
    rw [hu]
    nlinarith only [hconic]
  have hB : 2 * (s - t) ^ 2 - 1 = t ^ 2 - 4 * t * s := by
    nlinarith only [hconic]
  have hm : -u * (s - t) = -(1 - 3 * t ^ 2) / 2 := by
    rw [hu]
    nlinarith only [hconic]
  have hw2 : (1 - u ^ 2) * (1 - (s - t) ^ 2) =
      (1 / 2 : ℝ) ^ 2 * ((1 - t ^ 2) * (1 - 9 * t ^ 2)) := by
    rw [hu]
    linear_combination (s ^ 2 / 2 - 5 * t ^ 2 / 4 - 3 / 4) * hconic
  have hw : Real.sqrt ((1 - u ^ 2) * (1 - (s - t) ^ 2)) =
      (1 / 2) * Real.sqrt ((1 - t ^ 2) * (1 - 9 * t ^ 2)) := by
    rw [hw2, Real.sqrt_mul (sq_nonneg (1 / 2 : ℝ)), Real.sqrt_sq (by norm_num)]
  simp only [CFP.R, GC4.curveC, hv, hsqrt, hA, hB, hm, hw]

/-- Exchanging the two pairs reverses the sign of the curve parameter. -/
def pairSwap : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

lemma curve_neg (t : ℝ) :
    GC4.curveC (-t) = (GC4.curveC t).submatrix pairSwap pairSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [GC4.curveC, pairSwap, Matrix.submatrix_apply, Equiv.swap_apply_def] <;> ring
/-- See the module docstring. -/
theorem curve_cover (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M ∈ FPC.A) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 3 ∧ M ∈ FPC.Orb (GC4.curveC t) := by
  obtain ⟨u, hu, π, hπ⟩ := hM
  obtain ⟨t, s, htlo, hthi, hs, hconic, hu', hv⟩ := curve_parameters u hu
  have hR := R_eq_curve_of_parameters u t s hs hconic hu' hv
  by_cases ht : 0 ≤ t
  · refine ⟨t, ht, hthi, π, ?_⟩
    rw [hπ, hR]
  · refine ⟨-t, by linarith, by linarith, π.trans pairSwap, ?_⟩
    calc
      M = (GC4.curveC t).submatrix π π := by rw [hπ, hR]
      _ = ((GC4.curveC (-t)).submatrix pairSwap pairSwap).submatrix π π := by
        rw [← curve_neg, neg_neg]
      _ = (GC4.curveC (-t)).submatrix (π.trans pairSwap) (π.trans pairSwap) := rfl

end FixedPoints.Helpers.N4CurveCover
