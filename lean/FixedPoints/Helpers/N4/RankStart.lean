import Mathlib
import FixedPoints.Helpers.N4.AnalyticNull
import FixedPoints.Cards.GC4.corrOfVec

/-!
# Singular starting points form a null set

The coordinates `v` for which `GC4.corrOfVec v` has determinant zero form a Lebesgue null set of
`ℝ⁶`: the determinant is a polynomial in `v` that is not identically zero.
-/

open Set FixedPoints FixedPoints.GC4

namespace FixedPoints.Helpers.N4RankStart
lemma corrOfVec_entry_analyticAt (i j : Fin 4) (v : Fin 6 → ℝ) :
    AnalyticAt ℝ (fun w : Fin 6 → ℝ => GC4.corrOfVec w i j) v := by
  have hcoord (k : Fin 6) : AnalyticAt ℝ (fun w : Fin 6 → ℝ => w k) v :=
    (ContinuousLinearMap.proj k : (Fin 6 → ℝ) →L[ℝ] ℝ).analyticAt v
  fin_cases i <;> fin_cases j <;> simp [GC4.corrOfVec, analyticAt_const, hcoord]

lemma corrOfVec_det_analytic :
    AnalyticOnNhd ℝ (fun v : Fin 6 → ℝ => (GC4.corrOfVec v).det) Set.univ := by
  intro v _
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  exact corrOfVec_entry_analyticAt (σ i) i v

lemma corrOfVec_zero : GC4.corrOfVec 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GC4.corrOfVec]
/-- See the module docstring. -/
theorem singular_start_null :
    MeasureTheory.volume {v : Fin 6 → ℝ | (GC4.corrOfVec v).det = 0} = 0 := by
  have hne : ∃ v ∈ (Set.univ : Set (Fin 6 → ℝ)), (GC4.corrOfVec v).det ≠ 0 := by
    refine ⟨0, Set.mem_univ _, ?_⟩
    rw [corrOfVec_zero, Matrix.det_one]
    norm_num
  simpa only [Set.mem_univ, true_and] using
    FixedPoints.Helpers.AnalyticNull.volume_zero_set_eq_zero
      isOpen_univ isPreconnected_univ corrOfVec_det_analytic hne

end FixedPoints.Helpers.N4RankStart
