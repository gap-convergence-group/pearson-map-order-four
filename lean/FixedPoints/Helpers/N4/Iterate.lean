import Mathlib
import FixedPoints.Helpers.N4.Coord
import FixedPoints.Helpers.N4.Basic
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
import FixedPoints.Cards.CFP.analyticity_pearson_map

/-!
# The Pearson map in coordinates: iterates, analyticity, positive definite matrices

Facts used by the transfer lemma of the order-four outline (`GC4.transfer_small_sets`).
-/

open Matrix
open FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4 FixedPoints.Helpers.N4Coord

namespace FixedPoints.Helpers.N4Iterate

lemma coordMap_corr (v : Fin 6 → ℝ) (hv : NaturalDomain (corrOfVec v)) :
    corrOfVec (coordMap v) = pearson (corrOfVec v) := by
  have hnext := (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 _ hv
  exact corr_offVec _ (pearson_symm _ (corr_symm v)) hnext.2.1

lemma coordMap_iterate_legal (v : Fin 6 → ℝ) (hv : NaturalDomain (corrOfVec v))
    (k : ℕ) : NaturalDomain (corrOfVec (coordMap^[k] v)) ∧
      corrOfVec (coordMap^[k] v) = pearson^[k] (corrOfVec v) := by
  induction k with
  | zero => exact ⟨hv, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', coordMap_corr _ ih.1]
    constructor
    · exact (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 _ ih.1
    · rw [ih.2, Function.iterate_succ_apply']

lemma corr_entry_contDiff (i j : Fin 4) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : Fin 6 → ℝ => corrOfVec v i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [corrOfVec, Matrix.cons_val] <;> fun_prop

lemma scatter_entry_contDiff (i j : Fin 4) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun v : Fin 6 → ℝ => (corrOfVec v * H 4 * corrOfVec v) i j) := by
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  apply ContDiff.mul
  · apply ContDiff.sum
    intro l _
    exact (corr_entry_contDiff i l).mul contDiff_const
  · exact corr_entry_contDiff k j

lemma pearson_coordinate_analytic (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (i j : Fin 4) : AnalyticAt ℝ (fun w => pearson (corrOfVec w) i j) v := by
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hd (k : Fin 4) :
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun w => (rowLen (corrOfVec w) k)⁻¹) v := by
    exact ((scatter_entry_contDiff k k).contDiffAt.sqrt (hv k).ne').inv
      (Real.sqrt_pos.mpr (hv k)).ne'
  exact (((hd i).mul (scatter_entry_contDiff i j).contDiffAt).mul (hd j)).analyticAt

lemma coordMap_analytic : AnalyticOnNhd ℝ coordMap coordDomain := by
  intro v hv
  apply analyticAt_pi_iff.mpr
  intro k
  fin_cases k <;> exact pearson_coordinate_analytic v hv _ _

lemma corr_continuous : Continuous corrOfVec := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (corr_entry_contDiff i j).continuous

lemma posDef_of_sphere (v : Fin 6 → ℝ)
    (hv : ∀ x ∈ Metric.sphere (0 : Fin 4 → ℝ) 1,
      0 < x ⬝ᵥ (corrOfVec v *ᵥ x)) : v ∈ posDefSet := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (corr_symm v), ?_⟩
  intro x hx
  have hy := hv (‖x‖⁻¹ • x)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx))
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hy
  have hp : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
  simpa only [star_trivial] using pos_of_mul_pos_right (pos_of_mul_pos_right hy hp) hp

lemma posDefSet_open : IsOpen posDefSet := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hc : Continuous (fun p : (Fin 6 → ℝ) × (Fin 4 → ℝ) =>
      p.2 ⬝ᵥ (corrOfVec p.1 *ᵥ p.2)) :=
    continuous_snd.dotProduct ((corr_continuous.comp continuous_fst).matrix_mulVec continuous_snd)
  have he : ∀ᶠ w in nhds v, ∀ x ∈ Metric.sphere (0 : Fin 4 → ℝ) 1,
      0 < x ⬝ᵥ (corrOfVec w *ᵥ x) := by
    apply (isCompact_sphere (0 : Fin 4 → ℝ) 1).eventually_forall_of_forall_eventually
    intro x hx
    apply continuousAt_const.eventually_lt hc.continuousAt
    simpa only [star_trivial] using
      (show (corrOfVec v).PosDef from hv).dotProduct_mulVec_pos
        (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  filter_upwards [he] with w hw
  exact posDef_of_sphere w hw

lemma corr_convex_combination (v w : Fin 6 → ℝ) (a b : ℝ) (hab : a + b = 1) :
    corrOfVec (a • v + b • w) = a • corrOfVec v + b • corrOfVec w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrOfVec, hab]

lemma posDefSet_convex : Convex ℝ posDefSet := by
  intro v hv w hw a b ha hb hab
  change (corrOfVec (a • v + b • w)).PosDef
  rw [corr_convex_combination v w a b hab]
  by_cases h : a = 0
  · have hb1 : b = 1 := by simpa [h] using hab
    simpa [h, hb1] using (show (corrOfVec w).PosDef from hw)
  · exact ((show (corrOfVec v).PosDef from hv).smul (lt_of_le_of_ne ha (Ne.symm h))).add_posSemidef
      ((show (corrOfVec w).PosDef from hw).posSemidef.smul hb)

lemma corr_zero : corrOfVec (0 : Fin 6 → ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [corrOfVec]

lemma zero_mem_posDefSet : (0 : Fin 6 → ℝ) ∈ posDefSet := by
  change (corrOfVec 0).PosDef
  rw [corr_zero]
  exact Matrix.PosDef.one

lemma posDefSet_legal (v : Fin 6 → ℝ) (hv : v ∈ posDefSet) :
    NaturalDomain (corrOfVec v) := by
  have hp : (corrOfVec v).PosDef := hv
  refine ⟨hp.posSemidef, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro heq
    have hn : (![1, -1, 0, 0] : Fin 4 → ℝ) ≠ 0 := by
      intro h
      have hh := congrFun h 0
      norm_num at hh
    have hpos := hp.dotProduct_mulVec_pos hn
    rw [heq] at hpos
    norm_num [onesMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hpos

lemma det_zero_of_not_posDef (v : Fin 6 → ℝ) (hv : NaturalDomain (corrOfVec v))
    (hn : v ∉ posDefSet) : (corrOfVec v).det = 0 := by
  by_contra hdet
  exact hn (hv.1.posDef_iff_det_ne_zero.mpr hdet)

lemma iterate_analytic (k : ℕ) : AnalyticOnNhd ℝ (coordMap^[k]) posDefSet := by
  induction k with
  | zero => exact analyticOnNhd_id
  | succ k ih =>
    rw [Function.iterate_succ']
    apply coordMap_analytic.comp ih
    intro v hv
    exact legal_coord _ (coordMap_iterate_legal v (posDefSet_legal v hv) k).1
/-- (1) On legal coordinates `coordMap` is the Pearson map. (2) Legality persists along the iterates,
and the iterates of `coordMap` are the iterates of `pearson`. (3) `coordMap` is real analytic on
`coordDomain`. (4)–(6) The set of coordinates of positive definite matrices is open, convex and
contains `0`. (7) Its points are legal. (8) A legal point outside it has zero determinant.
(9) Every iterate of `coordMap` is real analytic on it. -/
theorem iterate_facts :
    (∀ v : Fin 6 → ℝ, NaturalDomain (corrOfVec v) → corrOfVec (coordMap v) = pearson (corrOfVec v)) ∧
    (∀ v : Fin 6 → ℝ, NaturalDomain (corrOfVec v) → ∀ k : ℕ,
      NaturalDomain (corrOfVec (coordMap^[k] v)) ∧
        corrOfVec (coordMap^[k] v) = pearson^[k] (corrOfVec v)) ∧
    AnalyticOnNhd ℝ coordMap coordDomain ∧
    IsOpen posDefSet ∧
    Convex ℝ posDefSet ∧
    (0 : Fin 6 → ℝ) ∈ posDefSet ∧
    (∀ v ∈ posDefSet, NaturalDomain (corrOfVec v)) ∧
    (∀ v : Fin 6 → ℝ, NaturalDomain (corrOfVec v) → v ∉ posDefSet → (corrOfVec v).det = 0) ∧
    (∀ k : ℕ, AnalyticOnNhd ℝ (coordMap^[k]) posDefSet) := by
  exact ⟨coordMap_corr, coordMap_iterate_legal, coordMap_analytic, posDefSet_open,
    posDefSet_convex, zero_mem_posDefSet, posDefSet_legal, det_zero_of_not_posDef,
    iterate_analytic⟩

end FixedPoints.Helpers.N4Iterate
