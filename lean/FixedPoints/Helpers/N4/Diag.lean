import Mathlib
import FixedPoints.Helpers.N4.Small
import FixedPoints.Helpers.N4.Retained
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Basic

/-!
# First criterion for `RetainedSmall`

If a matrix `Bm` with nonzero determinant diagonalises the derivative of `coordMap` at `v₀` from the
left (`Bm * jacobian (corrOfVec v₀) = diagonal lam * Bm`) and at least two of the diagonal entries
are separated from the others by a spectral gap above `1`, then `RetainedSmall v₀`.
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4Diag
lemma coord_fderiv_mulVec (v z : Fin 6 → ℝ) (hv : v ∈ coordDomain) :
    fderiv ℝ coordMap v z = (jacobian (corrOfVec v)).mulVec z := by
  have hmatrix : LinearMap.toMatrix' (fderiv ℝ coordMap v).toLinearMap =
      jacobian (corrOfVec v) := by
    ext i j
    change fderiv ℝ coordMap v (Pi.single j 1) i =
      offVec (entryDerivative (corrOfVec v) (delta (Pi.single j 1))) i
    exact congrFun (coord_fderiv_apply v (Pi.single j 1) hv) i
  calc
    fderiv ℝ coordMap v z =
        (LinearMap.toMatrix' (fderiv ℝ coordMap v).toLinearMap).mulVec z :=
      (LinearMap.toMatrix'_mulVec _ z).symm
    _ = (jacobian (corrOfVec v)).mulVec z := by rw [hmatrix]

noncomputable def matrixContinuousEquiv (Bm : Matrix (Fin 6) (Fin 6) ℝ)
    (hB : Bm.det ≠ 0) : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) :=
  (Bm.toLinearEquiv' (Bm.invertibleOfIsUnitDet
    (isUnit_iff_ne_zero.mpr hB))).toContinuousLinearEquiv

lemma matrixContinuousEquiv_apply (Bm : Matrix (Fin 6) (Fin 6) ℝ)
    (hB : Bm.det ≠ 0) (z : Fin 6 → ℝ) :
    matrixContinuousEquiv Bm hB z = Bm.mulVec z := rfl

lemma dimH_complement_le_four (I : Finset (Fin 6)) (hcard : 2 ≤ I.card)
    (S : Set ({i : Fin 6 // i ∉ I} → ℝ)) : dimH S ≤ (4 : ENNReal) := by
  classical
  have hdim : Fintype.card {i : Fin 6 // i ∉ I} ≤ 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    omega
  calc
    dimH S ≤ dimH (Set.univ : Set ({i : Fin 6 // i ∉ I} → ℝ)) :=
      dimH_mono (Set.subset_univ S)
    _ = (Fintype.card {i : Fin 6 // i ∉ I} : ENNReal) := Real.dimH_univ_pi _
    _ ≤ (4 : ENNReal) := by exact_mod_cast hdim
/-- See the module docstring. -/
theorem retainedSmall_of_diag (v₀ : Fin 6 → ℝ) (hv : v₀ ∈ coordDomain)
    (Bm : Matrix (Fin 6) (Fin 6) ℝ) (hB : Bm.det ≠ 0) (lam : Fin 6 → ℝ)
    (hdiag : Bm * jacobian (corrOfVec v₀) = Matrix.diagonal lam * Bm)
    (I : Finset (Fin 6)) (a b : ℝ) (ha : 0 ≤ a) (hb : 1 < b) (hab : a < b)
    (hI : ∀ i ∈ I, b ≤ |lam i|) (hI' : ∀ i, i ∉ I → |lam i| ≤ a) (hcard : 2 ≤ I.card) :
    RetainedSmall v₀ := by
  classical
  have hf : HasStrictFDerivAt coordMap (fderiv ℝ coordMap v₀) v₀ :=
    (FixedPoints.Helpers.N4Iterate.iterate_facts.2.2.1 v₀ hv).hasStrictFDerivAt
  let B := matrixContinuousEquiv Bm hB
  have hconj : ∀ (z : Fin 6 → ℝ) (i : Fin 6),
      B (fderiv ℝ coordMap v₀ z) i = lam i * B z i := by
    intro z i
    change Bm.mulVec (fderiv ℝ coordMap v₀ z) i = lam i * Bm.mulVec z i
    rw [coord_fderiv_mulVec v₀ z hv, Matrix.mulVec_mulVec, hdiag,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  obtain ⟨W, hW, hvW, hretained⟩ :=
    FixedPoints.Helpers.N4Retained.exists_open_retained_dimH_le
      coordMap v₀ (fderiv ℝ coordMap v₀) hf B lam hconj I a b ha hb hab hI hI'
  refine ⟨W, hW, hvW, ?_⟩
  calc
    dimH {v : Fin 6 → ℝ | v ∈ W ∧ (corrOfVec v).det = 0 ∧
        ∀ k : ℕ, coordMap^[k] v ∈ W} ≤
        dimH {v : Fin 6 → ℝ | v ∈ W ∧ v ∈ Set.univ ∧
          ∀ k : ℕ, coordMap^[k] v ∈ W} :=
      dimH_mono (fun v hv => ⟨hv.1, Set.mem_univ v, hv.2.2⟩)
    _ ≤ dimH ((fun (p : Fin 6 → ℝ) (i : {i : Fin 6 // i ∉ I}) => B p i.1) ''
        (Set.univ ∩ W)) := hretained Set.univ
    _ ≤ (4 : ENNReal) := dimH_complement_le_four I hcard _
    _ < (5 : ENNReal) := by norm_num

end FixedPoints.Helpers.N4Diag
