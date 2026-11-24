import FixedPoints.Defs
import FixedPoints.Group
open scoped Matrix.Norms.Frobenius
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.analyticity_pearson_map

noncomputable def entryCLM (p : ℕ) (i j : Fin p) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A => A i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem solution :
    ∀ (p : ℕ), 2 ≤ p →
  IsOpen {R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) |
    ∀ i : Fin p, 0 < rowLen (R : Matrix (Fin p) (Fin p) ℝ) i} ∧
  AnalyticOnNhd ℝ
    (fun R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
      pearson (R : Matrix (Fin p) (Fin p) ℝ))
    {R | ∀ i : Fin p, 0 < rowLen (R : Matrix (Fin p) (Fin p) ℝ) i} := by
  intro p _hp
  have hinc : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
        (R : Matrix (Fin p) (Fin p) ℝ)) :=
    (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)).subtypeL.contDiff
  have hquad : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
        (R : Matrix (Fin p) (Fin p) ℝ) * H p * R) :=
    (hinc.mul contDiff_const).mul hinc
  have hsq (i : Fin p) : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
        rowLenSq (R : Matrix (Fin p) (Fin p) ℝ) i) :=
    (entryCLM p i i).contDiff.comp hquad
  constructor
  · have hc (i : Fin p) : Continuous
        (fun R : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
          rowLen (R : Matrix (Fin p) (Fin p) ℝ) i) :=
      (hsq i).continuous.sqrt
    simpa only [Set.ofPred_forall] using
      (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (hc i)))
  · intro R hR
    have hd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun S : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
          fun i => (rowLen (S : Matrix (Fin p) (Fin p) ℝ) i)⁻¹) R := by
      apply contDiffAt_pi.mpr
      intro i
      have hpos : 0 < rowLenSq (R : Matrix (Fin p) (Fin p) ℝ) i :=
        Real.sqrt_pos.mp (hR i)
      exact ((hsq i).contDiffAt.sqrt hpos.ne').inv (hR i).ne'
    have hdiag : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun S : selfAdjoint (Matrix (Fin p) (Fin p) ℝ) =>
          Matrix.diagonal (fun i => (rowLen (S : Matrix (Fin p) (Fin p) ℝ) i)⁻¹)) R :=
      (Matrix.diagonalLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp R hd
    exact ((hdiag.mul hquad.contDiffAt).mul hdiag).analyticAt

end FixedPoints.Proofs.CFP.analyticity_pearson_map
