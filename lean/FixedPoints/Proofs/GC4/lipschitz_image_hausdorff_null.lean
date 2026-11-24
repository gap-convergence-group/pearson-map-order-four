import FixedPoints.Base

/-! Proof of card `lipschitz_image_hausdorff_null` (01a2067e-72dc). -/

open MeasureTheory

namespace FixedPoints.Proofs.GC4.lipschitz_image_hausdorff_null

/-- A locally Lipschitz image of a subset of `ℝ^d` with `d < 5` is `μH[5]`-null:
its Hausdorff dimension is at most `dimH A ≤ d < 5`. -/
theorem solution :
    ∀ (d : ℕ), d < 5 →
      ∀ (A : Set (Fin d → ℝ)) (Γ : (Fin d → ℝ) → (Fin 6 → ℝ)),
        LocallyLipschitzOn A Γ →
        μH[5] (Γ '' A) = 0 := by
  intro d hd A Γ hΓ
  have h1 : dimH (Γ '' A) ≤ dimH A := dimH_image_le_of_locally_lipschitzOn fun x hx => hΓ hx
  have h2 : dimH A ≤ d := by
    calc dimH A ≤ dimH (Set.univ : Set (Fin d → ℝ)) := dimH_mono (Set.subset_univ _)
      _ = d := Real.dimH_univ_pi_fin d
  have h3 : dimH (Γ '' A) < ((5 : NNReal) : ENNReal) := by
    refine lt_of_le_of_lt (h1.trans h2) ?_
    exact_mod_cast hd
  have := hausdorffMeasure_of_dimH_lt h3
  simpa using this

end FixedPoints.Proofs.GC4.lipschitz_image_hausdorff_null
