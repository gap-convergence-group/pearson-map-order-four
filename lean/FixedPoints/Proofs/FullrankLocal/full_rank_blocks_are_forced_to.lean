import FixedPoints.Defs
open Matrix BigOperators
open FixedPoints.FullrankLocal
namespace FixedPoints.Proofs.FullrankLocal.full_rank_blocks_are_forced_to

theorem solution :
    ∀ (n : ℕ) (hn : 0 < n)
  (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (w : Fin n → ℝ),
  IsOrthProj P →
  P.rank = n →
  t = ∑ i, ((P *ᵥ ones n) i) ^ 2 →
  w = (Real.sqrt t)⁻¹ • (P *ᵥ ones n) →
  P = 1 ∧ t = (n : ℝ) ∧ w = (Real.sqrt (n : ℝ))⁻¹ • ones n := by
  intro n hn P t w hP hrank ht hw
  have hsurj : Function.Surjective P.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using hrank
  have hidentity : P = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨u, hu⟩ := hsurj v
    change P *ᵥ u = v at hu
    rw [← hu, Matrix.one_mulVec, Matrix.mulVec_mulVec, hP.1]
  have ht' : t = (n : ℝ) := by
    simpa [hidentity, ones] using ht
  exact ⟨hidentity, ht', by simpa [hidentity, ht'] using hw⟩

end FixedPoints.Proofs.FullrankLocal.full_rank_blocks_are_forced_to
