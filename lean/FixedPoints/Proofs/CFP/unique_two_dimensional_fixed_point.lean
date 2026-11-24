import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
import FixedPoints.Cards.CFP.classification_count_rank_one_fixed_points
open Matrix
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.unique_two_dimensional_fixed_point

theorem solution :
    ∀ (R : Matrix (Fin 2) (Fin 2) ℝ),
  ((NaturalDomain R ∧ pearson R = R) →
    R.rank = 1) ∧
  ((NaturalDomain R ∧ pearson R = R) ↔
    R = !![1, -1; -1, 1]) := by
  intro R
  have hrank : (NaturalDomain R ∧ pearson R = R) → R.rank = 1 := by
    rintro ⟨hR, hfixed⟩
    obtain ⟨heq, hle, _⟩ :=
      FixedPoints.CFP.rank_bound_singular_fixed_points 2 (by norm_num) R hR
    rw [hfixed] at heq
    have hne : R.rank ≠ 0 := by
      intro hz
      have hzero : R.mulVecLin = 0 :=
        LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
      have h00 := congrArg
        (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f (Pi.single 0 1) 0) hzero
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, hR.2.1 0] using h00
    omega
  refine ⟨hrank, ?_⟩
  constructor
  · intro h
    obtain ⟨s, hs, hRs⟩ :=
      (FixedPoints.CFP.classification_count_rank_one_fixed_points 2 (by norm_num)).1 R
        |>.mp ⟨h.1.1, h.1.2.1, hrank h⟩
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1
    · exfalso
      apply h.1.2.2
      rw [hRs]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec, onesMat, h0, h1]
    · rw [hRs]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec, h0, h1]
    · rw [hRs]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec, h0, h1]
    · exfalso
      apply h.1.2.2
      rw [hRs]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec, onesMat, h0, h1]
  · intro hR
    let s : Fin 2 → ℝ := ![1, -1]
    have hs : ∀ i, s i = -1 ∨ s i = 1 := by
      intro i
      fin_cases i <;> norm_num [s]
    have hmat : vecMulVec s s = (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec, s]
    obtain ⟨hdom, hfixed⟩ :=
      (FixedPoints.CFP.classification_count_rank_one_fixed_points 2 (by norm_num)).2.1 s hs
    have hd : NaturalDomain (vecMulVec s s) :=
      hdom.mpr ⟨⟨1, by norm_num [s]⟩, ⟨0, by norm_num [s]⟩⟩
    rw [hR, ← hmat]
    exact ⟨hd, hfixed hd⟩

end FixedPoints.Proofs.CFP.unique_two_dimensional_fixed_point
