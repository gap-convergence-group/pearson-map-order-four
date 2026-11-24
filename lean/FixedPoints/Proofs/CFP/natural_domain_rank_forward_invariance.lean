import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.FPC.only_correlation_matrix_constant_row
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
import FixedPoints.Cards.CFP.exact_natural_domain_pearson_map
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.natural_domain_rank_forward_invariance

theorem solution :
    ∀ (p : ℕ), 2 ≤ p →
  (∀ R : Matrix (Fin p) (Fin p) ℝ,
    (R.PosSemidef ∧ ∀ i : Fin p, R i i = 1) →
      ((∃ (i : Fin p) (c : ℝ), ∀ j : Fin p, R i j = c) ↔ R = onesMat p)) ∧
  ({R : Matrix (Fin p) (Fin p) ℝ |
      R.PosSemidef ∧ (∀ i : Fin p, R i i = 1) ∧ ∀ i : Fin p, 0 < rowLen R i} =
    {R : Matrix (Fin p) (Fin p) ℝ | NaturalDomain R}) ∧
  (∀ R : Matrix (Fin p) (Fin p) ℝ, NaturalDomain R →
    (pearson R).rank = (R * H p).rank ∧
    (R * H p).rank ≤ min R.rank (p - 1) ∧
    NaturalDomain (pearson R)) ∧
  (∀ R : Matrix (Fin p) (Fin p) ℝ, R ∈ FixedPointSet p → R.det = 0) ∧
  (∀ R : Matrix (Fin p) (Fin p) ℝ, NaturalDomain R →
    ∀ n : ℕ, NaturalDomain ((pearson^[n]) R) ∧
      ∀ i : Fin p, 0 < rowLen ((pearson^[n]) R) i) := by
  intro p hp
  have hp1 : 1 ≤ p := by omega
  have hforward := FixedPoints.CFP.forward_invariance_natural_domain p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    exact (FixedPoints.FPC.only_correlation_matrix_constant_row p hp R hR.1 hR.2).1
  · ext R
    constructor
    · rintro ⟨hR, hdiag, hlen⟩
      exact ⟨hR, hdiag,
        ((FixedPoints.CFP.exact_natural_domain_pearson_map p hp).1 R hR hdiag).mp
          (fun i j => mul_pos (hlen i) (hlen j))⟩
    · intro hR
      exact ⟨hR.1, hR.2.1, FixedPoints.Goal.every_d_i_is_positive_on p hp1 R hR⟩
  · intro R hR
    have hrank := FixedPoints.CFP.rank_bound_singular_fixed_points p hp R hR
    exact ⟨hrank.1, hrank.2.1, hforward.1 R hR⟩
  · intro R hR
    have hnd : NaturalDomain R := hR.1
    have hlen := FixedPoints.Goal.every_d_i_is_positive_on p hp1 R hnd
    have hleft : diagonal (fun i => (rowLen R i)⁻¹) * D R = 1 := by
      simp [D, Matrix.diagonal_mul_diagonal, fun i => ne_of_gt (hlen i)]
    have hright : D R * diagonal (fun i => (rowLen R i)⁻¹) = 1 := by
      simp [D, Matrix.diagonal_mul_diagonal, fun i => ne_of_gt (hlen i)]
    have hfixed : pearson R = R := by
      unfold pearson
      rw [hR.2]
      calc
        _ = (diagonal (fun i => (rowLen R i)⁻¹) * D R) * R *
            (D R * diagonal (fun i => (rowLen R i)⁻¹)) := by
          simp only [Matrix.mul_assoc]
        _ = R := by rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
    exact (FixedPoints.CFP.rank_bound_singular_fixed_points p hp R hnd).2.2 hfixed
  · intro R hR n
    induction n with
    | zero =>
        exact ⟨hR, FixedPoints.Goal.every_d_i_is_positive_on p hp1 R hR⟩
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hnd := hforward.1 _ ih.1
        exact ⟨hnd, FixedPoints.Goal.every_d_i_is_positive_on p hp1 _ hnd⟩

end FixedPoints.Proofs.CFP.natural_domain_rank_forward_invariance
