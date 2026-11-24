import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.CFP.cardinality_pearson_fixed_points
import FixedPoints.Cards.CFP.classification_count_rank_one_fixed_points
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.complete_three_dimensional_classification

set_option maxHeartbeats 2000000

private def mat (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a, b; a, 1, c; b, c, 1]

private noncomputable def candidate : Fin 7 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![mat (-1) (-1) 1, mat (-1) 1 (-1), mat 1 (-1) (-1),
    mat (-1) 0 0, mat 0 (-1) 0, mat 0 0 (-1), mat (-1/2) (-1/2) (-1/2)]

private lemma candidate_injective : Function.Injective candidate := by
  intro i j h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) h
  fin_cases i <;> fin_cases j <;> norm_num [candidate, mat] at *

private lemma candidate_psd (k : Fin 7) : (candidate k).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [candidate, mat, Matrix.conjTranspose_apply]
  · intro x
    fin_cases k <;>
      norm_num [candidate, mat, dotProduct, mulVec, Fin.sum_univ_succ] <;>
      nlinarith [sq_nonneg (x 0 - x 1 - x 2),
        sq_nonneg (x 0 - x 1 + x 2), sq_nonneg (x 0 + x 1 - x 2),
        sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

private lemma candidate_fixed (k : Fin 7) : candidate k ∈ FixedPointSet 3 := by
  refine ⟨⟨candidate_psd k, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases k <;> fin_cases i <;> norm_num [candidate, mat]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    fin_cases k <;> norm_num [candidate, mat, onesMat] at *
  · ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [candidate, mat, D, rowLen, rowLenSq, H, onesMat,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;>
      ring_nf <;> norm_num

private lemma fixed_iff (R : Matrix (Fin 3) (Fin 3) ℝ) :
    R ∈ FixedPointSet 3 ↔ NaturalDomain R ∧ pearson R = R := by
  constructor
  · rintro ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    have hd := FixedPoints.Goal.every_d_i_is_positive_on 3 (by norm_num) R hdom
    ext i j
    simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [heq]
    simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc,
      ne_of_gt (hd i), ne_of_gt (hd j)]
  · rintro ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    have hd := FixedPoints.Goal.every_d_i_is_positive_on 3 (by norm_num) R hdom
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) heq
    simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp [ne_of_gt (hd i), ne_of_gt (hd j)] at hij
    nlinarith only [hij]

private lemma fixed_card : (FixedPointSet 3).ncard = 7 := by
  have h := (FixedPoints.CFP.cardinality_pearson_fixed_points 3 (by norm_num)).2.1 rfl
  have hn := congrArg Cardinal.toNat h
  simpa [← Nat.card_coe_set_eq, Nat.card] using hn

private lemma fixed_range : FixedPointSet 3 = Set.range candidate := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · rintro M ⟨i, rfl⟩
    exact candidate_fixed i
  · rw [fixed_card, Set.ncard_range_of_injective candidate_injective]
    norm_num
  · exact Set.finite_of_ncard_ne_zero (by rw [fixed_card]; norm_num)

private def RankCase (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R.rank = 1 ∧ ∃ s : Fin 3 → ℝ,
    (∀ i, s i = -1 ∨ s i = 1) ∧
    s ≠ ones 3 ∧ s ≠ -ones 3 ∧ R = vecMulVec s s

private lemma rank_case_iff (R : Matrix (Fin 3) (Fin 3) ℝ) :
    RankCase R ↔ R ∈ FixedPointSet 3 ∧ R.rank = 1 := by
  have hc := FixedPoints.CFP.classification_count_rank_one_fixed_points 3 (by norm_num)
  constructor
  · rintro ⟨hr, s, hs, hp, hm, rfl⟩
    have hmix : (∃ i, s i = -1) ∧ (∃ i, s i = 1) := by
      constructor
      · by_contra h
        push Not at h
        apply hp
        funext i
        exact (hs i).resolve_left (h i)
      · by_contra h
        push Not at h
        apply hm
        funext i
        exact (hs i).resolve_right (h i)
    have hdom := (hc.2.1 s hs).1.mpr hmix
    exact ⟨(fixed_iff _).mpr ⟨hdom, (hc.2.1 s hs).2 hdom⟩, hr⟩
  · rintro ⟨hf, hr⟩
    obtain ⟨s, hs, he⟩ := (hc.1 R).mp ⟨hf.1.1, hf.1.2.1, hr⟩
    refine ⟨hr, s, hs, ?_, ?_, he⟩
    · intro h
      apply hf.1.2.2
      rw [he, h]
      ext i j
      simp [vecMulVec, ones, onesMat]
    · intro h
      apply hf.1.2.2
      rw [he, h]
      ext i j
      simp [vecMulVec, ones, onesMat]

private lemma rank_case_sign (s : Fin 3 → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1)
    (hm : ∃ i, s i = -1) (hp : ∃ i, s i = 1) :
    RankCase (vecMulVec s s) := by
  have hc := FixedPoints.CFP.classification_count_rank_one_fixed_points 3 (by norm_num)
  have hdom := (hc.2.1 s hs).1.mpr ⟨hm, hp⟩
  exact (rank_case_iff _).mpr
    ⟨(fixed_iff _).mpr ⟨hdom, (hc.2.1 s hs).2 hdom⟩,
      ((hc.1 _).mpr ⟨s, hs, rfl⟩).2.2⟩

private lemma rank_case_candidates :
    RankCase (candidate 0) ∧ RankCase (candidate 1) ∧ RankCase (candidate 2) := by
  have h (s : Fin 3 → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1)
      (hm : ∃ i, s i = -1) (hp : ∃ i, s i = 1)
      (M : Matrix (Fin 3) (Fin 3) ℝ) (he : M = vecMulVec s s) : RankCase M := by
    rw [he]
    exact rank_case_sign s hs hm hp
  refine ⟨?_, ?_, ?_⟩
  · apply h ![1, -1, -1]
    · intro i; fin_cases i <;> norm_num
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [candidate, mat, vecMulVec]
  · apply h ![1, -1, 1]
    · intro i; fin_cases i <;> norm_num
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [candidate, mat, vecMulVec]
  · apply h ![1, 1, -1]
    · intro i; fin_cases i <;> norm_num
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [candidate, mat, vecMulVec]

private lemma rank_case_card : {M | RankCase M}.ncard = 3 := by
  have he : {M | RankCase M} = {M : Matrix (Fin 3) (Fin 3) ℝ |
      M ∈ FixedPointSet 3 ∧ M.rank = 1} := by
    ext M
    exact rank_case_iff M
  rw [he]
  have hc := (FixedPoints.CFP.classification_count_rank_one_fixed_points 3 (by norm_num)).2.2.2
  norm_num at hc
  exact hc

private lemma mix_perm (π : Equiv.Perm (Fin 3)) :
    (mat (-1) 0 0).submatrix π π = mat (-1) 0 0 ∨
    (mat (-1) 0 0).submatrix π π = mat 0 (-1) 0 ∨
    (mat (-1) 0 0).submatrix π π = mat 0 0 (-1) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  simp only [← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.submatrix_apply]
  generalize h0 : π 0 = a at *
  generalize h1 : π 1 = b at *
  generalize h2 : π 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [mat, h0, h1, h2] at *

private def MixCase (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin 3), R = (mat (-1) 0 0).submatrix π π

private lemma mix_case_iff (R : Matrix (Fin 3) (Fin 3) ℝ) :
    MixCase R ↔ R = candidate 3 ∨ R = candidate 4 ∨ R = candidate 5 := by
  constructor
  · rintro ⟨π, rfl⟩
    exact mix_perm π
  · rintro (rfl | rfl | rfl)
    · exact ⟨Equiv.refl _, rfl⟩
    · refine ⟨Equiv.swap 1 2, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [candidate, mat, Matrix.submatrix_apply, Equiv.swap_apply_def]
    · refine ⟨Equiv.swap 0 2, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [candidate, mat, Matrix.submatrix_apply, Equiv.swap_apply_def]

private lemma mix_range :
    Set.range (fun π : Equiv.Perm (Fin 3) => (mat (-1) 0 0).submatrix π π) =
      {candidate 3, candidate 4, candidate 5} := by
  ext M
  simpa only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    MixCase, eq_comm] using mix_case_iff M

private lemma mix_card :
    (Set.range (fun π : Equiv.Perm (Fin 3) => (mat (-1) 0 0).submatrix π π)).ncard = 3 := by
  rw [mix_range]
  apply Set.ncard_eq_three.mpr
  refine ⟨candidate 3, candidate 4, candidate 5, ?_, ?_, ?_, rfl⟩
  · exact candidate_injective.ne (by decide)
  · exact candidate_injective.ne (by decide)
  · exact candidate_injective.ne (by decide)

theorem solution :
    ∀ (R : Matrix (Fin 3) (Fin 3) ℝ),
  ((NaturalDomain R ∧ pearson R = R) ↔
    (R.rank = 1 ∧ ∃ s : Fin 3 → ℝ,
      (∀ i, s i = -1 ∨ s i = 1) ∧
      s ≠ ones 3 ∧ s ≠ -ones 3 ∧ R = vecMulVec s s) ∨
    (∃ π : Equiv.Perm (Fin 3),
      R = (!![1, -1, 0; -1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).submatrix π π) ∨
    R = !![1, -1 / 2, -1 / 2; -1 / 2, 1, -1 / 2; -1 / 2, -1 / 2, 1]) ∧
  ({M : Matrix (Fin 3) (Fin 3) ℝ | M.rank = 1 ∧ ∃ s : Fin 3 → ℝ,
    (∀ i, s i = -1 ∨ s i = 1) ∧
    s ≠ ones 3 ∧ s ≠ -ones 3 ∧ M = vecMulVec s s}).ncard = 3 ∧
  (Set.range (fun π : Equiv.Perm (Fin 3) =>
    (!![1, -1, 0; -1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).submatrix π π)).ncard = 3 ∧
  ({M : Matrix (Fin 3) (Fin 3) ℝ | NaturalDomain M ∧ pearson M = M}).ncard = 7 := by
  intro R
  change ((NaturalDomain R ∧ pearson R = R ↔
    RankCase R ∨ MixCase R ∨ R = candidate 6) ∧
    {M | RankCase M}.ncard = 3 ∧
    (Set.range (fun π : Equiv.Perm (Fin 3) => (mat (-1) 0 0).submatrix π π)).ncard = 3 ∧
    {M : Matrix (Fin 3) (Fin 3) ℝ | NaturalDomain M ∧ pearson M = M}.ncard = 7)
  refine ⟨?_, rank_case_card, mix_card, ?_⟩
  · rw [← fixed_iff R, fixed_range]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl rank_case_candidates.1
      · exact Or.inl rank_case_candidates.2.1
      · exact Or.inl rank_case_candidates.2.2
      · exact Or.inr (Or.inl ((mix_case_iff _).mpr (Or.inl rfl)))
      · exact Or.inr (Or.inl ((mix_case_iff _).mpr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl ((mix_case_iff _).mpr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr rfl)
    · rintro (hr | hm | he)
      · rw [← fixed_range]
        exact ((rank_case_iff R).mp hr).1
      · rcases (mix_case_iff R).mp hm with rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · exact ⟨6, he.symm⟩
  · have he : {M : Matrix (Fin 3) (Fin 3) ℝ | NaturalDomain M ∧ pearson M = M} =
        FixedPointSet 3 := by
      ext M
      exact (fixed_iff M).symm
    rw [he]
    exact fixed_card

end FixedPoints.Proofs.CFP.complete_three_dimensional_classification
