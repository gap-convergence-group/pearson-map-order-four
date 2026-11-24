import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.CFP.classification_count_rank_one_fixed_points
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.seven_four_dimensional_sign_fixed_points

lemma mixed_signs (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1)
    (hpos : s ≠ ones 4) (hneg : s ≠ -ones 4) :
    (∃ i, s i = -1) ∧ (∃ j, s j = 1) := by
  constructor
  · by_contra h
    apply hpos
    funext i
    rcases hs i with hi | hi
    · exact (h ⟨i, hi⟩).elim
    · exact hi
  · by_contra h
    apply hneg
    funext i
    rcases hs i with hi | hi
    · exact hi
    · exact (h ⟨i, hi⟩).elim

lemma fixed_of_pearson (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : NaturalDomain R) (hfixed : pearson R = R) :
    R ∈ FixedPointSet 4 := by
  refine ⟨hR, ?_⟩
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR
  ext i j
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hfixed
  simp only [pearson, mul_diagonal, diagonal_mul] at he
  simp only [D, mul_diagonal, diagonal_mul]
  have hi := ne_of_gt (hd i)
  have hj := ne_of_gt (hd j)
  calc
    (R * H 4 * R) i j =
        rowLen R i * (rowLen R i)⁻¹ * (R * H 4 * R) i j *
          (rowLen R j)⁻¹ * rowLen R j := by field_simp
    _ = rowLen R i * R i j * rowLen R j := by rw [← he]; ring

lemma sign_fixed_iff (R : Matrix (Fin 4) (Fin 4) ℝ) :
    (∃ s : Fin 4 → ℝ, (∀ i, s i = -1 ∨ s i = 1) ∧
      s ≠ ones 4 ∧ s ≠ -ones 4 ∧ R = vecMulVec s s) ↔
    R ∈ FixedPointSet 4 ∧ R.rank = 1 := by
  have hc := FixedPoints.CFP.classification_count_rank_one_fixed_points 4 (by norm_num)
  constructor
  · rintro ⟨s, hs, hp, hn, rfl⟩
    have hdom := (hc.2.1 s hs).1.mpr (mixed_signs s hs hp hn)
    exact ⟨fixed_of_pearson _ hdom ((hc.2.1 s hs).2 hdom),
      ((hc.1 _).mpr ⟨s, hs, rfl⟩).2.2⟩
  · rintro ⟨hfixed, hrank⟩
    have hdom : NaturalDomain R := hfixed.1
    obtain ⟨s, hs, rfl⟩ := (hc.1 R).mp ⟨hdom.1, hdom.2.1, hrank⟩
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := (hc.2.1 s hs).1.mp hdom
    refine ⟨s, hs, ?_, ?_, rfl⟩
    · intro h
      have he := congrFun h i
      norm_num [ones, hi] at he
    · intro h
      have he := congrFun h j
      norm_num [ones, hj] at he

theorem solution :
    ∀ (_hp : 2 ≤ (4 : ℕ)) (S4 : Set (Matrix (Fin 4) (Fin 4) ℝ)),
  S4 = {R | ∃ s : Fin 4 → ℝ,
    (∀ i, s i = -1 ∨ s i = 1) ∧
    s ≠ ones 4 ∧ s ≠ -ones 4 ∧ R = vecMulVec s s} →
  S4.ncard = 7 ∧
  ∀ R ∈ S4,
    R.rank = 1 ∧
    R ∈ FixedPointSet 4 ∧
    (∀ i, 0 < rowLen R i) ∧
    ∃ s : Fin 4 → ℝ,
      (∀ i, s i = -1 ∨ s i = 1) ∧
      (∃ i j, s i ≠ s j) ∧ R = vecMulVec s s := by
  intro hp S4 hS4
  have hset : S4 = {R : Matrix (Fin 4) (Fin 4) ℝ |
      R ∈ FixedPointSet 4 ∧ R.rank = 1} := by
    rw [hS4]
    ext R
    exact sign_fixed_iff R
  constructor
  · rw [hset]
    simpa using
      (FixedPoints.CFP.classification_count_rank_one_fixed_points 4 hp).2.2.2
  · intro R hR
    have hprops : R ∈ FixedPointSet 4 ∧ R.rank = 1 := by
      rw [hset] at hR
      exact hR
    refine ⟨hprops.2, hprops.1,
      FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hprops.1.1, ?_⟩
    rw [hS4] at hR
    obtain ⟨s, hs, hp, hn, hRs⟩ := hR
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := mixed_signs s hs hp hn
    refine ⟨s, hs, ⟨i, j, ?_⟩, hRs⟩
    rw [hi, hj]
    norm_num

end FixedPoints.Proofs.FPC.seven_four_dimensional_sign_fixed_points
