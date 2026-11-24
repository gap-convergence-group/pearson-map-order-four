import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
open Matrix Polynomial
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.squared_cross_entry_certificate_coupled_representative

private noncomputable def a (c : ℝ) : ℝ := (3 - 2 * c + 11 * c ^ 2) / 4
private noncomputable def b (c : ℝ) : ℝ := (11 - 2 * c + 3 * c ^ 2) / 4
private noncomputable def n (c : ℝ) : ℝ := 7 * c / 2 - (1 + c ^ 2) / 4

private lemma scatter (c : ℝ) :
    W c * H 4 * W c =
      !![a c, n c, n c, -n c;
         n c, b c, b c, -b c;
         n c, b c, b c, -b c;
         -n c, -b c, -b c, b c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.vecMul, dotProduct, Finset.filter_singleton, a, b, n] <;> ring

private lemma certificate (c : ℝ) :
    n c ^ 2 - c ^ 2 * a c * b c =
      (1 - c ^ 2) * (33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1) / 16 := by
  dsimp [a, b, n]
  ring

private lemma cross_certificate (c : ℝ) (j : Fin 4) (hj : j ≠ 0) :
    (W c * H 4 * W c) 0 j ^ 2 -
      c ^ 2 * (W c * H 4 * W c) 0 0 * (W c * H 4 * W c) j j =
      (1 - c ^ 2) * (33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1) / 16 := by
  rw [scatter]
  fin_cases j
  · exact (hj rfl).elim
  · simpa using certificate c
  · simpa using certificate c
  · simpa using certificate c

private lemma interval_signs (c : ℝ) (hl : 121 / 1000 < c) (hu : c < 122 / 1000) :
    0 < c ∧ 0 < 1 - c ^ 2 ∧ 0 < n c := by
  have hc : 0 < c := by linarith
  have hsq : c ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 / 4 - c by linarith)
      (show 0 < 1 / 4 + c by linarith)]
  dsimp [n]
  exact ⟨hc, by nlinarith, by nlinarith⟩

private lemma unsquared (c : ℝ) (hl : 121 / 1000 < c) (hu : c < 122 / 1000)
    (hp : 33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0) :
    n c / Real.sqrt (a c * b c) = c := by
  obtain ⟨hc, _, hn⟩ := interval_signs c hl hu
  have ha : 0 < a c := by dsimp [a]; nlinarith [sq_nonneg c]
  have hb : 0 < b c := by dsimp [b]; nlinarith [sq_nonneg c]
  have hab : 0 < a c * b c := mul_pos ha hb
  have hs : 0 < Real.sqrt (a c * b c) := Real.sqrt_pos.mpr hab
  have hcert := certificate c
  rw [hp, mul_zero, zero_div] at hcert
  have heq : n c ^ 2 = (c * Real.sqrt (a c * b c)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hab.le]
    nlinarith only [hcert]
  apply (div_eq_iff (ne_of_gt hs)).mpr
  exact (sq_eq_sq₀ hn.le (mul_nonneg hc.le hs.le)).mp heq

theorem solution :
    ∀ (hroot : ∃! c : ℝ,
    (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
  (fun S : ℝ → Matrix (Fin 4) (Fin 4) ℝ =>
    (∀ j : Fin 4, j ≠ 0 →
      ∃ f : ℝ[X],
        (∀ c : ℝ, f.eval c =
          S c 0 j ^ 2 - c ^ 2 * S c 0 0 * S c j j) ∧
        f % (33 * X ^ 4 - 28 * X ^ 3 + 166 * X ^ 2 - 28 * X + 1) = 0) ∧
    (∀ c : ℝ, 121 / 1000 < c → c < 122 / 1000 →
      0 < c ∧ 0 < 1 - c ^ 2 ∧ 0 < 7 * c / 2 - (1 + c ^ 2) / 4) ∧
    (∀ j : Fin 4, j ≠ 0 →
      S FPC.cStar 0 j /
          Real.sqrt (S FPC.cStar 0 0 * S FPC.cStar j j) =
        FPC.W FPC.cStar 0 j))
    (fun c => FPC.W c * H 4 * FPC.W c) := by
  intro hroot
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    refine ⟨(C (1 / 16) * (1 - X ^ 2)) *
      (33 * X ^ 4 - 28 * X ^ 3 + 166 * X ^ 2 - 28 * X + 1), ?_, ?_⟩
    · intro c
      rw [cross_certificate c j hj]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      ring
    · apply EuclideanDomain.mod_eq_zero.mpr
      refine ⟨C (1 / 16) * (1 - X ^ 2), ?_⟩
      ring
  · intro c hl hu
    exact interval_signs c hl hu
  · have hstar : (121 / 1000 < cStar ∧ cStar < 122 / 1000) ∧
        33 * cStar ^ 4 - 28 * cStar ^ 3 + 166 * cStar ^ 2 - 28 * cStar + 1 = 0 := by
      unfold cStar
      rw [dite_eq_left hroot]
      exact Classical.choose_spec hroot.exists
    have heq := unsquared cStar hstar.1.1 hstar.1.2 hstar.2
    intro j hj
    rw [scatter]
    fin_cases j <;> simp_all [W, neg_div]

end FixedPoints.Proofs.FPC.squared_cross_entry_certificate_coupled_representative
