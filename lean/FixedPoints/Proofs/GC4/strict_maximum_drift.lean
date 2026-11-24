import FixedPoints.Defs
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Defs
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.strict_maximum_drift

lemma h_perm (π : Equiv.Perm (Fin 4)) : (H 4).submatrix π π = H 4 := by
  ext i j
  simp [H, onesMat, Matrix.one_apply]

lemma centered_perm (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) :
    R.submatrix π π * H 4 * R.submatrix π π = (R * H 4 * R).submatrix π π := by
  calc
    _ = R.submatrix π π * (H 4).submatrix π π * R.submatrix π π := by rw [h_perm]
    _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

lemma pearson_perm (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) :
    pearson (R.submatrix π π) = (pearson R).submatrix π π := by
  have hd : ∀ i, rowLen (R.submatrix π π) i = rowLen R (π i) := by
    intro i
    simp only [rowLen, rowLenSq, centered_perm, Matrix.submatrix_apply]
  ext i j
  simp only [pearson, Matrix.submatrix_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, hd, centered_perm]

lemma feasible (a b c : ℝ) (h : (antipodalForm a b c).PosSemidef) :
    c ^ 2 ≤ 1 ∧ 0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
  have h2 := (h.submatrix (![2, 3] : Fin 2 → Fin 4)).det_nonneg
  have h3 := (h.submatrix (![0, 2, 3] : Fin 3 → Fin 4)).det_nonneg
  norm_num [Matrix.det_fin_two, Matrix.det_fin_three, Matrix.submatrix,
    antipodalForm] at h2 h3
  constructor <;> nlinarith

lemma polynomial_drift (x t c : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (ht : t ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hdet : 0 ≤ 1 - c ^ 2 - x * (1 - 2 * t * c + t ^ 2)) :
    (8 + x * (3 + 3 * t ^ 2 - 2 * t)) * (8 * x + 3 - 2 * c + 3 * c ^ 2) <
      (11 - c + (3 * c - 1) * t) ^ 2 := by
  have htlo : -1 ≤ t := by nlinarith [sq_nonneg (t + 1)]
  have hthi : t ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
  have hp : 0 ≤ 9*c^2*t^2 - 6*c^2*t + 9*c^2 - 6*c*t^2 + 68*c*t - 6*c +
      t^2 - 22*t + 65 := by
    have hmid : 0 ≤ 28 - 8*t - 4*t^2 := by nlinarith
    have hend : 0 ≤ t^2 + 10*t + 17 := by nlinarith [sq_nonneg t]
    have hfirst : 0 ≤ (1-c)^2 * 4 * (1-t) * (5-t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num))
        (by linarith)) (by linarith)
    have hsecond := mul_nonneg (show 0 ≤ 1-c^2 by linarith) hmid
    have hthird := mul_nonneg (sq_nonneg (1+c)) hend
    nlinarith only [hfirst, hsecond, hthird]
  have hk : 0 < 3 + 3*t^2 - 2*t := by nlinarith [sq_nonneg (t-1)]
  have hstrict := mul_pos (show 0 < 1-x by linarith)
    (add_pos_of_nonneg_of_pos hp (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) hx) hk))
  nlinarith only [hstrict, hdet]

lemma ratio_drift (a b c : ℝ) (ha : 0 < |a|) (ha1 : |a| < 1)
    (hb : |b| ≤ |a|) (hc : c^2 ≤ 1)
    (hdet : 0 ≤ 1 + 2*a*b*c - a^2 - b^2 - c^2) :
    |a| < |(((11-c)*a + (3*c-1)*b)/4) /
      (Real.sqrt (2 + (3*a^2 + 3*b^2 - 2*a*b)/4) *
       Real.sqrt (2*a^2 + (3-2*c+3*c^2)/4))| := by
  have hane : a ≠ 0 := by intro h; simp [h] at ha
  let t := b / a
  have hbt : b = a*t := by dsimp [t]; field_simp
  have ht : t^2 ≤ 1 := by
    have hab : b^2 ≤ a^2 := sq_le_sq.mpr hb
    dsimp [t]
    rw [div_pow]
    exact (div_le_one (sq_pos_of_ne_zero hane)).2 hab
  have hx : 0 < a^2 := sq_pos_of_ne_zero hane
  have hx1 : a^2 < 1 := (sq_lt_one_iff_abs_lt_one a).mpr ha1
  have hdt : 0 ≤ 1-c^2-a^2*(1-2*t*c+t^2) := by
    rw [hbt] at hdet
    nlinarith only [hdet]
  have hp := polynomial_drift (a^2) t c hx hx1 ht hc hdt
  let A := 2 + (3*a^2+3*b^2-2*a*b)/4
  let B := 2*a^2+(3-2*c+3*c^2)/4
  let N := ((11-c)*a+(3*c-1)*b)/4
  have hA : 0 < A := by dsimp [A]; nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg (c-1), sq_nonneg a]
  have hcert : a^2*(A*B) < N^2 := by
    have hmul := mul_pos hx (sub_pos.mpr hp)
    dsimp [A, B, N]
    rw [hbt]
    nlinarith only [hmul]
  have hden : 0 < Real.sqrt A * Real.sqrt B :=
    mul_pos (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hB)
  have hsq : (Real.sqrt A * Real.sqrt B)^2 = A*B := by
    rw [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  change |a| < |N / (Real.sqrt A * Real.sqrt B)|
  rw [abs_div, abs_of_pos hden, lt_div_iff₀ hden]
  apply (sq_lt_sq₀ (mul_nonneg (abs_nonneg a) hden.le) (abs_nonneg N)).mp
  simpa only [mul_pow, sq_abs, hsq] using hcert

lemma pearson_entries (a b c : ℝ) :
    pearson (antipodalForm a b c) 0 2 =
      (((11-c)*a+(3*c-1)*b)/4) /
      (Real.sqrt (2+(3*a^2+3*b^2-2*a*b)/4) * Real.sqrt (2*a^2+(3-2*c+3*c^2)/4)) ∧
    pearson (antipodalForm a b c) 0 3 =
      (((11-c)*b+(3*c-1)*a)/4) /
      (Real.sqrt (2+(3*b^2+3*a^2-2*b*a)/4) * Real.sqrt (2*b^2+(3-2*c+3*c^2)/4)) := by
  have h00 : (antipodalForm a b c * H 4 * antipodalForm a b c) 0 0 =
      2+(3*a^2+3*b^2-2*a*b)/4 := by
    norm_num [antipodalForm, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply]
    ring
  have h22 : (antipodalForm a b c * H 4 * antipodalForm a b c) 2 2 =
      2*a^2+(3-2*c+3*c^2)/4 := by
    norm_num [antipodalForm, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply]
    ring
  have h33 : (antipodalForm a b c * H 4 * antipodalForm a b c) 3 3 =
      2*b^2+(3-2*c+3*c^2)/4 := by
    norm_num [antipodalForm, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply]
    ring
  have h02 : (antipodalForm a b c * H 4 * antipodalForm a b c) 0 2 =
      ((11-c)*a+(3*c-1)*b)/4 := by
    norm_num [antipodalForm, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply]
    ring
  have h03 : (antipodalForm a b c * H 4 * antipodalForm a b c) 0 3 =
      ((11-c)*b+(3*c-1)*a)/4 := by
    norm_num [antipodalForm, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply]
    ring
  simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal, rowLen, rowLenSq,
    h00, h22, h33, h02, h03]
  constructor
  · simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
  · have he : 2+(3*a^2+3*b^2-2*a*b)/4 = 2+(3*b^2+3*a^2-2*b*a)/4 := by ring
    rw [he]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) (a b c : ℝ),
  R ∈ GC4.antipodalSector →
  R.submatrix π π = GC4.antipodalForm a b c →
  0 < GC4.antipodalMax a b →
  GC4.antipodalMax a b < 1 →
  GC4.antipodalMax a b <
    GC4.antipodalMax (pearson R (π 0) (π 2)) (pearson R (π 0) (π 3)) := by
  intro R π a b c hR hform hpos hlt
  have hs : (antipodalForm a b c).PosSemidef := by
    rw [← hform]
    exact hR.1.1.submatrix π
  obtain ⟨hc, hdet⟩ := feasible a b c hs
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => pearson M) hform
  rw [pearson_perm] at he
  have he2 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) he
  have he3 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) he
  simp only [Matrix.submatrix_apply] at he2 he3
  rw [he2, he3]
  obtain ⟨h2, h3⟩ := pearson_entries a b c
  rw [h2, h3]
  unfold antipodalMax at *
  rcases le_total |b| |a| with hab |hab
  · rw [max_eq_left hab] at hpos hlt ⊢
    exact lt_of_lt_of_le (ratio_drift a b c hpos hlt hab hc hdet) (le_max_left _ _)
  · rw [max_eq_right hab] at hpos hlt ⊢
    have hd : 0 ≤ 1+2*b*a*c-b^2-a^2-c^2 := by nlinarith only [hdet]
    exact lt_of_lt_of_le (ratio_drift b a c hpos hlt hab hc hd) (le_max_right _ _)

end FixedPoints.Proofs.GC4.strict_maximum_drift
