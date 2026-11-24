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
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.f_takes_values_k4

open Matrix

lemma entry_le_one (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : NaturalDomain R)
    (i j : Fin 4) : R i j ≤ 1 := by
  have hs : Rᵀ = R := by simpa using hR.1.isHermitian.eq
  have hsym : R j i = R i j := congrFun (congrFun hs i) j
  have h := hR.1.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_sub, sub_dotProduct, dotProduct_sub, hR.2.1, hsym] at h
  linarith

lemma centered_bound (a : Fin 4 → ℝ) (m : ℝ)
    (hlo : ∀ k, m ≤ a k) (hhi : ∀ k, a k ≤ 1) :
    ∑ k, (a k - (1 / 4 : ℝ) * ∑ l, a l) ^ 2 ≤ 4 * (1 - m) ^ 2 := by
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hlo k)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hhi k)
  norm_num at hl hh
  have hmlo : m ≤ (1 / 4 : ℝ) * ∑ k, a k := by linarith
  have hmhi : (1 / 4 : ℝ) * ∑ k, a k ≤ 1 := by linarith
  calc
    _ ≤ ∑ _k : Fin 4, (1 - m) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have h1 : 0 ≤ (1 - m) - (a k - (1 / 4 : ℝ) * ∑ l, a l) := by
        linarith [hhi k]
      have h2 : 0 ≤ (1 - m) + (a k - (1 / 4 : ℝ) * ∑ l, a l) := by
        linarith [hlo k]
      nlinarith [mul_nonneg h1 h2]
    _ = _ := by simp

lemma two_coordinate_bound (v : Fin 4 → ℝ) (i j : Fin 4) (hij : i ≠ j) :
    (v i - v j) ^ 2 ≤ 2 * (v ⬝ᵥ v) := by
  have hsum : v i ^ 2 + v j ^ 2 ≤ ∑ k, v k ^ 2 := by
    calc
      _ = ∑ k ∈ ({i, j} : Finset (Fin 4)), v k ^ 2 := (Finset.sum_pair hij).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => sq_nonneg (v k))
  have hdot : v ⬝ᵥ v = ∑ k, v k ^ 2 := by simp [dotProduct, pow_two]
  rw [hdot]
  nlinarith [sq_nonneg (v i + v j)]

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), NaturalDomain R → pearson R ∈ GC4.K4 := by
  classical
  intro R hR
  have hF := (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 R hR
  refine ⟨⟨hF.1, hF.2.1⟩, ?_⟩
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR
  have hdn : ∀ i, rowLen R i ≠ 0 := fun i => ne_of_gt (hd i)
  have hs : Rᵀ = R := by simpa using hR.1.isHermitian.eq
  have hsym : ∀ i j, R j i = R i j := fun i j => congrFun (congrFun hs i) j
  obtain ⟨⟨i, j⟩, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin 4 × Fin 4)) (fun ij => R ij.1 ij.2) (by simp)
  have hmin' : ∀ a b, R i j ≤ R a b := fun a b => hmin (a, b) (by simp)
  have hm : R i j < 1 := by
    by_contra h
    apply hR.2.2
    ext a b
    change R a b = 1
    have := hmin' a b
    have := entry_le_one R hR a b
    linarith
  have hij : i ≠ j := by
    intro heq
    subst j
    rw [hR.2.1 i] at hm
    exact lt_irrefl _ hm
  let L : Matrix (Fin 4) (Fin 4) ℝ := diagonal (fun i => (rowLen R i)⁻¹)
  let X : Matrix (Fin 4) (Fin 4) ℝ := L * (R * H 4)
  have hscatter : (R * H 4) * (R * H 4)ᵀ = R * H 4 * R :=
    FixedPoints.Proofs.CFP.forward_invariance_natural_domain.scatter_gram
      (by norm_num) R hR.1
  have hgram : X * Xᵀ = pearson R := by
    calc
      X * Xᵀ = L * ((R * H 4) * (R * H 4)ᵀ) * L := by
        simp [X, L, transpose_mul, Matrix.mul_assoc]
      _ = pearson R := by rw [hscatter]; rfl
  have hinner : ∀ a b, X a ⬝ᵥ X b = pearson R a b := by
    intro a b
    simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hgram a) b
  have hunit : ∀ a, X a ⬝ᵥ X a = 1 := fun a => (hinner a a).trans (hF.2.1 a)
  have hcenter : ∀ a b, (R * H 4) a b = R a b - (1 / 4 : ℝ) * ∑ k, R a k := by
    intro a b
    rw [H, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    simp [onesMat, Matrix.mul_apply]
  have hx : ∀ a b, rowLen R a * X a b = R a b - (1 / 4 : ℝ) * ∑ k, R a k := by
    intro a b
    dsimp [X, L]
    rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (hdn a), one_mul]
    exact hcenter a b
  have hsq : ∀ a, rowLen R a ^ 2 = ∑ k, ((R * H 4) a k) ^ 2 := by
    intro a
    have hnonneg : 0 ≤ (R * H 4 * R) a a := by
      rw [← hscatter]
      simpa using (Matrix.posSemidef_self_mul_conjTranspose (R * H 4)).diag_nonneg (i := a)
    rw [rowLen, rowLenSq, Real.sq_sqrt hnonneg]
    change (R * H 4 * R) a a = _
    rw [← hscatter]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have hbound : ∀ a, rowLen R a ≤ 2 * (1 - R i j) := by
    intro a
    have hb := centered_bound (R a) (R i j) (hmin' a) (entry_le_one R hR a)
    have hsqa := hsq a
    simp_rw [hcenter] at hsqa
    have := hd a
    nlinarith
  have hgap1 : (1 / 2 : ℝ) ≤ X i i - X i j := by
    have heq : rowLen R i * (X i i - X i j) = 1 - R i j := by
      rw [mul_sub, hx, hx, hR.2.1 i]
      ring
    have hgap : X i i - X i j = (1 - R i j) / rowLen R i := by
      apply (eq_div_iff (hdn i)).2
      nlinarith [heq]
    rw [hgap]
    apply (le_div_iff₀ (hd i)).2
    linarith [hbound i]
  have hgap2 : (1 / 2 : ℝ) ≤ X j j - X j i := by
    have heq : rowLen R j * (X j j - X j i) = 1 - R i j := by
      rw [mul_sub, hx, hx, hR.2.1 j, hsym i j]
      ring
    have hgap : X j j - X j i = (1 - R i j) / rowLen R j := by
      apply (eq_div_iff (hdn j)).2
      nlinarith [heq]
    rw [hgap]
    apply (le_div_iff₀ (hd j)).2
    linarith [hbound j]
  have hcoord := two_coordinate_bound (X i - X j) i j hij
  have hdist : (X i - X j) ⬝ᵥ (X i - X j) = 2 - 2 * pearson R i j := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hunit, hunit,
      dotProduct_comm (X j) (X i), hinner]
    ring
  rw [hdist] at hcoord
  simp only [Pi.sub_apply] at hcoord
  have hFij : pearson R i j ≤ 3 / 4 := by
    nlinarith [sq_nonneg ((X i i - X j i - (X i j - X j j)) - 1)]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, hFij⟩
  · refine ⟨j, i, hgt, ?_⟩
    rw [← hinner, dotProduct_comm, hinner]
    exact hFij

end FixedPoints.Proofs.GC4.f_takes_values_k4
