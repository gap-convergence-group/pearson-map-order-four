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
import FixedPoints.Cards.FPC.seven_four_dimensional_sign_fixed_points
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.neighborhood_s_captures_legal_orbits

abbrev M := Fin 4 → Fin 4 → ℝ
noncomputable def ev (i j : Fin 4) : M →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : M →L[ℝ] (Fin 4 → ℝ))
noncomputable def rowSum (i : Fin 4) : M →L[ℝ] ℝ := ∑ k, ev i k
noncomputable def qq (A : M) (i j : Fin 4) : ℝ :=
  (∑ k, A i k * A j k) - (∑ k, A i k) * (∑ k, A j k) / 4
noncomputable def dd (A : M) (i j : Fin 4) : M →L[ℝ] ℝ :=
  (∑ k, ((A i k) • ev j k + (A j k) • ev i k)) -
    (1 / 4 : ℝ) • ((∑ k, A i k) • rowSum j + (∑ k, A j k) • rowSum i)
lemma deriv_qq (A : M) (i j : Fin 4) :
    HasFDerivAt (fun X => qq X i j) (dd A i j) A := by
  have he (i j : Fin 4) := (ev i j).hasFDerivAt (x := A)
  have hs (i : Fin 4) := (rowSum i).hasFDerivAt (x := A)
  have ht (k : Fin 4) : HasFDerivAt (fun X : M => X i k * X j k)
      (A i k • ev j k + A j k • ev i k) A := by
    convert (he i k).mul (he j k) using 1 <;> rfl
  have hu : HasFDerivAt (fun X : M => (∑ k, X i k) * (∑ k, X j k))
      ((∑ k, A i k) • rowSum j + (∑ k, A j k) • rowSum i) A := by
    convert (hs i).mul (hs j) using 1
    · funext X
      simp [rowSum, ev, _root_.sum_apply]
    · simp [rowSum, ev, _root_.sum_apply]
  convert (HasFDerivAt.sum (fun k (_ : k ∈ Finset.univ) => ht k)).sub
    (hu.const_mul (1 / 4)) using 1
  · funext X
    simp [qq, div_eq_mul_inv, mul_comm, Finset.sum_apply]
  · rfl

noncomputable def cc (s : Fin 4 → ℝ) : ℝ :=
  (∑ k, s k ^ 2) - (∑ k, s k) ^ 2 / 4
noncomputable def ff (A : M) : M := fun i j =>
  qq A i j / (Real.sqrt (qq A i i) * Real.sqrt (qq A j j))
lemma qq_sign (s : Fin 4 → ℝ) (i j : Fin 4) :
    qq (vecMulVec s s) i j = s i * s j * cc s := by
  simp [qq, cc, vecMulVec_apply, Fin.sum_univ_succ]
  ring
lemma dd_sign (s : Fin 4 → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1)
    (i j : Fin 4) :
    dd (vecMulVec s s) i j = (s i * s j / 2) •
      (dd (vecMulVec s s) i i + dd (vecMulVec s s) j j) := by
  ext X
  simp only [dd, _root_.sum_apply, _root_.sub_apply,
    _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, rowSum, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, vecMulVec_apply]
  rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
    simp [hi, hj, Fin.sum_univ_succ] <;> ring
lemma qq_diag (s : Fin 4 → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1) (i : Fin 4) :
    qq (vecMulVec s s) i i = cc s := by
  rw [qq_sign]
  rcases hs i with hi | hi <;> simp [hi]
lemma deriv_ff_sign (s : Fin 4 → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1)
    (hc : 0 < cc s) :
    HasFDerivAt ff (0 : M →L[ℝ] M) (vecMulVec s s) := by
  let S : M := vecMulVec s s
  have hd (i : Fin 4) : qq S i i = cc s := qq_diag s hs i
  have hroot : Real.sqrt (cc s) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : Real.sqrt (cc s) * Real.sqrt (cc s) = cc s := Real.mul_self_sqrt hc.le
  have hf (i j : Fin 4) : HasFDerivAt (fun A => ff A i j) (0 : M →L[ℝ] ℝ) S := by
    have hi := (deriv_qq S i i).sqrt (by rw [hd]; exact hc.ne')
    have hj := (deriv_qq S j j).sqrt (by rw [hd]; exact hc.ne')
    have hden := hi.mul hj
    have hne : Real.sqrt (qq S i i) * Real.sqrt (qq S j j) ≠ 0 := by
      rw [hd, hd, hsq]
      exact hc.ne'
    have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt S hden
    have h := (deriv_qq S i j).mul hinv
    convert h using 1
    · funext A
      exact div_eq_mul_inv _ _
    · ext X
      change 0 = qq S i j * (-((Real.sqrt (qq S i i) * Real.sqrt (qq S j j)) ^ 2)⁻¹ *
        (Real.sqrt (qq S i i) * ((1 / (2 * Real.sqrt (qq S j j))) * dd S j j X) +
         Real.sqrt (qq S j j) * ((1 / (2 * Real.sqrt (qq S i i))) * dd S i i X))) +
        (Real.sqrt (qq S i i) * Real.sqrt (qq S j j))⁻¹ * dd S i j X
      rw [hd, hd, hsq]
      simp only [S, qq_sign, dd_sign s hs i j, _root_.smul_apply, _root_.add_apply,
        smul_eq_mul]
      field_simp [hc.ne', hroot]
      ring
  have hz : (ContinuousLinearMap.pi fun _ : Fin 4 =>
      ContinuousLinearMap.pi fun _ : Fin 4 => (0 : M →L[ℝ] ℝ)) = (0 : M →L[ℝ] M) := by
    ext X i j
    rfl
  have hff := (hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => hf i j)
  rw [hz] at hff
  exact hff

lemma qq_matrix (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    qq A i j = (A * H 4 * Aᵀ) i j := by
  simp [qq, H, Matrix.mul_sub,
    Matrix.mul_apply, onesMat, Fin.sum_univ_succ]
  ring
lemma ff_pearson (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = A) :
    ff A = pearson A := by
  ext i j
  simp only [ff, qq_matrix, hA, pearson, Matrix.mul_diagonal, Matrix.diagonal_mul,
    rowLen, rowLenSq]
  ring
lemma ff_fixed (s : Fin 4 → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1) (hc : 0 < cc s) :
    ff (vecMulVec s s) = vecMulVec s s := by
  ext i j
  simp only [ff, qq_diag s hs, qq_sign, Real.mul_self_sqrt hc.le, vecMulVec_apply]
  exact mul_div_cancel_right₀ _ hc.ne'

lemma orbit_converges (S : M) (hf : HasFDerivAt ff (0 : M →L[ℝ] M) S)
    (hfix : ff S = S) :
    ∃ U : Set M, U ∈ nhds S ∧ ∀ R : ℕ → M,
      (∀ n, R (n + 1) = ff (R n)) → (∃ k, R k ∈ U) → Tendsto R atTop (nhds S) := by
  have hb : ∀ᶠ X in nhds S, ‖ff X - S‖ ≤ (1 / 2 : ℝ) * ‖X - S‖ := by
    simpa only [_root_.zero_apply, sub_zero, hfix] using
      hf.isLittleO.bound (c := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨Metric.ball S δ, Metric.ball_mem_nhds S hδ, ?_⟩
  intro R hR hentry
  obtain ⟨k, hk⟩ := hentry
  have hk' : ‖R k - S‖ < δ := hk
  have bounds : ∀ n : ℕ, ‖R (n + k) - S‖ < δ ∧
      ‖R (n + k) - S‖ ≤ (1 / 2 : ℝ) ^ n * ‖R k - S‖ := by
    intro n
    induction n with
    | zero => simpa using And.intro hk' (le_refl ‖R k - S‖)
    | succ n ih =>
      have hstep : ‖R (n + 1 + k) - S‖ ≤ (1 / 2 : ℝ) * ‖R (n + k) - S‖ := by
        rw [show n + 1 + k = (n + k) + 1 by omega, hR]
        exact hball ih.1
      constructor
      · linarith [norm_nonneg (R (n + k) - S)]
      · calc
          ‖R (n + 1 + k) - S‖ ≤ (1 / 2 : ℝ) * ‖R (n + k) - S‖ := hstep
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖R k - S‖) :=
            mul_le_mul_of_nonneg_left ih.2 (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1) * ‖R k - S‖ := by ring
  apply (tendsto_add_atTop_iff_nat k).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖R k - S‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_const ‖R k - S‖
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (bounds n).2) hlim

theorem solution :
    ∀ (S : Matrix (Fin 4) (Fin 4) ℝ), S ∈ GC4.SignFixed →
  ∃ U : Set (Matrix (Fin 4) (Fin 4) ℝ), U ∈ nhds S ∧
    ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      GC4.IsLegalOrbit R → (∃ k : ℕ, R k ∈ U) →
        Tendsto R atTop (nhds S) := by
  intro S hS
  have hprops := (FixedPoints.FPC.seven_four_dimensional_sign_fixed_points
    (by norm_num) GC4.SignFixed rfl).2 S hS
  obtain ⟨s, hs, _, _, rfl⟩ := hS
  have hsym : (vecMulVec s s)ᵀ = vecMulVec s s := by
    ext i j
    simp [vecMulVec_apply, mul_comm]
  have hc : 0 < cc s := by
    have hp := Real.sqrt_pos.mp (hprops.2.2.1 0)
    change 0 < rowLenSq (vecMulVec s s) 0 at hp
    have heq : rowLenSq (vecMulVec s s) 0 = cc s := by
      rw [← qq_diag s hs 0, qq_matrix, hsym]
      rfl
    rwa [heq] at hp
  obtain ⟨U, hU, hconv⟩ := orbit_converges (vecMulVec s s)
    (deriv_ff_sign s hs hc) (ff_fixed s hs hc)
  refine ⟨U, hU, ?_⟩
  intro R hR he
  apply hconv R ?_ he
  intro n
  rw [hR.2 n, ff_pearson]
  exact (hR.1 n).1.isHermitian.isSymm

end FixedPoints.Proofs.GC4.neighborhood_s_captures_legal_orbits
