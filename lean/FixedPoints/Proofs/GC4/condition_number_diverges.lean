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
import FixedPoints.Cards.GC4.condition_number_does_not_decrease
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.condition_number_diverges

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open FixedPoints FixedPoints.GC4
open FixedPoints.Proofs.GC4.condition_number_does_not_decrease
open FixedPoints.Proofs.GC4.representation_over_regular_simplex
set_option backward.isDefEq.respectTransparency false

lemma unit_component (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (i : Fin 3) : |v i| ≤ 1 := by
  have hi : v i ^ 2 ≤ 1 := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun j => v j ^ 2)
      (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    simpa only [dotProduct, pow_two] using hh.trans_eq (by simpa only [dotProduct, pow_two] using hv)
  nlinarith [sq_abs (v i), abs_nonneg (v i)]

lemma quad_norm (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)
    (hv : v ⬝ᵥ v = 1) : |v ⬝ᵥ A *ᵥ v| ≤ 9 * ‖A‖ := by
  have he (i j : Fin 3) : |v i * (A i j * v j)| ≤ ‖A‖ := by
    rw [abs_mul, abs_mul]
    have ha : |A i j| ≤ ‖A‖ := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
    calc
      |v i| * (|A i j| * |v j|) ≤ 1 * (‖A‖ * 1) :=
        mul_le_mul (unit_component v hv i)
          (mul_le_mul ha (unit_component v hv j) (abs_nonneg _) (norm_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = ‖A‖ := by ring
  simp only [dotProduct, mulVec, Finset.mul_sum]
  calc
    |∑ i, ∑ j, v i * (A i j * v j)| ≤ ∑ i, ∑ j, |v i * (A i j * v j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖A‖ :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = 9 * ‖A‖ := by norm_num; ring

lemma extreme_diff (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    |eig A hA i - eig B hB i| ≤ 9 * ‖A - B‖ := by
  have hq (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
      |v ⬝ᵥ A *ᵥ v - v ⬝ᵥ B *ᵥ v| ≤ 9 * ‖A - B‖ := by
    simpa only [sub_mulVec, dotProduct_sub] using quad_norm (A - B) v hv
  have ha := (abs_le.mp (hq (ev A hA i) (ev_unit A hA i)))
  have hb := (abs_le.mp (hq (ev B hB i) (ev_unit B hB i)))
  rw [ev_quad] at ha hb
  have hab := quad_bounds B hB (ev A hA i)
  have hba := quad_bounds A hA (ev B hB i)
  simp only [ev_unit, mul_one] at hab hba
  rcases hi with rfl | rfl <;> apply abs_le.mpr <;> constructor <;> linarith

lemma extreme_tendsto (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ n, (A n).IsHermitian)
    (hB : B.IsHermitian) (hlim : Tendsto A atTop (𝓝 B))
    (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    Tendsto (fun n => eig (A n) (hA n) i) atTop (𝓝 (eig B hB i)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => extreme_diff (A n) B (hA n) hB i hi)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul 9)

lemma condition_tendsto (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ n, (A n).PosDef)
    (hB : B.PosDef) (hlim : Tendsto A atTop (𝓝 B)) :
    Tendsto (fun n => conditionNumber (A n)) atTop (𝓝 (conditionNumber B)) := by
  have hc (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosDef) :
      conditionNumber Q = eig Q hQ.isHermitian 0 / eig Q hQ.isHermitian 2 := by
    exact dite_eq_left hQ.isHermitian
  simp_rw [hc _ (hA _)]
  rw [hc B hB]
  exact (extreme_tendsto A B (fun n => (hA n).isHermitian) hB.isHermitian hlim 0 (Or.inl rfl)).div
    (extreme_tendsto A B (fun n => (hA n).isHermitian) hB.isHermitian hlim 2 (Or.inr rfl))
    (eig_pos B hB 2).ne'

lemma entry_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef)
    (hmax : eig A hA.isHermitian 0 = 1) (i j : Fin 3) : |A i j| ≤ 1 := by
  have hdiag (k : Fin 3) : 0 ≤ A k k ∧ A k k ≤ 1 := by
    have hb := (quad_bounds A hA.isHermitian (Pi.single k 1)).2
    have hp := hA.posSemidef.dotProduct_mulVec_nonneg (Pi.single k 1)
    simpa [hmax] using And.intro hp hb
  have hs : A j i = A i j := hA.isHermitian.isSymm.apply i j
  have hp := hA.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hA.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, mulVec_single_one, single_dotProduct, one_mul,
    Matrix.col_apply, hs] at hp hm
  exact abs_le.mpr ⟨by linarith [(hdiag i).2, (hdiag j).2],
    by linarith [(hdiag i).2, (hdiag j).2]⟩

lemma metric_scale_pos (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h : IsSimplexMetric X R M) (c : ℝ) (hc : 0 < c) :
    IsSimplexMetric X R (c • M) := by
  refine ⟨h.1, h.2.1.smul hc, ?_⟩
  rw [h.2.2, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    Real.sqrt_mul hc.le, _root_.mul_inv_rev]
  have hh := Real.sq_sqrt hc.le
  have hn : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  rw [hh]

lemma hermitian_limit (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ n, (A n).IsHermitian)
    (hlim : Tendsto A atTop (𝓝 B)) : B.IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  have ht : Tendsto (fun n => (A n)ᵀ) atTop (𝓝 Bᵀ) :=
    continuous_id.matrix_transpose.continuousAt.tendsto.comp hlim
  have he : (fun n => (A n)ᵀ) = A := by
    funext n
    exact (hA n).isSymm
  rw [he] at ht
  exact tendsto_nhds_unique ht hlim

lemma pd_limit (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ n, (A n).PosDef)
    (hlim : Tendsto A atTop (𝓝 B)) (a : ℝ) (ha : 0 < a)
    (hmin : ∀ n, a ≤ eig (A n) (hA n).isHermitian 2) : B.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (hermitian_limit A B (fun n => (hA n).isHermitian) hlim)
  intro v hv
  have hp : 0 < v ⬝ᵥ v := by simpa using (dotProduct_self_star_pos_iff.mpr hv)
  have hb : a * (v ⬝ᵥ v) ≤ v ⬝ᵥ B *ᵥ v := by
    apply ge_of_tendsto' (show Tendsto (fun n => v ⬝ᵥ A n *ᵥ v) atTop
      (𝓝 (v ⬝ᵥ B *ᵥ v)) from ?_) (fun n => ?_)
    · exact (by fun_prop : Continuous (fun Q : Matrix (Fin 3) (Fin 3) ℝ =>
        v ⬝ᵥ Q *ᵥ v)).continuousAt.tendsto.comp hlim
    · exact (mul_le_mul_of_nonneg_right (hmin n) hp.le).trans
        (quad_bounds (A n) (hA n).isHermitian v).1
  simpa only [star_trivial] using (mul_pos ha hp).trans_le hb

noncomputable def metricMap (X : Matrix (Fin 4) (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * (X * M * Xᵀ) *
    diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹)

noncomputable def metricStep (X : Matrix (Fin 4) (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M * gramScatter (diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * X) * M

lemma step_metric (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h : IsSimplexMetric X R M) : IsSimplexMetric X (pearson R) (metricStep X M) := by
  obtain ⟨_, N, he, hN⟩ := FixedPoints.GC4.update_simplex_metric X R M h
  simpa only [metricStep, ← he] using hN

lemma step_continuousAt (X : Matrix (Fin 4) (Fin 3) ℝ)
    (hX : IsRegularSimplexMatrix X) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.PosDef) : ContinuousAt (metricStep X) M := by
  unfold metricStep gramScatter
  fun_prop (disch := exact (metric_diag_pos X hX M hM _).ne')

lemma condition_formula (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef) :
    conditionNumber M = eig M hM.isHermitian 0 / eig M hM.isHermitian 2 :=
  dite_eq_left hM.isHermitian

lemma condition_gt_one (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef)
    (hn : ¬ ∃ c : ℝ, 0 < c ∧ M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    1 < conditionNumber M := by
  rw [condition_formula M hM, one_lt_div (eig_pos M hM 2)]
  apply lt_of_le_of_ne
    (hM.isHermitian.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 2))
  intro he
  exact hn ⟨_, eig_pos M hM 2, equal_extremes M hM.isHermitian he.symm⟩

lemma condition_scalar (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef)
    (hs : ∃ c : ℝ, 0 < c ∧ M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    conditionNumber M = 1 := by
  obtain ⟨c, hc, he⟩ := hs
  have hv (i : Fin 3) : eig M hM.isHermitian i = c := by
    have hh := ev_quad M hM.isHermitian i
    have hq (v : Fin 3 → ℝ) : v ⬝ᵥ M *ᵥ v = c * (v ⬝ᵥ v) := by
      rw [he, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hq, ev_unit, mul_one] at hh
    exact hh.symm
  rw [condition_formula M hM, hv 0, hv 2, div_self hc.ne']

theorem solution :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ)
  (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
  (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, GC4.IsSimplexMetric X (R k) (M k)) →
  (¬ ∃ c : ℝ, 0 < c ∧ M 0 = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) →
  Filter.Tendsto (fun k => GC4.conditionNumber (M k)) Filter.atTop Filter.atTop := by
  intro X R M hR hM hn
  have hpd (n : ℕ) := (hM n).2.1
  have hmono : Monotone (fun n => conditionNumber (M n)) := by
    apply monotone_nat_of_le_succ
    intro n
    apply (FixedPoints.GC4.condition_number_does_not_decrease X (R n) (M n) (M (n + 1))
      (hM n) ?_).1
    rw [← hR.2 n]
    exact hM (n + 1)
  have hinit : 1 < conditionNumber (M 0) := condition_gt_one (M 0) (hpd 0) hn
  by_contra hnot
  rw [hmono.tendsto_atTop_atTop_iff] at hnot
  push Not at hnot
  obtain ⟨K, hK⟩ := hnot
  have hKpos : 0 < K := by linarith [hK 0]
  have hbdd : BddAbove (Set.range (fun n => conditionNumber (M n))) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hK n).le
  let L : ℝ := ⨆ n, conditionNumber (M n)
  have hL : Tendsto (fun n => conditionNumber (M n)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono hbdd
  have hLgt : 1 < L := hinit.trans_le (le_ciSup hbdd 0)
  let A : ℕ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun n => (eig (M n) (hpd n).isHermitian 0)⁻¹ • M n
  have hscale (n : ℕ) : 0 < (eig (M n) (hpd n).isHermitian 0)⁻¹ :=
    inv_pos.mpr (eig_pos (M n) (hpd n) 0)
  have hA (n : ℕ) : IsSimplexMetric X (R n) (A n) :=
    metric_scale_pos X (R n) (M n) (hM n) _ (hscale n)
  have hApd (n : ℕ) : (A n).PosDef := (hA n).2.1
  have hcond (n : ℕ) : conditionNumber (A n) = conditionNumber (M n) :=
    condition_scale (M n) (A n) (hpd n) (hApd n) _ (hscale n) rfl
  have hmax (n : ℕ) : eig (A n) (hApd n).isHermitian 0 = 1 := by
    rw [(scaled_extremes (M n) (A n) (hpd n).isHermitian (hApd n).isHermitian
      _ (hscale n) rfl).1, inv_mul_cancel₀ (eig_pos (M n) (hpd n) 0).ne']
  have hmin (n : ℕ) : 1 / K ≤ eig (A n) (hApd n).isHermitian 2 := by
    have hc : 1 / eig (A n) (hApd n).isHermitian 2 ≤ K := by
      rw [← hmax n, ← condition_formula (A n) (hApd n), hcond]
      exact (hK n).le
    have hh := (div_le_iff₀ (eig_pos (A n) (hApd n) 2)).mp hc
    apply (div_le_iff₀ hKpos).mpr
    nlinarith
  have hbox (n : ℕ) : (fun i j => A n i j) ∈
      Set.Icc (fun _ _ : Fin 3 => (-1 : ℝ)) (fun _ _ : Fin 3 => (1 : ℝ)) := by
    constructor <;> intro i j
    · exact (abs_le.mp (entry_bound (A n) (hApd n) (hmax n) i j)).1
    · exact (abs_le.mp (entry_bound (A n) (hApd n) (hmax n) i j)).2
  obtain ⟨B, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbox
  have hB : Matrix.PosDef B :=
    pd_limit (A ∘ φ) B (fun n => hApd (φ n)) hlim (1 / K) (div_pos one_pos hKpos)
      (fun n => hmin (φ n))
  have hBL : conditionNumber B = L := by
    apply tendsto_nhds_unique (condition_tendsto (A ∘ φ) B (fun n => hApd (φ n)) hB hlim)
    simpa only [Function.comp_def, hcond] using hL.comp hφ.tendsto_atTop
  have hX : IsRegularSimplexMatrix X := (hM 0).1
  have hBM : IsSimplexMetric X (metricMap X B) B := ⟨hX, hB, rfl⟩
  have hBM' := step_metric X (metricMap X B) B hBM
  have hstep (n : ℕ) : IsSimplexMetric X (R (n + 1)) (metricStep X (A n)) := by
    rw [hR.2 n]
    exact step_metric X (R n) (A n) (hA n)
  have hstepCond (n : ℕ) : conditionNumber (metricStep X (A n)) =
      conditionNumber (M (n + 1)) := by
    obtain ⟨c, hc, he⟩ := metrics_proportional X (R (n + 1))
      (metricStep X (A n)) (M (n + 1)) (hstep n) (hM (n + 1))
    exact (condition_scale _ _ (hstep n).2.1 (hpd (n + 1)) c hc he).symm
  have hnextlim : Tendsto (fun n => metricStep X (A (φ n))) atTop
      (𝓝 (metricStep X B)) := (step_continuousAt X hX B hB).tendsto.comp hlim
  have hnextL : conditionNumber (metricStep X B) = L := by
    apply tendsto_nhds_unique
      (condition_tendsto (fun n => metricStep X (A (φ n))) (metricStep X B)
        (fun n => (hstep (φ n)).2.1) hBM'.2.1 hnextlim)
    have hnxt : Tendsto (fun n => φ n + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
    simpa only [Function.comp_def, hstepCond] using hL.comp hnxt
  have hs := (FixedPoints.GC4.condition_number_does_not_decrease X (metricMap X B)
    B (metricStep X B) hBM hBM').2 (hnextL.trans hBL.symm)
  have he := condition_scalar B hB hs
  linarith

end FixedPoints.Proofs.GC4.condition_number_diverges
