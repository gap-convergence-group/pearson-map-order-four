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
import FixedPoints.Cards.GC4.convergence_antipodal_sector
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.FPC.rank_cardinality_continuous_family
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.limits_antipodal_sector_when_m_positive

open FixedPoints.Proofs.GC4.convergence_antipodal_sector
open FixedPoints.Proofs.GC4.boundary_principle

/-- Case analysis behind the well-definedness of `M`: the values `a, b` of two antipodal-form
representations related by a permutation have the same `max (a^2) (b^2)`. -/
lemma wd_aux (a b c a' b' : ℝ) (x y z w : Fin 4)
    (hd : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)
    (e1 : (antipodalForm a b c x y)^2 = 1)
    (e2 : (antipodalForm a b c x z)^2 = a'^2)
    (e3 : (antipodalForm a b c x w)^2 = b'^2)
    (e4 : (antipodalForm a b c y z)^2 = a'^2)
    (e5 : (antipodalForm a b c y w)^2 = b'^2)
    (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (ha' : a'^2 ≤ 1) (hb' : b'^2 ≤ 1) :
    max (a^2) (b^2) = max (a'^2) (b'^2) := by
  rw [max_def, max_def]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
    norm_num at hd <;>
    norm_num [antipodalForm] at e1 e2 e3 e4 e5 ⊢ <;>
    split_ifs <;> linarith

lemma wd (a b c a' b' c' : ℝ) (τ : Equiv.Perm (Fin 4))
    (h : ∀ i j, antipodalForm a b c (τ i) (τ j) = antipodalForm a' b' c' i j)
    (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (ha' : a'^2 ≤ 1) (hb' : b'^2 ≤ 1) :
    max (a^2) (b^2) = max (a'^2) (b'^2) := by
  apply wd_aux a b c a' b' (τ 0) (τ 1) (τ 2) (τ 3) _ _ _ _ _ _ ha hb ha' hb'
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact τ.injective.ne (by decide)
  · rw [h]; simp [antipodalForm]
  · rw [h]; simp [antipodalForm]
  · rw [h]; simp [antipodalForm]
  · rw [h]; simp [antipodalForm]
  · rw [h]; simp [antipodalForm]

lemma max_abs_eq_sqrt (x y : ℝ) : max |x| |y| = Real.sqrt (max (x^2) (y^2)) := by
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h, max_eq_right (sq_le_sq.mpr h), Real.sqrt_sq_eq_abs]
  · rw [max_eq_left h, max_eq_left (sq_le_sq.mpr h), Real.sqrt_sq_eq_abs]

lemma noQ : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → FPC.Q i j = -1 →
    (FPC.Q i k)^2 = 1 → False := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [FPC.Q]

lemma noU : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → FPC.U i j = -1 →
    (FPC.U i k)^2 = 1 → False := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [FPC.U]

lemma noV : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → FPC.V i j = -1 →
    (FPC.V i k)^2 = 1 → False := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [FPC.V]

lemma hc_root : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  obtain ⟨c, hc, huniq⟩ := (FixedPoints.FPC.isolating_intervals_coupled_quartic _ rfl).2
  refine ⟨c, ⟨hc.1, by simpa using hc.2⟩, fun y hy => huniq y ⟨hy.1, by simpa using hy.2⟩⟩

/-- A fixed point in antipodal form with `M = 1` is a permutation of `W c*` or sign-fixed. -/
lemma classify_limit (α β γ : ℝ) (hFP : antipodalForm α β γ ∈ FixedPointSet 4)
    (hmax : max (α^2) (β^2) = 1) :
    antipodalForm α β γ ∈ FPC.Orb (FPC.W FPC.cStar) ∨ antipodalForm α β γ ∈ SignFixed := by
  have hpsd : (antipodalForm α β γ).PosSemidef := hFP.1.1
  obtain ⟨hα, hβ, hγ, hdet⟩ := psd_conditions _ _ _ hpsd
  by_cases hboth : α^2 = 1 ∧ β^2 = 1
  · right
    obtain ⟨h1, h2⟩ := hboth
    have hγ' : γ = α * β := by nlinarith [sq_nonneg (γ - α * β)]
    have hα' : α = 1 ∨ α = -1 := sq_eq_one_iff.mp h1
    have hβ' : β = 1 ∨ β = -1 := sq_eq_one_iff.mp h2
    refine ⟨![1, -1, α, β], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> tauto
    · intro h; have := congrFun h 1; norm_num [ones] at this
    · intro h; have := congrFun h 0; norm_num [ones] at this
    · subst hγ'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [antipodalForm, vecMulVec] <;>
        rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;> norm_num
  · have hcls := (FixedPoints.FPC.complete_four_dimensional_fixed_point_classification
      (by norm_num) hc_root _ rfl).1
    rw [hcls] at hFP
    have h01 : antipodalForm α β γ 0 1 = -1 := by simp [antipodalForm]
    have hk : ∃ k : Fin 4, k ≠ 0 ∧ k ≠ 1 ∧ (antipodalForm α β γ 0 k)^2 = 1 := by
      rcases le_total (α^2) (β^2) with h | h
      · exact ⟨3, by decide, by decide, by
          rw [max_eq_right h] at hmax; simpa [antipodalForm] using hmax⟩
      · exact ⟨2, by decide, by decide, by
          rw [max_eq_left h] at hmax; simpa [antipodalForm] using hmax⟩
    obtain ⟨k, hk0, hk1, hk⟩ := hk
    rcases hFP with ((((((hA | hS4) | hQ) | hW) | hT) | hU) | hV)
    · exfalso
      have hEq :=
        ((FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 _ hA).2.2.2
      have h03 := hEq 0 3
      have h02 := hEq 0 2
      rw [lengths_form] at h03 h02
      simp only [Matrix.cons_val] at h03 h02
      rw [Real.sqrt_inj (u0_pos _ _).le (u1_pos _ _).le] at h03 h02
      simp only [u0, u1, quad] at h03 h02
      rcases le_total (α^2) (β^2) with h | h
      · rw [max_eq_right h] at hmax
        have hγ' : γ = α * β := by nlinarith [sq_nonneg (γ - α * β)]
        apply hboth
        refine ⟨?_, hmax⟩
        subst hγ'
        have h' : (α*β)^2 = α^2 := by rw [mul_pow, hmax, mul_one]
        nlinarith
      · rw [max_eq_left h] at hmax
        have hγ' : γ = α * β := by nlinarith [sq_nonneg (γ - α * β)]
        apply hboth
        refine ⟨hmax, ?_⟩
        subst hγ'
        have h' : (α*β)^2 = β^2 := by rw [mul_pow, hmax, one_mul]
        nlinarith
    · right; exact hS4
    · exfalso
      obtain ⟨τ, hτ⟩ := hQ
      apply noQ (τ 0) (τ 1) (τ k) (τ.injective.ne (by decide)) (τ.injective.ne hk0.symm)
        (τ.injective.ne hk1.symm)
      · have := h01; rw [hτ] at this; simpa using this
      · have := hk; rw [hτ] at this; simpa using this
    · left; exact hW
    · exfalso
      rw [Set.mem_singleton_iff] at hT
      rw [hT] at h01
      norm_num [FPC.T, onesMat] at h01
    · exfalso
      obtain ⟨τ, hτ⟩ := hU
      apply noU (τ 0) (τ 1) (τ k) (τ.injective.ne (by decide)) (τ.injective.ne hk0.symm)
        (τ.injective.ne hk1.symm)
      · have := h01; rw [hτ] at this; simpa using this
      · have := hk; rw [hτ] at this; simpa using this
    · exfalso
      obtain ⟨τ, hτ⟩ := hV
      apply noV (τ 0) (τ 1) (τ k) (τ.injective.ne (by decide)) (τ.injective.ne hk0.symm)
        (τ.injective.ne hk1.symm)
      · have := h01; rw [hτ] at this; simpa using this
      · have := hk; rw [hτ] at this; simpa using this

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (a b c : ℕ → ℝ),
  GC4.IsLegalOrbit R →
  (∀ k, R k ∈ GC4.antipodalSector) →
  (∀ k, R k ∈ FPC.Orb (GC4.antipodalForm (a k) (b k) (c k))) →
  0 < GC4.antipodalMax (a 0) (b 0) →
  Tendsto (fun k => GC4.antipodalMax (a k) (b k)) atTop (nhds (1 : ℝ)) ∧
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      Tendsto R atTop (nhds L) ∧
        (L ∈ FPC.Orb (FPC.W FPC.cStar) ∨ L ∈ GC4.SignFixed) := by
  intro R a b c hR hsector horb hM0
  obtain ⟨π, hπ⟩ := horb 0
  let S : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun k => (R k).submatrix π.symm π.symm
  have hS : IsLegalOrbit S := by
    constructor
    · intro k
      exact natural_permutation (R k) π.symm (hR.1 k)
    · intro k
      change (R (k+1)).submatrix π.symm π.symm = pearson ((R k).submatrix π.symm π.symm)
      rw [hR.2, pearson_permutation]
  have hS0 : S 0 = antipodalForm (a 0) (b 0) (c 0) := by
    dsimp [S]
    rw [hπ]
    ext i j
    simp
  have hform : ∀ k, S k = antipodalForm (S k 0 2) (S k 0 3) (S k 2 3) := by
    intro k
    induction k with
    | zero => rw [hS0]; simp [antipodalForm]
    | succ k ih =>
      have hn : S (k+1) = antipodalForm
          (pa (S k 0 2) (S k 0 3) (S k 2 3))
          (pa (S k 0 3) (S k 0 2) (S k 2 3))
          (pc (S k 0 2) (S k 0 3) (S k 2 3)) := by
        conv_lhs => rw [hS.2 k, ih, pearson_form]
      rw [hn]
      simp [antipodalForm]
  obtain ⟨L, hL⟩ := FixedPoints.Proofs.GC4.convergence_antipodal_sector.solution_weak R hR hsector
  have hSL : Tendsto S atTop (nhds (L.submatrix π.symm π.symm)) := by
    have hc : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.submatrix π.symm π.symm) :=
      continuous_id.matrix_submatrix π.symm π.symm
    exact hc.continuousAt.tendsto.comp hL
  have hcl : L.submatrix π.symm π.symm ∈ clusterSet S :=
    (cluster_iff S _).mpr hSL.mapClusterPt
  have h0 : 0 < obs (S 0) := by
    rw [hS0, obs_form]
    have h := hM0
    simp only [antipodalMax] at h
    rw [max_abs_eq_sqrt] at h
    exact Real.sqrt_pos.mp h
  have hobs1 : obs (L.submatrix π.symm π.symm) = 1 := cluster_obs_one S hS hform h0 _ hcl
  have hobsT : Tendsto (fun k => obs (S k)) atTop (nhds 1) := by
    rw [← hobs1]; exact (obs_continuous.tendsto _).comp hSL
  have hwd : ∀ k, max ((a k)^2) ((b k)^2) = obs (S k) := by
    intro k
    obtain ⟨πk, hπk⟩ := horb k
    have hpsdk : (antipodalForm (a k) (b k) (c k)).PosSemidef := by
      have h' : antipodalForm (a k) (b k) (c k) = (R k).submatrix πk.symm πk.symm := by
        rw [hπk]; ext i j; simp
      rw [h']; exact (hR.1 k).1.submatrix _
    have hpsdS : (antipodalForm (S k 0 2) (S k 0 3) (S k 2 3)).PosSemidef := by
      rw [← hform k]; exact (hS.1 k).1
    obtain ⟨ha, hb, -, -⟩ := psd_conditions _ _ _ hpsdk
    obtain ⟨ha', hb', -, -⟩ := psd_conditions _ _ _ hpsdS
    have hw := wd (a k) (b k) (c k) (S k 0 2) (S k 0 3) (S k 2 3) (π.symm.trans πk) ?_
      ha hb ha' hb'
    · rw [hw]; rfl
    · intro i j
      rw [← hform k]
      simp [S, hπk]
  refine ⟨?_, L, hL, ?_⟩
  · have hfun : (fun k => antipodalMax (a k) (b k)) = fun k => Real.sqrt (obs (S k)) := by
      funext k
      simp only [antipodalMax]
      rw [max_abs_eq_sqrt, hwd]
    rw [hfun]
    have := (Real.continuous_sqrt.tendsto 1).comp hobsT
    rw [Real.sqrt_one] at this
    exact this
  · set L' := L.submatrix π.symm π.symm with hL'def
    have hnat : NaturalDomain L' := cluster_natural S hS L' hcl
    have hfix : pearson L' = L' := by
      have h1 : Tendsto (fun k => S (k+1)) atTop (nhds (pearson L')) := by
        have := (pearson_continuous L' hnat).tendsto.comp hSL
        convert this using 1
        funext k
        exact hS.2 k
      have h2 : Tendsto (fun k => S (k+1)) atTop (nhds L') :=
        hSL.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique h1 h2
    have hFP : L' ∈ FixedPointSet 4 := fixed_of_pearson L' hnat hfix
    have heq : L' = antipodalForm (L' 0 2) (L' 0 3) (L' 2 3) := cluster_form S hform L' hcl
    have hsuff : L' ∈ FPC.Orb (FPC.W FPC.cStar) ∨ L' ∈ SignFixed := by
      rw [heq] at hFP ⊢
      exact classify_limit _ _ _ hFP hobs1
    have hLL : L = L'.submatrix π π := by ext i j; simp [L']
    rcases hsuff with ⟨τ, hτ⟩ | ⟨s, hs1, hs2, hs3, hs4⟩
    · left
      refine ⟨π.trans τ, ?_⟩
      rw [hLL, hτ]
      ext i j
      simp
    · right
      refine ⟨s ∘ π, fun i => hs1 (π i), ?_, ?_, ?_⟩
      · intro h
        apply hs2
        funext i
        have := congrFun h (π.symm i)
        simpa [ones] using this
      · intro h
        apply hs3
        funext i
        have := congrFun h (π.symm i)
        simpa [ones] using this
      · rw [hLL, hs4]
        ext i j
        simp [vecMulVec]

end FixedPoints.Proofs.GC4.limits_antipodal_sector_when_m_positive
