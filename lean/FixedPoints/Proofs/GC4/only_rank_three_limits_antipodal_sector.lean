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
import FixedPoints.Cards.GC4.m_increases_along_orbit
import FixedPoints.Cards.GC4.cluster_set_forward_invariant
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.GC4.k4_compact_invariant
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.FPC.complete_classification_dimensions_two_through_four
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector

lemma psd_entry {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R.PosSemidef) {i j : Fin 4}
    (hi : R i i = 1) (hj : R j j = 1) :
    R i j ^ 2 ≤ 1 ∧ (R i j ^ 2 = 1 → ∀ l, R l j = R i j * R l i) := by
  have hji : R j i = R i j := by
    have := hR.1.apply i j
    simpa using this
  set s := R i j with hs
  set x : Fin 4 → ℝ := fun k => (if k = j then 1 else 0) - s * (if k = i then 1 else 0) with hx
  have hRx : ∀ l, (R *ᵥ x) l = R l j - s * R l i := by
    intro l
    simp [x, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite]
    ring
  have hq : star x ⬝ᵥ R *ᵥ x = 1 - s ^ 2 := by
    rw [star_trivial]
    simp only [dotProduct, hRx]
    simp [x, sub_mul, Finset.sum_sub_distrib, ite_mul, hi, hj, hji]
    ring
  have hnn := hR.dotProduct_mulVec_nonneg x
  refine ⟨by linarith, fun h1 l => ?_⟩
  have h0 : star x ⬝ᵥ R *ᵥ x = 0 := by rw [hq, h1]; ring
  have := congrFun (hR.dotProduct_mulVec_zero_iff.1 h0) l
  rw [hRx] at this
  simp at this
  linarith

lemma pearson_apply (R : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    pearson R i j = (rowLen R i)⁻¹ * (R * H 4 * R) i j * (rowLen R j)⁻¹ := by
  simp [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma pearson_row (R : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) (hs : s * s = 1) (i0 i1 : Fin 4)
    (hrow : ∀ l, R i1 l = s * R i0 l) (hcol : ∀ l, R l i1 = s * R l i0) :
    (∀ l, pearson R i1 l = s * pearson R i0 l) ∧ (∀ l, pearson R l i1 = s * pearson R l i0) := by
  have hX1 : ∀ m, (R * H 4 * R) i1 m = s * (R * H 4 * R) i0 m := by
    intro m
    simp only [Matrix.mul_apply, hrow, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hX2 : ∀ m, (R * H 4 * R) m i1 = s * (R * H 4 * R) m i0 := by
    intro m
    simp only [Matrix.mul_apply, hcol, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have hd : (R * H 4 * R) i1 i1 = (R * H 4 * R) i0 i0 := by
    rw [hX1, hX2, ← mul_assoc, hs, one_mul]
  have hl : rowLen R i1 = rowLen R i0 := by
    simp only [rowLen, rowLenSq, hd]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · rw [pearson_apply, pearson_apply, hX1, hl]; ring
  · rw [pearson_apply, pearson_apply, hX2, hl]; ring

lemma H_submatrix (π : Equiv.Perm (Fin 4)) : (H 4).submatrix π π = H 4 := by
  ext i j
  simp [H, onesMat, Matrix.one_apply, π.injective.eq_iff]

lemma pearson_submatrix (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) :
    pearson (R.submatrix π π) = (pearson R).submatrix π π := by
  have hX : R.submatrix π π * H 4 * R.submatrix π π = (R * H 4 * R).submatrix π π := by
    conv_lhs => rw [← H_submatrix π]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hl : ∀ i, rowLen (R.submatrix π π) i = rowLen R (π i) := by
    intro i
    simp only [rowLen, rowLenSq, hX, Matrix.submatrix_apply]
  ext i j
  rw [pearson_apply, Matrix.submatrix_apply, pearson_apply, hX, hl, hl]
  rfl

lemma af_of_anti (S : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4))
    (hsymm : ∀ i j, S j i = S i j) (hdiag : ∀ i, S i i = 1)
    (hanti : ∀ l, S (π 1) l = - S (π 0) l) :
    S.submatrix π π = antipodalForm (S (π 0) (π 2)) (S (π 0) (π 3)) (S (π 2) (π 3)) := by
  have hanti' : ∀ l, S l (π 1) = - S l (π 0) := by
    intro l; rw [hsymm, hanti, hsymm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antipodalForm, hdiag, hanti, hanti', hsymm (π 0) (π 2), hsymm (π 0) (π 3),
      hsymm (π 2) (π 3)]

lemma H_apply (i j : Fin 4) : H 4 i j = (if i = j then 1 else 0) - 1/4 := by
  simp [H, onesMat, Matrix.one_apply]

lemma af_X (c : ℝ) (i j : Fin 4) :
    (antipodalForm 0 0 c * H 4 * antipodalForm 0 0 c) i j =
      !![2, -2, 0, 0; -2, 2, 0, 0; 0, 0, (3 * c ^ 2 - 2 * c + 3) / 4, (-c ^ 2 + 6 * c - 1) / 4;
        0, 0, (-c ^ 2 + 6 * c - 1) / 4, (3 * c ^ 2 - 2 * c + 3) / 4] i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four, H_apply]
  fin_cases i <;> fin_cases j <;> simp [antipodalForm] <;> ring

lemma pearson_af (c : ℝ) :
    pearson (antipodalForm 0 0 c) 0 2 = 0 ∧ pearson (antipodalForm 0 0 c) 0 3 = 0 ∧
    pearson (antipodalForm 0 0 c) 2 3 = (-c ^ 2 + 6 * c - 1) / (3 * c ^ 2 - 2 * c + 3) := by
  have hq : 0 < (3 * c ^ 2 - 2 * c + 3) / 4 := by nlinarith [sq_nonneg (c - 1/3)]
  have h2 : rowLen (antipodalForm 0 0 c) 2 = Real.sqrt ((3 * c ^ 2 - 2 * c + 3) / 4) := by
    simp only [rowLen, rowLenSq, af_X]; simp
  have h3 : rowLen (antipodalForm 0 0 c) 3 = Real.sqrt ((3 * c ^ 2 - 2 * c + 3) / 4) := by
    simp only [rowLen, rowLenSq, af_X]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pearson_apply, af_X]; simp
  · rw [pearson_apply, af_X]; simp
  · rw [pearson_apply, af_X, h2, h3]
    have hs := Real.mul_self_sqrt hq.le
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    have : (√((3 * c ^ 2 - 2 * c + 3) / 4))⁻¹ * ((-c ^ 2 + 6 * c - 1) / 4) *
        (√((3 * c ^ 2 - 2 * c + 3) / 4))⁻¹ = ((-c ^ 2 + 6 * c - 1) / 4) /
        (√((3 * c ^ 2 - 2 * c + 3) / 4) * √((3 * c ^ 2 - 2 * c + 3) / 4)) := by ring
    rw [this, hs, div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]

lemma f_ineq (c : ℝ) (hc : |c| ≤ 1) :
    |c - 1/3| ≤ |(-c ^ 2 + 6 * c - 1) / (3 * c ^ 2 - 2 * c + 3) - 1/3| := by
  have hq : 0 < 3 * c ^ 2 - 2 * c + 3 := by nlinarith [sq_nonneg (c - 1/3)]
  have hq' := hq.ne'
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [abs_le.1 hc, sq_abs c]
  have heq : (-c ^ 2 + 6 * c - 1) / (3 * c ^ 2 - 2 * c + 3) - 1/3 =
      (c - 1/3) * (2 * (3 - c) / (3 * c ^ 2 - 2 * c + 3)) := by
    rw [div_sub' hq', show (c - 1/3) * (2 * (3 - c) / (3 * c ^ 2 - 2 * c + 3)) =
      ((c - 1/3) * (2 * (3 - c))) / (3 * c ^ 2 - 2 * c + 3) by ring]
    congr 1
    ring
  have hg : 1 ≤ 2 * (3 - c) / (3 * c ^ 2 - 2 * c + 3) := by
    rw [le_div_iff₀ hq]; nlinarith
  rw [heq, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * (3 - c) / (3 * c ^ 2 - 2 * c + 3))]
  exact le_mul_of_one_le_right (abs_nonneg _) hg

lemma V_lemma (x y z w : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) (h : FPC.V x y = -1) :
    FPC.V x z = 0 ∧ FPC.V x w = 0 ∧ FPC.V z w = 1/3 := by
  fin_cases x <;> fin_cases y <;> simp [FPC.V] at h hxy <;> norm_num at h <;>
    fin_cases z <;> fin_cases w <;> simp [FPC.V] at *

lemma T_ne (x y : Fin 4) : FPC.T x y ≠ -1 := by
  fin_cases x <;> fin_cases y <;> simp [FPC.T, onesMat] <;> norm_num

lemma U_ne (x y : Fin 4) : FPC.U x y ≠ -1 := by
  fin_cases x <;> fin_cases y <;> simp [FPC.U] <;> norm_num

theorem solution_weak :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, R k ∈ GC4.antipodalSector) →
  ((∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      Filter.Tendsto R Filter.atTop (nhds L) ∧ L.rank = 3) ↔
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
      P ∈ FPC.Orb FPC.V ∧ ∀ k : ℕ, R k = P) := by
  intro R hR hsec
  constructor
  swap
  · rintro ⟨P, hP, hRP⟩
    refine ⟨P, ?_, ((FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 P hP).2.2.1⟩
    have : R = fun _ => P := funext hRP
    rw [this]
    exact tendsto_const_nhds
  rintro ⟨L, hL, hrank⟩
  have hND := hR.1
  have hstep := hR.2
  have hsymm : ∀ k i j, R k j i = R k i j := fun k i j => by
    have := (hND k).1.1.apply i j
    simpa using this
  have hdiag : ∀ k i, R k i i = 1 := fun k => (hND k).2.1
  obtain ⟨-, a0, b0, c0, σ, hσ⟩ := hsec 0
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), π = σ.symm := ⟨_, rfl⟩
  have hσπ : ∀ x, σ (π x) = x := fun x => by rw [hπ]; simp
  have hπσ : ∀ x, π (σ x) = x := fun x => by rw [hπ]; simp
  have hanti : ∀ k, (∀ l, R k (π 1) l = -1 * R k (π 0) l) ∧
      (∀ l, R k l (π 1) = -1 * R k l (π 0)) := by
    intro k
    induction k with
    | zero =>
      have h1 : ∀ m, antipodalForm a0 b0 c0 1 m = -1 * antipodalForm a0 b0 c0 0 m := by
        intro m; fin_cases m <;> simp [antipodalForm]
      have h2 : ∀ m, antipodalForm a0 b0 c0 m 1 = -1 * antipodalForm a0 b0 c0 m 0 := by
        intro m; fin_cases m <;> simp [antipodalForm]
      refine ⟨fun l => ?_, fun l => ?_⟩
      · rw [hσ]; simp only [Matrix.submatrix_apply, hσπ]; exact h1 _
      · rw [hσ]; simp only [Matrix.submatrix_apply, hσπ]; exact h2 _
    | succ k ih =>
      rw [hstep k]
      exact pearson_row (R k) (-1) (by norm_num) (π 0) (π 1) ih.1 ih.2
  have hform : ∀ k, (R k).submatrix π π =
      antipodalForm (R k (π 0) (π 2)) (R k (π 0) (π 3)) (R k (π 2) (π 3)) := fun k =>
    af_of_anti (R k) π (hsymm k) (hdiag k) (fun l => by rw [(hanti k).1 l]; ring)
  have hent : ∀ i j, Filter.Tendsto (fun k => R k i j) Filter.atTop (𝓝 (L i j)) :=
    fun i j => ((continuous_id.matrix_elem i j).tendsto L).comp hL
  have hK : ∀ k, R (k + 1) ∈ K4 := fun k => by rw [hstep k]; exact f_takes_values_k4 _ (hND k)
  have hL1 : Filter.Tendsto (fun k => R (k + 1)) Filter.atTop (𝓝 L) :=
    hL.comp (Filter.tendsto_add_atTop_nat 1)
  have hLK4 : L ∈ K4 :=
    (k4_compact_invariant L).1.isClosed.mem_of_tendsto hL1 (Filter.Eventually.of_forall hK)
  have hLcorr := hLK4.1
  have hLfix : pearson L = L :=
    tendsto_nhds_unique ((cluster_set_forward_invariant R hR).2.2 id L strictMono_id hL) hL1
  have hL01 : L (π 0) (π 1) = -1 := by
    have h : ∀ k, R k (π 0) (π 1) = -1 := fun k => by
      rw [(hanti k).2, hdiag]; ring
    have := hent (π 0) (π 1)
    simp only [h] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hLND : NaturalDomain L := by
    refine ⟨hLcorr.1, hLcorr.2, fun h => ?_⟩
    have := congrFun (congrFun h (π 0)) (π 1)
    rw [hL01] at this
    simp [onesMat] at this
    norm_num at this
  have hLpos : ∀ i, 0 < rowLen L i := Goal.every_d_i_is_positive_on 4 (by norm_num) L hLND
  have hLeq : L * H 4 * L = D L * L * D L := by
    ext i j
    have h := congrFun (congrFun hLfix i) j
    rw [pearson_apply] at h
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hi := (hLpos i).ne'
    have hj := (hLpos j).ne'
    calc (L * H 4 * L) i j
        = rowLen L i * ((rowLen L i)⁻¹ * (L * H 4 * L) i j * (rowLen L j)⁻¹) * rowLen L j := by
          field_simp
      _ = rowLen L i * L i j * rowLen L j := by rw [h]
  have hLmem := (FPC.four_dimensional_rank_three_classification L).1
    ⟨hLcorr.1, hLcorr.2, hrank, hLpos, hLeq⟩
  have hLV : L (π 0) (π 2) = 0 ∧ L (π 0) (π 3) = 0 ∧ L (π 2) (π 3) = 1/3 := by
    rcases hLmem with (hT | ⟨τ, hτ⟩) | ⟨τ, hτ⟩
    · rw [Set.mem_singleton_iff] at hT
      rw [hT] at hL01
      exact absurd hL01 (T_ne _ _)
    · rw [hτ] at hL01
      exact absurd hL01 (U_ne _ _)
    · rw [hτ] at hL01 ⊢
      simp only [Matrix.submatrix_apply] at hL01 ⊢
      have hne : ∀ i j : Fin 4, i ≠ j → τ (π i) ≠ τ (π j) := fun i j h =>
        τ.injective.ne (π.injective.ne h)
      exact V_lemma _ _ _ _ (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
        (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide)) hL01
  have hbound : ∀ k i j, R k i j ^ 2 ≤ 1 := fun k i j =>
    (psd_entry (hND k).1 (hdiag k i) (hdiag k j)).1
  have habs : ∀ k i j, |R k i j| ≤ 1 := fun k i j => by
    have := hbound k i j
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (R k i j)]
  have hMt : Filter.Tendsto (fun k => antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)))
      Filter.atTop (𝓝 0) := by
    have := ((hent (π 0) (π 2)).abs).max ((hent (π 0) (π 3)).abs)
    rw [hLV.1, hLV.2.1] at this
    simpa [antipodalMax] using this
  rcases (le_max_of_le_left (abs_nonneg (R 0 (π 0) (π 2))) :
      0 ≤ antipodalMax (R 0 (π 0) (π 2)) (R 0 (π 0) (π 3))).lt_or_eq with hM0 | hM0
  · exfalso
    have hM0le : antipodalMax (R 0 (π 0) (π 2)) (R 0 (π 0) (π 3)) ≤ 1 := by
      simp only [antipodalMax]
      exact max_le (habs 0 _ _) (habs 0 _ _)
    have hmono : ∀ k, antipodalMax (R 0 (π 0) (π 2)) (R 0 (π 0) (π 3)) ≤
        antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        by_cases h1 : antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) < 1
        · exact ih.trans
            (m_increases_along_orbit R hR hsec k π _ _ _ (hform k) (hM0.trans_le ih) h1).le
        · rw [not_lt] at h1
          refine hM0le.trans ?_
          have key : ∀ j : Fin 4, 1 ≤ |R k (π 0) j| → 1 ≤ |R (k + 1) (π 0) j| := by
            intro j hj
            have habs1 : |R k (π 0) j| = 1 := le_antisymm (habs k _ _) hj
            have hsq : R k (π 0) j ^ 2 = 1 := by
              rw [← sq_abs, habs1]; norm_num
            have hcol := (psd_entry (hND k).1 (hdiag k (π 0)) (hdiag k j)).2 hsq
            have hrow : ∀ l, R k j l = R k (π 0) j * R k (π 0) l := fun l => by
              rw [hsymm k l j, hcol l, hsymm k l (π 0)]
            have hss : R k (π 0) j * R k (π 0) j = 1 := by rw [← sq]; exact hsq
            have := (pearson_row (R k) _ hss (π 0) j hrow hcol).2 (π 0)
            rw [← hstep k, hdiag, mul_one] at this
            rw [this]
            exact hj
          simp only [antipodalMax] at h1 ⊢
          rcases le_max_iff.1 h1 with h | h
          · exact le_max_of_le_left (key _ h)
          · exact le_max_of_le_right (key _ h)
    have := ge_of_tendsto hMt (Filter.Eventually.of_forall hmono)
    exact absurd this (not_le.2 hM0)
  · have h0 : R 0 (π 0) (π 2) = 0 ∧ R 0 (π 0) (π 3) = 0 := by
      have h1 := le_max_left |R 0 (π 0) (π 2)| |R 0 (π 0) (π 3)|
      have h2 := le_max_right |R 0 (π 0) (π 2)| |R 0 (π 0) (π 3)|
      rw [← hM0] at h1 h2
      exact ⟨abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2⟩
    have hsub : ∀ k, (R (k + 1)).submatrix π π = pearson ((R k).submatrix π π) := fun k => by
      rw [hstep k, pearson_submatrix]
    have hzero : ∀ k, R k (π 0) (π 2) = 0 ∧ R k (π 0) (π 3) = 0 := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        have hS := hsub k
        rw [hform k, ih.1, ih.2] at hS
        have e1 := congrFun (congrFun hS 0) 2
        have e2 := congrFun (congrFun hS 0) 3
        simp only [Matrix.submatrix_apply] at e1 e2
        exact ⟨e1.trans (pearson_af _).1, e2.trans (pearson_af _).2.1⟩
    have hc : ∀ k, R (k + 1) (π 2) (π 3) = (-(R k (π 2) (π 3)) ^ 2 + 6 * R k (π 2) (π 3) - 1) /
        (3 * R k (π 2) (π 3) ^ 2 - 2 * R k (π 2) (π 3) + 3) := by
      intro k
      have hS := hsub k
      rw [hform k, (hzero k).1, (hzero k).2] at hS
      have e := congrFun (congrFun hS 2) 3
      simp only [Matrix.submatrix_apply] at e
      rw [e, (pearson_af _).2.2]
    have hcm : Monotone (fun k => |R k (π 2) (π 3) - 1/3|) := by
      refine monotone_nat_of_le_succ (fun k => ?_)
      show |R k (π 2) (π 3) - 1/3| ≤ |R (k + 1) (π 2) (π 3) - 1/3|
      have := f_ineq _ (habs k (π 2) (π 3))
      rw [hc k]
      convert this using 4
    have hct : Filter.Tendsto (fun k => |R k (π 2) (π 3) - 1/3|) Filter.atTop (𝓝 0) := by
      have := ((hent (π 2) (π 3)).sub_const (1/3)).abs
      rw [hLV.2.2] at this
      simpa using this
    have hc13 : ∀ k, R k (π 2) (π 3) = 1/3 := by
      intro k
      have h1 := hcm.ge_of_tendsto hct k
      have h2 := abs_nonpos_iff.1 h1
      linarith
    have hV : antipodalForm 0 0 (1/3) = FPC.V := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [antipodalForm, FPC.V]
    refine ⟨FPC.V.submatrix σ σ, ⟨σ, rfl⟩, fun k => ?_⟩
    have hS := hform k
    rw [(hzero k).1, (hzero k).2, hc13 k, hV] at hS
    ext i j
    have := congrFun (congrFun hS (σ i)) (σ j)
    simp only [Matrix.submatrix_apply, hπσ] at this
    rw [Matrix.submatrix_apply]
    exact this

/-! ### The statement of the revision of 2026-11-12 (151a4ae)

`solution_weak` above is the statement this card had before that revision; `solution` below is the statement it has now. -/

lemma orbit_constant_of_initial_mem_V
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (h0 : R 0 ∈ FPC.Orb FPC.V) :
    ∀ k : ℕ, R k = R 0 := by
  have hfixed : R 0 ∈ FixedPointSet 4 :=
    ((FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 (R 0) h0).1
  have hpearson : pearson (R 0) = R 0 :=
    ((FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four.fixed_iff
      (by norm_num) (R 0)).mp hfixed).2
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      calc
        R (k + 1) = pearson (R k) := hR.2 k
        _ = pearson (R 0) := congrArg pearson ih
        _ = R 0 := hpearson

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k : ℕ, R k ∈ GC4.antipodalSector) →
      ((∃ L : Matrix (Fin 4) (Fin 4) ℝ,
          Filter.Tendsto R Filter.atTop (nhds L) ∧ L.rank = 3) ↔
        R 0 ∈ FPC.Orb FPC.V) ∧
      (R 0 ∈ FPC.Orb FPC.V → ∀ k : ℕ, R k = R 0) := by
  intro R hR hsec
  have hconst := orbit_constant_of_initial_mem_V R hR
  refine ⟨⟨?_, ?_⟩, hconst⟩
  · intro hlimit
    obtain ⟨P, hP, hRP⟩ := (solution_weak R hR hsec).mp hlimit
    rw [hRP 0]
    exact hP
  · intro h0
    exact (solution_weak R hR hsec).mpr ⟨R 0, h0, hconst h0⟩

end FixedPoints.Proofs.GC4.only_rank_three_limits_antipodal_sector
