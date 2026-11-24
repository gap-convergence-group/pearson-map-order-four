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
import FixedPoints.Cards.GC4.update_simplex_metric
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.condition_number_does_not_decrease

set_option backward.isDefEq.respectTransparency false
open FixedPoints FixedPoints.GC4

noncomputable abbrev eig (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (i : Fin 3) : ℝ :=
  h.eigenvalues₀ i
noncomputable def ev (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (i : Fin 3) : Fin 3 → ℝ :=
  h.eigenvectorBasis ((Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin 3))) (β := Fin 3) (Fintype.card_fin _)) i)
lemma ev_eigen (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (i : Fin 3) :
    M *ᵥ ev M h i = eig M h i • ev M h i := by
  simpa [eig, ev, IsHermitian.eigenvalues] using
    h.mulVec_eigenvectorBasis ((Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin 3))) (β := Fin 3) (Fintype.card_fin _)) i)
lemma ev_unit (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (i : Fin 3) :
    ev M h i ⬝ᵥ ev M h i = 1 := by
  let v := h.eigenvectorBasis ((Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin 3))) (β := Fin 3) (Fintype.card_fin _)) i)
  have hv : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, h.eigenvectorBasis.orthonormal.1, one_pow]
  simpa only [ev, v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hv
lemma eig_pos (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.PosDef) (i : Fin 3) :
    0 < eig M h.isHermitian i := by
  simpa [eig, IsHermitian.eigenvalues] using
    h.eigenvalues_pos ((Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin 3))) (β := Fin 3) (Fintype.card_fin _)) i)
lemma lower_psd (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (a : ℝ)
    (ha : ∀ i, a ≤ h.eigenvalues i) : (M - a • 1).PosSemidef := by
  rw [h.spectral_theorem]
  rw [← map_one (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary), ← map_smul,
    ← map_sub]
  have hd : (diagonal (fun i => h.eigenvalues i - a)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (ha i))
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, smul_one_eq_diagonal, ← diagonal_sub]
    using hd.mul_mul_conjTranspose_same (h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
lemma upper_psd (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (b : ℝ)
    (hb : ∀ i, h.eigenvalues i ≤ b) : (b • 1 - M).PosSemidef := by
  rw [h.spectral_theorem]
  rw [← map_one (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary), ← map_smul,
    ← map_sub]
  have hd : (diagonal (fun i => b - h.eigenvalues i)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hb i))
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    smul_one_eq_diagonal, ← diagonal_sub]
    using hd.mul_mul_conjTranspose_same (h.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
lemma min_psd (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) :
    (M - eig M h 2 • 1).PosSemidef := by
  apply lower_psd
  intro i
  exact h.eigenvalues₀_antitone (Fin.le_last _)
lemma max_psd (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) :
    (eig M h 0 • 1 - M).PosSemidef := by
  apply upper_psd
  intro i
  exact h.eigenvalues₀_antitone (Fin.zero_le _)
lemma quad_bounds (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (v : Fin 3 → ℝ) :
    eig M h 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v ∧
      v ⬝ᵥ M *ᵥ v ≤ eig M h 0 * (v ⬝ᵥ v) := by
  have h1 := (min_psd M h).dotProduct_mulVec_nonneg v
  have h2 := (max_psd M h).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩
lemma equal_extremes (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian)
    (he : eig M h 0 = eig M h 2) : M = eig M h 2 • 1 := by
  have hv : h.eigenvalues = fun _ => eig M h 2 := by
    funext i
    exact le_antisymm (he ▸ h.eigenvalues₀_antitone (Fin.zero_le _))
      (h.eigenvalues₀_antitone (Fin.le_last _))
  calc
    M = _ := h.spectral_theorem
    _ = eig M h 2 • 1 := by rw [hv]; simp [← smul_one_eq_diagonal]
lemma quad_extreme (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian)
    (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    (v ⬝ᵥ M *ᵥ v = eig M h 2 → M *ᵥ v = eig M h 2 • v) ∧
    (v ⬝ᵥ M *ᵥ v = eig M h 0 → M *ᵥ v = eig M h 0 • v) := by
  constructor
  · intro he
    have hz : star v ⬝ᵥ (M - eig M h 2 • 1) *ᵥ v = 0 := by
      simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hv, he]
    have := (min_psd M h).dotProduct_mulVec_zero_iff.mp hz
    simpa only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] using this
  · intro he
    have hz : star v ⬝ᵥ (eig M h 0 • 1 - M) *ᵥ v = 0 := by
      simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hv, he]
    have := (max_psd M h).dotProduct_mulVec_zero_iff.mp hz
    exact (sub_eq_zero.mp (by simpa only [sub_mulVec, smul_mulVec, one_mulVec] using this)).symm
open FixedPoints.Proofs.GC4.representation_over_regular_simplex
open FixedPoints.Proofs.GC4.update_simplex_metric
lemma frame (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X) :
    Xᵀ * X = (4 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hh := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => (4 / 3 : ℝ) • A)
    (simplex_left_inverse X hX)
  simpa only [Matrix.smul_mul, smul_smul, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num,
    one_smul] using hh
lemma dot_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) : u ⬝ᵥ Aᵀ *ᵥ v = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]
lemma frame_norm (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X)
    (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 4 / 3 := by
  rw [← dot_transpose, mulVec_mulVec, frame X hX, smul_mulVec, one_mulVec,
    dotProduct_smul, hv, smul_eq_mul, mul_one]
lemma frame_center (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X)
    (v : Fin 3 → ℝ) : ∑ i, (X *ᵥ v) i = 0 := by
  have hh : ones 4 ⬝ᵥ X *ᵥ v = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, simplex_center X hX, zero_dotProduct]
  simpa only [dotProduct, ones, one_mul] using hh
lemma H_quad (z : Fin 4 → ℝ) :
    z ⬝ᵥ H 4 *ᵥ z = ∑ i, z i ^ 2 - (∑ i, z i) ^ 2 / 4 := by
  norm_num [H, onesMat, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]
  ring
lemma H_norm (z : Fin 4 → ℝ) :
    (H 4 *ᵥ z) ⬝ᵥ (H 4 *ᵥ z) = z ⬝ᵥ H 4 *ᵥ z := by
  rw [← dot_transpose, h4_symm, mulVec_mulVec, h4_sq]
lemma H_dot (z w : Fin 4 → ℝ) (hz : ∑ i, z i = 0) :
    z ⬝ᵥ H 4 *ᵥ w = z ⬝ᵥ w := by
  have hh : z ⬝ᵥ H 4 *ᵥ w = z ⬝ᵥ w - (∑ i, z i) * (∑ i, w i) / 4 := by
    norm_num [H, onesMat, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]
    ring
  rw [hh, hz, zero_mul, zero_div, sub_zero]
lemma scatter_quad (X : Matrix (Fin 4) (Fin 3) ℝ) (w : Fin 4 → ℝ)
    (v : Fin 3 → ℝ) :
    v ⬝ᵥ gramScatter (diagonal w * X) *ᵥ v =
      (w * (X *ᵥ v)) ⬝ᵥ H 4 *ᵥ (w * (X *ᵥ v)) := by
  rw [gramScatter, ← mulVec_mulVec, ← mulVec_mulVec, dot_transpose,
    ← mulVec_mulVec]
  have hd : diagonal w *ᵥ (X *ᵥ v) = w * (X *ᵥ v) := by
    ext i
    exact mulVec_diagonal w (X *ᵥ v) i
  rw [hd]
lemma weighted_le (z c d : Fin 4 → ℝ) (h : ∀ i, c i ≤ d i) :
    (∑ i, c i * z i ^ 2) ≤ ∑ i, d i * z i ^ 2 := by
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))
lemma weighted_lt (z c d : Fin 4 → ℝ) (hz : z ⬝ᵥ z = 4 / 3)
    (h : ∀ i, c i < d i) : (∑ i, c i * z i ^ 2) < ∑ i, d i * z i ^ 2 := by
  have he : ∃ i, z i ≠ 0 := by
    by_contra! he
    norm_num [dotProduct, he] at hz
  obtain ⟨i, hi⟩ := he
  exact Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_right (h j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (h i) (sq_pos_of_ne_zero hi)⟩
lemma scatter_lower (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X)
    (w : Fin 4 → ℝ) (t : ℝ) (ht : 0 < t) (hw : ∀ i, t ≤ w i)
    (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    (4 / 3 : ℝ) * t ^ 2 ≤ v ⬝ᵥ gramScatter (diagonal w * X) *ᵥ v ∧
    ((∀ i, t < w i) → (4 / 3 : ℝ) * t ^ 2 <
      v ⬝ᵥ gramScatter (diagonal w * X) *ᵥ v) := by
  rw [scatter_quad]
  let z := X *ᵥ v
  have hz : z ⬝ᵥ z = 4 / 3 := frame_norm X hX v hv
  have hz' : ∑ i, z i ^ 2 = 4 / 3 := by simpa only [dotProduct, pow_two] using hz
  have hs := weighted_le z (fun _ => t) w hw
  rw [← Finset.mul_sum, hz'] at hs
  have hdot : z ⬝ᵥ (w * z) = ∑ i, w i * z i ^ 2 := by
    simp only [dotProduct, Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hc : (z ⬝ᵥ H 4 *ᵥ (w * z)) ^ 2 ≤
      (z ⬝ᵥ z) * ((H 4 *ᵥ (w * z)) ⬝ᵥ (H 4 *ᵥ (w * z))) := by
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (H 4 *ᵥ (w * z))
  rw [H_dot z _ (frame_center X hX v), hz, H_norm, hdot] at hc
  constructor
  · nlinarith
  · intro hws
    have hs' := weighted_lt z (fun _ => t) w hz hws
    rw [← Finset.mul_sum, hz'] at hs'
    nlinarith
lemma scatter_upper (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X)
    (w : Fin 4 → ℝ) (t : ℝ) (ht : 0 < t) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ t) (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ gramScatter (diagonal w * X) *ᵥ v ≤ (4 / 3 : ℝ) * t ^ 2 ∧
    ((∀ i, w i < t) → v ⬝ᵥ gramScatter (diagonal w * X) *ᵥ v <
      (4 / 3 : ℝ) * t ^ 2) := by
  rw [scatter_quad, H_quad]
  let z := X *ᵥ v
  have hz : z ⬝ᵥ z = 4 / 3 := frame_norm X hX v hv
  have hz' : ∑ i, z i ^ 2 = 4 / 3 := by simpa only [dotProduct, pow_two] using hz
  have hs := weighted_le z (fun i => w i ^ 2) (fun _ => t ^ 2)
    (fun i => pow_le_pow_left₀ (hw0 i) (hw i) 2)
  rw [← Finset.mul_sum, hz'] at hs
  simp only [Pi.mul_apply, mul_pow]
  constructor
  · nlinarith [sq_nonneg (∑ i, w i * (X *ᵥ v) i)]
  · intro hws
    have hs' := weighted_lt z (fun i => w i ^ 2) (fun _ => t ^ 2) hz
      (fun i => by nlinarith [hw0 i, hws i])
    rw [← Finset.mul_sum, hz'] at hs'
    nlinarith [sq_nonneg (∑ i, w i * (X *ᵥ v) i)]
lemma row_quad (X : Matrix (Fin 4) (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 4) :
    (X * M * Xᵀ) i i = X i ⬝ᵥ M *ᵥ X i := by
  rw [dotProduct_mulVec]
  rfl
lemma row_unit (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X) (i : Fin 4) :
    X i ⬝ᵥ X i = 1 := by simpa only [dotProduct, pow_two] using hX.1 i
lemma row_bounds (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian) (i : Fin 4) :
    eig M hM 2 ≤ (X * M * Xᵀ) i i ∧ (X * M * Xᵀ) i i ≤ eig M hM 0 := by
  simpa only [row_quad, row_unit X hX i, mul_one] using quad_bounds M hM (X i)
lemma row_strict (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian)
    (hlt : eig M hM 2 < eig M hM 0) :
    (∀ i, eig M hM 2 < (X * M * Xᵀ) i i) ∨
      (∀ i, (X * M * Xᵀ) i i < eig M hM 0) := by
  by_cases hh : ∀ i, eig M hM 2 < (X * M * Xᵀ) i i
  · exact Or.inl hh
  · right
    push Not at hh
    obtain ⟨i, hi⟩ := hh
    have hiq := le_antisymm hi (row_bounds X hX M hM i).1
    have hie := (quad_extreme M hM (X i) (row_unit X hX i)).1
      ((row_quad X M i).symm.trans hiq)
    intro j
    by_contra! hj
    have hjq := le_antisymm (row_bounds X hX M hM j).2 hj
    have hje := (quad_extreme M hM (X j) (row_unit X hX j)).2
      ((row_quad X M j).symm.trans hjq)
    have hij : i ≠ j := by intro he; subst j; linarith
    have hs : X i ⬝ᵥ X j = -1 / 3 := hX.2 i j hij
    have hm : X i ⬝ᵥ M *ᵥ X j = (M *ᵥ X i) ⬝ᵥ X j := by
      have ht : Mᵀ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq
      rw [← dot_transpose, ht]
    rw [hie, hje, dotProduct_smul, smul_dotProduct, hs] at hm
    simp only [smul_eq_mul] at hm
    linarith
lemma update_quad (M C : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian)
    (v : Fin 3 → ℝ) (l : ℝ) (hv : M *ᵥ v = l • v) :
    v ⬝ᵥ (M * C * M) *ᵥ v = l ^ 2 * (v ⬝ᵥ C *ᵥ v) := by
  have ht : Mᵀ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← ht, dot_transpose]
  rw [ht, hv, mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring
lemma scale_identity (a : ℝ) (ha : 0 < a) :
    a ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt a)⁻¹ ^ 2) = (4 / 3 : ℝ) * a := by
  rw [inv_pow, Real.sq_sqrt ha.le]
  field_simp
lemma metric_eigen_bounds (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : IsRegularSimplexMatrix X)
    (M N : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef) (hN : N.PosDef)
    (hdef : N = M * gramScatter
      (diagonal (fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹) * X) * M) :
    (4 / 3 : ℝ) * eig M hM.isHermitian 0 ≤ eig N hN.isHermitian 0 ∧
    eig N hN.isHermitian 2 ≤ (4 / 3 : ℝ) * eig M hM.isHermitian 2 ∧
    (eig M hM.isHermitian 2 < eig M hM.isHermitian 0 →
      (4 / 3 : ℝ) * eig M hM.isHermitian 0 < eig N hN.isHermitian 0 ∨
      eig N hN.isHermitian 2 < (4 / 3 : ℝ) * eig M hM.isHermitian 2) := by
  let a := eig M hM.isHermitian 2
  let b := eig M hM.isHermitian 0
  let w := fun i => (Real.sqrt ((X * M * Xᵀ) i i))⁻¹
  let C := gramScatter (diagonal w * X)
  have ha : 0 < a := eig_pos M hM 2
  have hb : 0 < b := eig_pos M hM 0
  have hd (i : Fin 4) : 0 < Real.sqrt ((X * M * Xᵀ) i i) := metric_diag_pos X hX M hM i
  have hwlo (i : Fin 4) : (Real.sqrt b)⁻¹ ≤ w i :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr hb) (hd i)).mpr
      (Real.sqrt_le_sqrt (row_bounds X hX M hM.isHermitian i).2)
  have hwhi (i : Fin 4) : w i ≤ (Real.sqrt a)⁻¹ :=
    (inv_le_inv₀ (hd i) (Real.sqrt_pos.mpr ha)).mpr
      (Real.sqrt_le_sqrt (row_bounds X hX M hM.isHermitian i).1)
  let u := ev M hM.isHermitian 0
  let v := ev M hM.isHermitian 2
  have hu : u ⬝ᵥ u = 1 := ev_unit M hM.isHermitian 0
  have hv : v ⬝ᵥ v = 1 := ev_unit M hM.isHermitian 2
  have hNu : u ⬝ᵥ N *ᵥ u = b ^ 2 * (u ⬝ᵥ C *ᵥ u) := by
    rw [hdef]
    exact update_quad M C hM.isHermitian u b (ev_eigen M hM.isHermitian 0)
  have hNv : v ⬝ᵥ N *ᵥ v = a ^ 2 * (v ⬝ᵥ C *ᵥ v) := by
    rw [hdef]
    exact update_quad M C hM.isHermitian v a (ev_eigen M hM.isHermitian 2)
  have hNu' : u ⬝ᵥ N *ᵥ u ≤ eig N hN.isHermitian 0 := by
    simpa only [hu, mul_one] using (quad_bounds N hN.isHermitian u).2
  have hNv' : eig N hN.isHermitian 2 ≤ v ⬝ᵥ N *ᵥ v := by
    simpa only [hv, mul_one] using (quad_bounds N hN.isHermitian v).1
  have hl := scatter_lower X hX w (Real.sqrt b)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hb)) hwlo u hu
  have hh := scatter_upper X hX w (Real.sqrt a)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr ha))
    (fun i => (inv_pos.mpr (hd i)).le) hwhi v hv
  refine ⟨?_, ?_, ?_⟩
  · calc
      (4 / 3 : ℝ) * b = b ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt b)⁻¹ ^ 2) := (scale_identity b hb).symm
      _ ≤ b ^ 2 * (u ⬝ᵥ C *ᵥ u) := mul_le_mul_of_nonneg_left hl.1 (sq_nonneg _)
      _ = u ⬝ᵥ N *ᵥ u := hNu.symm
      _ ≤ eig N hN.isHermitian 0 := hNu'
  · calc
      eig N hN.isHermitian 2 ≤ v ⬝ᵥ N *ᵥ v := hNv'
      _ = a ^ 2 * (v ⬝ᵥ C *ᵥ v) := hNv
      _ ≤ a ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt a)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg _)
      _ = (4 / 3 : ℝ) * a := scale_identity a ha
  · intro hab
    rcases row_strict X hX M hM.isHermitian hab with hrows | hrows
    · right
      have hws (i : Fin 4) : w i < (Real.sqrt a)⁻¹ :=
        (inv_lt_inv₀ (hd i) (Real.sqrt_pos.mpr ha)).mpr
          (Real.sqrt_lt_sqrt ha.le (hrows i))
      calc
        eig N hN.isHermitian 2 ≤ v ⬝ᵥ N *ᵥ v := hNv'
        _ = a ^ 2 * (v ⬝ᵥ C *ᵥ v) := hNv
        _ < a ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt a)⁻¹ ^ 2) :=
          mul_lt_mul_of_pos_left (hh.2 hws) (sq_pos_of_pos ha)
        _ = (4 / 3 : ℝ) * a := scale_identity a ha
    · left
      have hws (i : Fin 4) : (Real.sqrt b)⁻¹ < w i :=
        (inv_lt_inv₀ (Real.sqrt_pos.mpr hb) (hd i)).mpr
          (Real.sqrt_lt_sqrt (le_of_lt (Real.sqrt_pos.mp (hd i))) (hrows i))
      calc
        (4 / 3 : ℝ) * b = b ^ 2 * ((4 / 3 : ℝ) * (Real.sqrt b)⁻¹ ^ 2) := (scale_identity b hb).symm
        _ < b ^ 2 * (u ⬝ᵥ C *ᵥ u) := mul_lt_mul_of_pos_left (hl.2 hws) (sq_pos_of_pos hb)
        _ = u ⬝ᵥ N *ᵥ u := hNu.symm
        _ ≤ eig N hN.isHermitian 0 := hNu'
lemma ev_quad (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M.IsHermitian) (i : Fin 3) :
    ev M h i ⬝ᵥ M *ᵥ ev M h i = eig M h i := by
  rw [ev_eigen, dotProduct_smul, ev_unit, smul_eq_mul, mul_one]
lemma scaled_extremes (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.IsHermitian) (hN : N.IsHermitian) (c : ℝ) (hc : 0 < c)
    (hscale : N = c • M) :
    eig N hN 0 = c * eig M hM 0 ∧ eig N hN 2 = c * eig M hM 2 := by
  have hq (v : Fin 3 → ℝ) : v ⬝ᵥ N *ᵥ v = c * (v ⬝ᵥ M *ᵥ v) := by
    rw [hscale, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hNN0 := quad_bounds M hM (ev N hN 0)
  have hNN2 := quad_bounds M hM (ev N hN 2)
  have hMM0 := quad_bounds N hN (ev M hM 0)
  have hMM2 := quad_bounds N hN (ev M hM 2)
  simp only [ev_unit, mul_one] at hNN0 hNN2 hMM0 hMM2
  have he0 := hq (ev N hN 0)
  have he2 := hq (ev N hN 2)
  rw [ev_quad] at he0 he2
  rw [hq, ev_quad] at hMM0 hMM2
  constructor
  · exact le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hNN0.2 hc.le]) hMM0.2
  · exact le_antisymm hMM2.1 (by nlinarith [mul_le_mul_of_nonneg_left hNN2.1 hc.le])
lemma condition_scale (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.PosDef) (hN : N.PosDef) (c : ℝ) (hc : 0 < c)
    (hscale : N = c • M) : conditionNumber N = conditionNumber M := by
  unfold conditionNumber
  rw [dite_eq_left hM.isHermitian, dite_eq_left hN.isHermitian]
  change eig N hN.isHermitian 0 / eig N hN.isHermitian 2 =
    eig M hM.isHermitian 0 / eig M hM.isHermitian 2
  rw [(scaled_extremes M N hM.isHermitian hN.isHermitian c hc hscale).1,
    (scaled_extremes M N hM.isHermitian hN.isHermitian c hc hscale).2]
  exact mul_div_mul_left _ _ hc.ne'
lemma simplex_properties (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h : IsSimplexMetric X R M) : R ∈ CFP.CorrelationMatrices 4 ∧ R.rank = 3 ∧
      ∃ w, HasPositiveSupport w 4 ∧ R *ᵥ w = 0 := by
  let d : Fin 4 → ℝ := fun i => Real.sqrt ((X * M * Xᵀ) i i)
  have hd (i : Fin 4) : 0 < d i := metric_diag_pos X h.1 M h.2.1 i
  have hR : R.PosSemidef := by
    have hp := h.2.1.posSemidef.mul_mul_conjTranspose_same X
    have hpp := hp.mul_mul_conjTranspose_same (diagonal (fun i => (d i)⁻¹))
    rw [h.2.2]
    simpa only [d, conjTranspose_eq_transpose_of_trivial, diagonal_transpose] using hpp
  have hdiag (i : Fin 4) : R i i = 1 := by
    rw [h.2.2]
    simp only [diagonal_mul, mul_diagonal]
    have hs : (X * M * Xᵀ) i i = d i ^ 2 :=
      (Real.sq_sqrt (Real.sqrt_pos.mp (hd i)).le).symm
    change (d i)⁻¹ * (X * M * Xᵀ) i i * (d i)⁻¹ = 1
    rw [hs]
    field_simp [(hd i).ne']
  have hr : R.rank = 3 := by
    let L := (3 / 4 : ℝ) • Xᵀ
    have hl : L * X = 1 := simplex_left_inverse X h.1
    have hlt : Xᵀ * Lᵀ = 1 := by simpa only [transpose_mul, transpose_one] using congrArg Matrix.transpose hl
    have hrec : L * (diagonal d * R * diagonal d) * Lᵀ = M := by
      have he : diagonal d * R * diagonal d = X * M * Xᵀ := by
        ext i j
        simpa only [diagonal_mul, mul_diagonal, d] using
          (metric_unnormalize X R M h i j).symm
      rw [he]
      calc
        L * (X * M * Xᵀ) * Lᵀ = (L * X) * M * (Xᵀ * Lᵀ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hl, hlt, Matrix.one_mul, Matrix.mul_one]
    apply le_antisymm
    · calc
        R.rank ≤ (X * M * Xᵀ).rank := by
          conv_lhs => rw [h.2.2]
          exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
        _ ≤ X.rank := (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
        _ = 3 := simplex_rank X h.1
    · calc
        3 = M.rank := (rank_of_isUnit M h.2.1.isUnit).symm
        _ ≤ (diagonal d * R * diagonal d).rank := by
          conv_lhs => rw [← hrec]
          exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
        _ ≤ R.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨⟨hR, hdiag⟩, hr, d, ⟨fun i => (hd i).le, ?_⟩,
    metric_norm_kernel X R M h⟩
  have he : {i | 0 < d i} = (Set.univ : Set (Fin 4)) := by ext i; simp [hd i]
  rw [he]
  simp
lemma metrics_proportional (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : IsSimplexMetric X R M) (hN : IsSimplexMetric X R N) :
    ∃ c : ℝ, 0 < c ∧ N = c • M := by
  obtain ⟨hR, hr, hw⟩ := simplex_properties X R M hM
  obtain ⟨B, _, hu⟩ := FixedPoints.GC4.representation_over_regular_simplex X R hM.1 hR hr hw
  obtain ⟨a, ha, hMa⟩ := hu M hM
  obtain ⟨b, hb, hNb⟩ := hu N hN
  refine ⟨b / a, div_pos hb ha, ?_⟩
  rw [hMa, hNb, smul_smul, div_mul_cancel₀ _ ha.ne']

theorem solution :
    ∀ (X : Matrix (Fin 4) (Fin 3) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (M M' : Matrix (Fin 3) (Fin 3) ℝ),
  GC4.IsSimplexMetric X R M →
  GC4.IsSimplexMetric X (pearson R) M' →
  GC4.conditionNumber M ≤ GC4.conditionNumber M' ∧
    (GC4.conditionNumber M' = GC4.conditionNumber M →
      ∃ c : ℝ, 0 < c ∧ M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  intro X R M M' hM hM'
  obtain ⟨_, N, hdef, hN⟩ := FixedPoints.GC4.update_simplex_metric X R M hM
  obtain ⟨c, hc, hscale⟩ := metrics_proportional X (pearson R) N M' hN hM'
  rw [condition_scale N M' hN.2.1 hM'.2.1 c hc hscale]
  have hb := metric_eigen_bounds X hM.1 M N hM.2.1 hN.2.1 hdef
  have ha0 := eig_pos M hM.2.1 2
  have hb0 := eig_pos M hM.2.1 0
  have han0 := eig_pos N hN.2.1 2
  have hprod : eig M hM.2.1.isHermitian 0 * eig N hN.2.1.isHermitian 2 ≤
      eig N hN.2.1.isHermitian 0 * eig M hM.2.1.isHermitian 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hb.1 ha0.le,
      mul_le_mul_of_nonneg_left hb.2.1 hb0.le]
  have hcondM : conditionNumber M = eig M hM.2.1.isHermitian 0 / eig M hM.2.1.isHermitian 2 := by
    unfold conditionNumber
    exact dite_eq_left hM.2.1.isHermitian
  have hcondN : conditionNumber N = eig N hN.2.1.isHermitian 0 / eig N hN.2.1.isHermitian 2 := by
    unfold conditionNumber
    exact dite_eq_left hN.2.1.isHermitian
  constructor
  · rw [hcondM, hcondN]
    exact (div_le_div_iff₀ ha0 han0).mpr hprod
  · intro he
    have hext : eig M hM.2.1.isHermitian 0 = eig M hM.2.1.isHermitian 2 := by
      by_contra hne
      have hlt : eig M hM.2.1.isHermitian 2 < eig M hM.2.1.isHermitian 0 :=
        lt_of_le_of_ne (hM.2.1.isHermitian.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 2))
          (Ne.symm hne)
      rw [hcondN, hcondM] at he
      have hcross := (div_eq_div_iff han0.ne' ha0.ne').mp he
      rcases hb.2.2 hlt with hstrict | hstrict
      · nlinarith [mul_lt_mul_of_pos_left hstrict ha0,
          mul_le_mul_of_nonneg_left hb.2.1 hb0.le]
      · nlinarith [mul_le_mul_of_nonneg_left hb.1 ha0.le,
          mul_lt_mul_of_pos_left hstrict hb0]
    exact ⟨_, ha0, equal_extremes M hM.2.1.isHermitian hext⟩

end FixedPoints.Proofs.GC4.condition_number_does_not_decrease
