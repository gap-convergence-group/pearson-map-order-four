import FixedPoints.Defs
open Matrix Filter Topology
open FixedPoints.CorankTwo
namespace FixedPoints.Proofs.CorankTwo.R_fixed

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable def core {p : ℕ} (v : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - vecMulVec v v + (1 / 2 : ℝ) •
    (vecMulVec (fun i => v i ^ 2) (ones p) + vecMulVec (ones p) (fun i => v i ^ 2)) +
    (μ4 v / 4 - 9 / (4 * p)) • vecMulVec (ones p) (ones p)

noncomputable def proj {p : ℕ} (v : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - vecMulVec v v + (1 / 2 : ℝ) • vecMulVec (ones p) (fun i => v i ^ 2) -
    (3 / (2 * p) : ℝ) • vecMulVec (ones p) (ones p)

lemma ones_outer (p : ℕ) : onesMat p = vecMulVec (ones p) (ones p) := by
  ext i j
  simp [onesMat, ones, vecMulVec]

lemma moments {p : ℕ} (v : Fin p → ℝ) (hv : Admissible v) :
    ones p ⬝ᵥ ones p = (p : ℝ) ∧
    v ⬝ᵥ v = 1 ∧
    ones p ⬝ᵥ v = 0 ∧ v ⬝ᵥ ones p = 0 ∧
    (fun i => v i ^ 2) ⬝ᵥ ones p = 1 ∧
    ones p ⬝ᵥ (fun i => v i ^ 2) = 1 ∧
    v ⬝ᵥ (fun i => v i ^ 2) = 0 ∧
    (fun i => v i ^ 2) ⬝ᵥ v = 0 ∧
    (fun i => v i ^ 2) ⬝ᵥ (fun i => v i ^ 2) = μ4 v := by
  rcases hv with ⟨h1, h2, h3⟩
  have h23 : ∀ x : ℝ, x * x ^ 2 = x ^ 3 := by intro x; ring
  have h32 : ∀ x : ℝ, x ^ 2 * x = x ^ 3 := by intro x; ring
  have h4 : ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 := by intro x; ring
  simp [dotProduct, ones, ← pow_two, h1, h2, h3, h23, h32, h4, μ4, ← pow_mul]

lemma core_mul_H {p : ℕ} (hp : 0 < p) (v : Fin p → ℝ) (hv : Admissible v) :
    core v * H p = proj v := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  rcases moments v hv with ⟨hee, hvv, hev, hve, hae, hea, hva, hav, haa⟩
  simp only [core, H, ones_outer, proj, add_mul, sub_mul, mul_add, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    vecMulVec_mul_vecMulVec, hee, hvv, hev, hve, hae, hea, hva, hav, haa,
    vecMulVec_smul, zero_smul, one_smul, vecMulVec_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  field_simp
  <;> ring

lemma proj_mul_core {p : ℕ} (hp : 0 < p) (v : Fin p → ℝ) (hv : Admissible v) :
    proj v * core v = core v := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  rcases moments v hv with ⟨hee, hvv, hev, hve, hae, hea, hva, hav, haa⟩
  simp only [core, proj, add_mul, sub_mul, mul_add, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    vecMulVec_mul_vecMulVec, hee, hvv, hev, hve, hae, hea, hva, hav, haa,
    vecMulVec_smul, zero_smul, one_smul, vecMulVec_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  field_simp
  <;> ring

lemma core_hermitian {p : ℕ} (v : Fin p → ℝ) : (core v).IsHermitian := by
  ext i j
  simp [core, conjTranspose_apply, vecMulVec, ones, Matrix.one_apply, eq_comm]
  <;> ring

lemma H_psd {p : ℕ} (hp : 0 < p) : (H p).PosSemidef := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hee : ones p ⬝ᵥ ones p = (p : ℝ) := by simp [dotProduct, ones]
  have ht : (H p)ᴴ = H p := by
    ext i j
    simp [H, onesMat, conjTranspose_apply, Matrix.one_apply, eq_comm]
  have hh : H p * H p = H p := by
    simp only [H, ones_outer, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, vecMulVec_mul_vecMulVec, hee, vecMulVec_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  have h := posSemidef_self_mul_conjTranspose (H p)
  rwa [ht, hh] at h

lemma rank_eq_trace_of_idem {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (hM : M * M = M) : (M.rank : ℝ) = M.trace := by
  have hi : IsIdempotentElem M.toLin' := by
    change M.toLin'.comp M.toLin' = M.toLin'
    rw [← Matrix.toLin'_mul, hM]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem M.toLin').mpr hi).trace
  rw [Matrix.trace_toLin'_eq] at ht
  exact ht.symm

lemma rank_smul_real {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (c : ℝ) (hc : c ≠ 0) : (c • M).rank = M.rank := by
  have hle (d : ℝ) (N : Matrix (Fin p) (Fin p) ℝ) : (d • N).rank ≤ N.rank := by
    simpa only [Matrix.smul_mul, one_mul] using
      rank_mul_le_right (d • (1 : Matrix (Fin p) (Fin p) ℝ)) N
  apply le_antisymm (hle c M)
  have h := hle c⁻¹ (c • M)
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h

lemma proj_trace {p : ℕ} (hp : 0 < p) (v : Fin p → ℝ) (hv : Admissible v) :
    (proj v).trace = (p : ℝ) - 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  rcases moments v hv with ⟨hee, hvv, hev, hve, hae, hea, hva, hav, haa⟩
  simp only [proj, trace_sub, trace_add, trace_smul, trace_one, trace_vecMulVec,
    Fintype.card_fin, hvv, hea, hee, smul_eq_mul]
  field_simp
  <;> ring

lemma H_mul_ones {p : ℕ} (hp : 0 < p) : H p * onesMat p = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hee : ones p ⬝ᵥ ones p = (p : ℝ) := by simp [dotProduct, ones]
  simp [H, ones_outer, sub_mul, Matrix.smul_mul, vecMulVec_mul_vecMulVec,
    hee, vecMulVec_smul, smul_smul, hp0]

theorem solution :
    ∀ {p : ℕ} (hp : 3 ≤ p) (v : Fin p → ℝ) (hv : Admissible v), R v ∈ FixedPointSet p ∧ (R v).rank = p - 2 ∧ R v * H p * R v = α v • R v := by
  intro p hp v hv
  have hp' : 0 < p := by omega
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp')
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 0 ≤ μ4 v := Finset.sum_nonneg (fun i _ => by positivity)
  have hd : 0 < 4 * (p : ℝ) + p * μ4 v - 9 := by
    have : 0 ≤ (p : ℝ) * μ4 v := mul_nonneg (by positivity) hm
    linarith
  have ha : 0 < α v := div_pos (by positivity) hd
  have hR : R v = α v • core v := by rw [R, core, ones_outer]
  have hKH := core_mul_H hp' v hv
  have hEK := proj_mul_core hp' v hv
  have hKHK : core v * H p * core v = core v := by rw [hKH, hEK]
  have hEE : proj v * proj v = proj v := by
    calc
      proj v * proj v = (core v * H p) * (core v * H p) := by rw [hKH]
      _ = (core v * H p * core v) * H p := by simp only [mul_assoc]
      _ = proj v := by rw [hKHK, hKH]
  have htr := rank_eq_trace_of_idem (proj v) hEE
  rw [proj_trace hp' v hv] at htr
  have hrankE : (proj v).rank = p - 2 := by
    have hc : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]
      norm_num
    exact_mod_cast htr.trans hc.symm
  have hrankK : (core v).rank = p - 2 := by
    have hle := rank_mul_le_left (core v) (H p)
    rw [hKH] at hle
    have hge := rank_mul_le_left (proj v) (core v)
    rw [hEK] at hge
    exact (le_antisymm hge hle).trans hrankE
  have hpsdK : (core v).PosSemidef := by
    have h := (H_psd hp').mul_mul_conjTranspose_same (core v)
    rwa [(core_hermitian v).eq, hKHK] at h
  have hpsd : (R v).PosSemidef := by rw [hR]; exact hpsdK.smul ha.le
  have hdiag : ∀ i, R v i i = 1 := by
    intro i
    rw [hR]
    simp [core, vecMulVec, ones, smul_eq_mul, α]
    field_simp [ne_of_gt hd, hp0]
    ring_nf
    field_simp [show (-9 + (p : ℝ) * 4 + p * μ4 v) ≠ 0 by linarith]
    <;> ring
  have hrel : R v * H p * R v = α v • R v := by
    rw [hR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hKHK]
  have hne : R v ≠ onesMat p := by
    intro heq
    have hh := hrel
    rw [heq, mul_assoc, H_mul_ones hp', mul_zero] at hh
    have hi := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M ⟨0, hp'⟩ ⟨0, hp'⟩) hh
    have hz : α v = 0 := by simpa [onesMat] using hi.symm
    exact ha.ne' hz
  have hlen : ∀ i, rowLen (R v) i = Real.sqrt (α v) := by
    intro i
    simp [rowLen, rowLenSq, hrel, hdiag, smul_eq_mul]
  have hD : D (R v) = Real.sqrt (α v) • 1 := by
    simp [D, hlen, smul_one_eq_diagonal]
  refine ⟨⟨⟨hpsd, hdiag, hne⟩, ?_⟩, ?_, hrel⟩
  · rw [hD, hrel]
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
      Real.mul_self_sqrt ha.le]
  · rw [hR, rank_smul_real _ _ ha.ne', hrankK]

end FixedPoints.Proofs.CorankTwo.R_fixed
