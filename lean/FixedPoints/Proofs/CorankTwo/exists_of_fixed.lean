import FixedPoints.Defs
open Matrix Filter Topology
open FixedPoints.CorankTwo
namespace FixedPoints.Proofs.CorankTwo.exists_of_fixed

set_option linter.unusedSimpArgs false

lemma rank_smul_real {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) {c : ℝ}
    (hc : c ≠ 0) : (c • A).rank = A.rank := by
  unfold Matrix.rank
  have h : (c • A).mulVecLin = c • A.mulVecLin := by
    ext x i
    simp [Matrix.smul_mulVec]
  rw [h, LinearMap.range_smul _ _ hc]

lemma ones_mul {p : ℕ} : onesMat p * onesMat p = (p : ℝ) • onesMat p := by
  ext i j
  simp [Matrix.mul_apply, onesMat]

lemma center_props {p : ℕ} (hp : p ≠ 0) :
    (H p)ᵀ = H p ∧ H p * H p = H p ∧ H p *ᵥ ones p = 0 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [H, Matrix.transpose_apply, onesMat, Matrix.one_apply, eq_comm]
  · unfold H
    rw [sub_mul, mul_sub, mul_sub]
    simp only [one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, ones_mul,
      smul_smul]
    have h : (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * p) = (p : ℝ)⁻¹ := by field_simp
    rw [h]
    abel
  · ext i
    simp [H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
      onesMat, ones, hp', Matrix.one_apply]

lemma projection_eigs {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hs : A.IsHermitian) (hi : A * A = A) (i : Fin p) :
    hs.eigenvalues i = 0 ∨ hs.eigenvalues i = 1 := by
  have hn : (hs.eigenvectorBasis i).ofLp ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hs.eigenvectorBasis.orthonormal.ne_zero i)
  have he := congrArg (fun M => M *ᵥ (hs.eigenvectorBasis i).ofLp) hi
  dsimp only at he
  rw [← Matrix.mulVec_mulVec, hs.mulVec_eigenvectorBasis, Matrix.mulVec_smul,
    hs.mulVec_eigenvectorBasis, smul_smul] at he
  have hh := smul_left_injective ℝ hn he
  rcases mul_eq_zero.mp (show hs.eigenvalues i * (hs.eigenvalues i - 1) = 0 by
    nlinarith [hh]) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma projection_trace {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hs : A.IsHermitian) (hi : A * A = A) : A.trace = (A.rank : ℝ) := by
  classical
  rw [hs.trace_eq_sum_eigenvalues, hs.rank_eq_card_non_zero_eigs]
  simp only [Fintype.card_subtype]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  rcases projection_eigs hs hi i with h | h <;> simp [h]

lemma projection_rank_one {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hs : A.IsHermitian) (hi : A * A = A) (hr : A.rank = 1) :
    ∃ v : Fin p → ℝ, (∑ i, v i ^ 2) = 1 ∧ A = vecMulVec v v := by
  classical
  have hc : (Finset.univ.filter (fun i => hs.eigenvalues i ≠ 0)).card = 1 := by
    simpa only [hs.rank_eq_card_non_zero_eigs, Fintype.card_subtype] using hr
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  have he : hs.eigenvalues k = 1 := by
    have : hs.eigenvalues k ≠ 0 := by
      have := hk ▸ Finset.mem_singleton_self k
      exact (Finset.mem_filter.mp this).2
    exact (projection_eigs hs hi k).resolve_left this
  have hz : ∀ j, j ≠ k → hs.eigenvalues j = 0 := by
    intro j hj
    by_contra hn
    have : j ∈ Finset.univ.filter (fun i => hs.eigenvalues i ≠ 0) := by simp [hn]
    rw [hk] at this
    exact hj (Finset.mem_singleton.mp this)
  refine ⟨(hs.eigenvectorBasis k).ofLp, ?_, ?_⟩
  · have hn := EuclideanSpace.norm_sq_eq (hs.eigenvectorBasis k)
    simpa [hs.eigenvectorBasis.orthonormal.1 k, Real.norm_eq_abs, sq_abs] using hn.symm
  · conv_lhs => rw [hs.spectral_theorem]
    ext i j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.conjTranspose_apply,
      star_trivial, Matrix.vecMulVec_apply]
    try simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single k]
    · simp [he, hs.eigenvectorUnitary_apply]
    · intro b _ hb
      simp [hz b hb]
    · simp


lemma fixed_scale {p : ℕ} (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S ∈ FixedPointSet p) (heq : EqualRowLengths S) :
    ∃ c : ℝ, c ≠ 0 ∧ S * H p * S = c • S := by
  classical
  let i₀ : Fin p := ⟨0, hp⟩
  let d := rowLen S i₀
  have hD : D S = d • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j
    simp only [D, diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs with h
    · subst j
      simpa [d] using heq i i₀
    · simp
  have hfix : S * H p * S = d ^ 2 • S := by
    calc
      _ = D S * S * D S := hS.2
      _ = d ^ 2 • S := by rw [hD]; simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  refine ⟨d ^ 2, ?_, hfix⟩
  intro hz
  have hs : Sᵀ = S := by simpa using hS.1.1.isHermitian.eq
  obtain ⟨ht, hh, _⟩ := center_props (Nat.ne_of_gt hp)
  have hg : (H p * S)ᴴ * (H p * S) = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hs, ht]
    calc
      S * H p * (H p * S) = S * (H p * H p) * S := by simp [mul_assoc]
      _ = 0 := by rw [hh, hfix, hz, zero_smul]
  have hzero : H p * S = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hg
  have he : S = (p : ℝ)⁻¹ • (onesMat p * S) := by
    simpa [H, sub_mul, Matrix.smul_mul, sub_eq_zero] using hzero
  apply hS.1.2.2
  ext i j
  have hij := congrFun (congrFun he i) j
  have hjj := congrFun (congrFun he j) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, onesMat, of_apply,
    one_mul] at hij hjj
  simpa [onesMat] using hij.trans (hjj.symm.trans (hS.1.2.1 j))

lemma centered_vector {p : ℕ} (hp : 3 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ)
    (hs : Sᵀ = S) (hr : S.rank = p - 2) {c : ℝ} (hc : c ≠ 0)
    (hf : S * H p * S = c • S) :
    ∃ v : Fin p → ℝ, (∑ i, v i) = 0 ∧ (∑ i, v i ^ 2) = 1 ∧
      H p * S * H p = c • (H p - vecMulVec v v) := by
  classical
  obtain ⟨ht, hh, ho⟩ := center_props (show p ≠ 0 by omega)
  let B := H p * S * H p
  let P := c⁻¹ • B
  have hb : Bᵀ = B := by simp [B, transpose_mul, ht, hs, mul_assoc]
  have hbp : B * B = c • B := by
    calc
      _ = H p * S * (H p * H p) * S * H p := by simp [B, mul_assoc]
      _ = H p * (S * H p * S) * H p := by rw [hh]; simp [mul_assoc]
      _ = c • B := by rw [hf]; simp [B, Matrix.mul_smul, Matrix.smul_mul]
  have hpt : Pᵀ = P := by simp [P, transpose_smul, hb]
  have hpi : P * P = P := by
    simp [P, Matrix.smul_mul, Matrix.mul_smul, hbp, smul_smul, hc]
  have hhp : H p * P = P := by
    simp [P, B, Matrix.mul_smul, ← mul_assoc, hh]
  have hph : P * H p = P := by
    simp [P, B, Matrix.smul_mul, mul_assoc, hh]
  have hpr : P.rank = p - 2 := by
    rw [rank_smul_real _ (inv_ne_zero hc)]
    apply le_antisymm
    · exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans_eq hr)
    · have he : S * B * S = (c * c) • S := by
        calc
          _ = (S * H p * S) * H p * S := by simp [B, mul_assoc]
          _ = (c * c) • S := by rw [hf, Matrix.smul_mul, Matrix.smul_mul, hf, smul_smul]
      have hle : (S * B * S).rank ≤ B.rank :=
        (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      rwa [he, rank_smul_real _ (mul_ne_zero hc hc), hr] at hle
  let Q := H p - P
  have hqt : Q.IsHermitian := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial, Q, transpose_sub, ht, hpt]
  have hqi : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, hh, hhp, hph, hpi]
    abel
  have hqr : Q.rank = 1 := by
    have htr := projection_trace hqt hqi
    have hptr : P.trace = (p - 2 : ℕ) :=
      (projection_trace (by simpa [IsHermitian] using hpt) hpi).trans (by rw [hpr])
    have hhtr : (H p).trace = (p : ℝ) - 1 := by
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      simp [H, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace,
        onesMat, hp']
    have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have : (Q.rank : ℝ) = 1 := by
      change (H p - P).trace = (Q.rank : ℝ) at htr
      rw [Matrix.trace_sub, hhtr, hptr, hcast] at htr
      linarith
    exact_mod_cast this
  obtain ⟨v, hv, hqv⟩ := projection_rank_one hqt hqi hqr
  have hqo : Q *ᵥ ones p = 0 := by
    simp [Q, P, B, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ho]
  have hvz : (∑ i, v i) = 0 := by
    rw [hqv] at hqo
    have hvec : (∑ i, v i) • v = 0 := by
      ext i
      have he := congrFun hqo i
      simpa [Matrix.mulVec, dotProduct, vecMulVec, ones, ← Finset.mul_sum, mul_comm] using he
    rcases smul_eq_zero.mp hvec with h | h
    · exact h
    · simp [h] at hv
  refine ⟨v, hvz, hv, ?_⟩
  have he : P = H p - vecMulVec v v := by rw [← hqv]; dsimp [Q]; abel
  rw [← he]
  simp [P, smul_smul, hc, B]


lemma center_entry {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (hs : Sᵀ = S)
    (i j : Fin p) :
    (H p * S * H p) i j = S i j - (p : ℝ)⁻¹ * (∑ k, S i k)
      - (p : ℝ)⁻¹ * (∑ k, S j k)
      + (p : ℝ)⁻¹ ^ 2 * (∑ k, ∑ l, S k l) := by
  have hsym : ∀ k l, S k l = S l k := fun k l =>
    (congrFun (congrFun hs l) k)
  simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, onesMat, of_apply, one_mul, mul_one]
  simp_rw [hsym _ j]
  rw [Finset.sum_comm]
  ring

lemma reconstruct_entries {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hs : Sᵀ = S) (hd : ∀ i, S i i = 1) (c : ℝ) (v : Fin p → ℝ)
    (he : H p * S * H p = c • (H p - vecMulVec v v)) :
    S = c • (1 - vecMulVec v v + (1 / 2 : ℝ) •
      (vecMulVec (fun i => v i ^ 2) (ones p) +
       vecMulVec (ones p) (fun i => v i ^ 2))) + (1 - c) • onesMat p := by
  ext i j
  have hij := center_entry S hs i j
  have hii := center_entry S hs i i
  have hjj := center_entry S hs j j
  rw [he] at hij hii hjj
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, H, onesMat,
    of_apply, Matrix.vecMulVec_apply, ones, mul_one, one_mul, Matrix.one_apply_eq, hd] at *
  nlinarith

lemma outer_action {p : ℕ} (u v w : Fin p → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma ones_action {p : ℕ} (v : Fin p → ℝ) :
    onesMat p *ᵥ v = (∑ i, v i) • ones p := by
  ext i
  simp [Matrix.mulVec, dotProduct, onesMat, ones]

lemma center_action {p : ℕ} (v : Fin p → ℝ) :
    H p *ᵥ v = v - ((p : ℝ)⁻¹ * ∑ i, v i) • ones p := by
  simp [H, Matrix.sub_mulVec, Matrix.smul_mulVec, ones_action, smul_smul]


lemma shape_actions {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (c : ℝ) (v : Fin p → ℝ) (hv0 : ∑ i, v i = 0) (hv2 : ∑ i, v i ^ 2 = 1)
    (he : S = c • (1 - vecMulVec v v + (1 / 2 : ℝ) •
      (vecMulVec (fun i => v i ^ 2) (ones p) +
       vecMulVec (ones p) (fun i => v i ^ 2))) + (1 - c) • onesMat p) :
    S *ᵥ v = (c / 2 * ∑ i, v i ^ 3) • ones p ∧
    S *ᵥ ones p = (c * p / 2) • (fun i => v i ^ 2) +
      ((p : ℝ) * (1 - c) + 3 * c / 2) • ones p := by
  have h1 : ones p ⬝ᵥ v = 0 := by simpa [dotProduct, ones] using hv0
  have h2 : v ⬝ᵥ v = 1 := by simpa [dotProduct, pow_two] using hv2
  have h3 : (fun i => v i ^ 2) ⬝ᵥ v = ∑ i, v i ^ 3 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h4 : v ⬝ᵥ ones p = 0 := by rw [dotProduct_comm]; exact h1
  have h5 : (fun i => v i ^ 2) ⬝ᵥ ones p = 1 := by simpa [dotProduct, ones] using hv2
  have h6 : ones p ⬝ᵥ ones p = (p : ℝ) := by simp [dotProduct, ones]
  constructor <;> rw [he] <;>
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, outer_action, ones_action, h1, h2, h3, h4, h5, h6, hv0,
      zero_smul, one_smul, sub_self, zero_add, add_zero, smul_zero]
  · simp only [smul_smul]
    congr 1
    ring
  · ext i
    simp [ones, Pi.add_apply, Pi.smul_apply]
    ring

lemma shape_cubic {p : ℕ} (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ)
    {c : ℝ} (hc : c ≠ 0) (hf : S * H p * S = c • S) (v : Fin p → ℝ)
    (hv : S *ᵥ v = (c / 2 * ∑ i, v i ^ 3) • ones p) : ∑ i, v i ^ 3 = 0 := by
  have ho := (center_props (Nat.ne_of_gt hp)).2.2
  have he := congrArg (fun M => M *ᵥ v) hf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
    ho, smul_zero, Matrix.mulVec_zero, Matrix.smul_mulVec, hv, smul_smul] at he
  have hi := congrFun he (⟨0, hp⟩ : Fin p)
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one] at hi
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hc)).resolve_left
    (div_ne_zero hc (by norm_num))

lemma shape_scalar {p : ℕ} (hp : 0 < p) (S : Matrix (Fin p) (Fin p) ℝ)
    (hs : Sᵀ = S) {c : ℝ} (hc : c ≠ 0) (hf : S * H p * S = c • S)
    (v : Fin p → ℝ) (hv2 : ∑ i, v i ^ 2 = 1)
    (hb : S *ᵥ ones p = (c * p / 2) • (fun i => v i ^ 2) +
      ((p : ℝ) * (1 - c) + 3 * c / 2) • ones p) :
    c * (4 * p + p * μ4 v - 9) = 4 * p := by
  let a : Fin p → ℝ := fun i => v i ^ 2
  let d : ℝ := (p : ℝ) * (1 - c) + 3 * c / 2
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have haa : a ⬝ᵥ a = μ4 v := by
    unfold dotProduct μ4 a
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hao : a ⬝ᵥ ones p = 1 := by simpa [a, dotProduct, ones] using hv2
  have hoa : ones p ⬝ᵥ a = 1 := by rw [dotProduct_comm]; exact hao
  have hoo : ones p ⬝ᵥ ones p = (p : ℝ) := by simp [dotProduct, ones]
  have hha : H p *ᵥ a = a - (p : ℝ)⁻¹ • ones p := by
    rw [center_action]
    simp only [a, hv2, mul_one]
  have ho := (center_props (Nat.ne_of_gt hp)).2.2
  have hhb : H p *ᵥ (S *ᵥ ones p) = (c * p / 2) • a - (c / 2) • ones p := by
    rw [hb, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ho, smul_zero,
      add_zero, hha, smul_sub, smul_smul]
    congr 2
    field_simp
  have he : (S *ᵥ ones p) ⬝ᵥ (H p *ᵥ (S *ᵥ ones p)) =
      c * (ones p ⬝ᵥ (S *ᵥ ones p)) := by
    calc
      _ = ones p ⬝ᵥ (S * H p * S) *ᵥ ones p := by
        simp only [← Matrix.mulVec_mulVec]
        conv_rhs => rw [dotProduct_mulVec, ← mulVec_transpose, hs]
      _ = _ := by rw [hf, Matrix.smul_mulVec, dotProduct_smul]; rfl
  rw [hhb, hb] at he
  change ((c * p / 2) • a + d • ones p) ⬝ᵥ
      ((c * p / 2) • a - (c / 2) • ones p) =
      c * (ones p ⬝ᵥ ((c * p / 2) • a + d • ones p)) at he
  simp only [add_dotProduct, dotProduct_sub, dotProduct_add, smul_dotProduct,
    dotProduct_smul, haa, hao, hoa, hoo, smul_eq_mul, mul_one] at he
  dsimp [d] at he
  have hx : c * (c * (4 * p + p * μ4 v - 9) - 4 * p) * p = 0 := by
    nlinarith [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hp')).resolve_left hc)

theorem solution :
    ∀ {p : ℕ} (hp : 3 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ) (hS : S ∈ FixedPointSet p) (hrank : S.rank = p - 2) (heq : EqualRowLengths S), ∃ v, Admissible v ∧ S = R v := by
  intro p hp S hS hrank heq
  classical
  have hp0 : 0 < p := by omega
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp0)
  have hs : Sᵀ = S := by simpa using hS.1.1.isHermitian.eq
  obtain ⟨c, hc, hf⟩ := fixed_scale hp0 S hS heq
  obtain ⟨v, hv0, hv2, hv⟩ := centered_vector hp S hs hrank hc hf
  have hshape := reconstruct_entries S hs hS.1.2.1 c v hv
  obtain ⟨hSv, hSo⟩ := shape_actions S c v hv0 hv2 hshape
  have hv3 := shape_cubic hp0 S hc hf v hSv
  have hscalar := shape_scalar hp0 S hs hc hf v hv2 hSo
  have hden : 4 * (p : ℝ) + p * μ4 v - 9 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hscalar
    exact hp' (by linarith)
  have ha : c = α v := by
    unfold α
    exact (eq_div_iff hden).2 hscalar
  have hk : c * (μ4 v / 4 - 9 / (4 * p)) = 1 - c := by
    field_simp
    nlinarith only [hscalar]
  refine ⟨v, ⟨hv0, hv2, hv3⟩, ?_⟩
  rw [R, ← ha, smul_add, smul_smul, hk]
  exact hshape

end FixedPoints.Proofs.CorankTwo.exists_of_fixed
