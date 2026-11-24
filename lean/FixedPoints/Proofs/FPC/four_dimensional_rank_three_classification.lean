import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.EqualLength.correspondence
import FixedPoints.Cards.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.Normal.every_fixed_point_has_the_normal
import FixedPoints.Cards.MaxrankLocalReduction.a_maximal_rank_fixed_point_has
import FixedPoints.Cards.MaxrankLocalReduction.the_corank_one_block_s_average
import FixedPoints.Cards.MaxrankLocalReduction.the_corank_one_block_is_the
open Matrix
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.four_dimensional_rank_three_classification

lemma rank_three_ne_ones (R : Matrix (Fin 4) (Fin 4) ℝ) (hr : R.rank = 3) :
    R ≠ onesMat 4 := by
  intro h
  have hb := Matrix.rank_vecMulVec_le (ones 4) (ones 4)
  have he : onesMat 4 = vecMulVec (ones 4) (ones 4) := by
    ext i j
    simp [onesMat, ones, Matrix.vecMulVec_apply]
  rw [← he, ← h, hr] at hb
  norm_num at hb

lemma equal_lengths (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R ∈ FixedPointSet 4)
    (hr : R.rank = 3) (heq : EqualRowLengths R) : R = FPC.T := by
  obtain ⟨Q, hQ, _⟩ := (EqualLength.correspondence (by norm_num : 2 ≤ 4) 3
    (by norm_num) (by norm_num)).2 R hR hr heq
  have h := (FixedPoints.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields
    4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) R).mp ⟨Q, hQ⟩
  rw [h]
  ext i j
  simp [FPC.T, H, onesMat, Matrix.smul_apply, Matrix.sub_apply]
  ring

lemma tetrahedron_fixed :
    FPC.T ∈ FixedPointSet 4 ∧ FPC.T.rank = 3 ∧ EqualRowLengths FPC.T := by
  have hQ : EqualLength.Admissible (4 - 3) (0 : Matrix (Fin 4) (Fin 4) ℝ) := by
    simp [EqualLength.Admissible, IsOrthProj]
  have h := (EqualLength.correspondence (by norm_num : 2 ≤ 4) 3
    (by norm_num) (by norm_num)).1 0 hQ
  have he : EqualLength.R (4 - 3) (0 : Matrix (Fin 4) (Fin 4) ℝ) = FPC.T :=
    equal_lengths _ h.1 h.2.1 h.2.2
  rwa [he] at h

lemma H_submatrix_perm {p : ℕ} (π : Equiv.Perm (Fin p)) :
    (H p).submatrix π π = H p := by
  ext i j
  simp [H, Matrix.submatrix_apply, Matrix.one_apply, Matrix.sub_apply,
    onesMat, π.injective.eq_iff]

lemma centered_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    R.submatrix π π * H p * R.submatrix π π = (R * H p * R).submatrix π π := by
  conv_lhs => rw [← H_submatrix_perm π]
  simp only [Matrix.submatrix_mul_equiv]

lemma rowLen_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (i : Fin p) :
    rowLen (R.submatrix π π) i = rowLen R (π i) := by
  simp only [rowLen, rowLenSq, centered_submatrix_perm, Matrix.submatrix_apply]

lemma D_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) : D (R.submatrix π π) = (D R).submatrix π π := by
  simp [D, Matrix.submatrix_diagonal_equiv, rowLen_submatrix_perm, Function.comp_def]

lemma fixed_submatrix_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (hR : R ∈ FixedPointSet p) :
    R.submatrix π π ∈ FixedPointSet p := by
  refine ⟨⟨hR.1.1.submatrix π, fun i => hR.1.2.1 (π i), ?_⟩, ?_⟩
  · intro he
    apply hR.1.2.2
    ext i j
    have hij := congrFun (congrFun he (π.symm i)) (π.symm j)
    simpa [Matrix.submatrix, onesMat] using hij
  · rw [centered_submatrix_perm, D_submatrix_perm]
    simp only [Matrix.submatrix_mul_equiv, hR.2]

lemma U_posSemidef : FPC.U.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.U, Matrix.conjTranspose_apply]
  · intro x
    simp [FPC.U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2),
      sq_nonneg (x 1 - x 2), sq_nonneg (x 3)]

lemma V_posSemidef : FPC.V.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.V, Matrix.conjTranspose_apply]
  · intro x
    simp [FPC.V, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 + x 3),
      sq_nonneg (x 2), sq_nonneg (x 3)]

lemma U_centered : FPC.U * H 4 * FPC.U =
    !![3/2, -3/4, -3/4, 0; -3/4, 3/2, -3/4, 0;
      -3/4, -3/4, 3/2, 0; 0, 0, 0, 3/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [FPC.U, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ]

lemma V_centered : FPC.V * H 4 * FPC.V =
    !![2, -2, 0, 0; -2, 2, 0, 0; 0, 0, 2/3, 2/9; 0, 0, 2/9, 2/3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [FPC.V, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ]

lemma U_fixed : FPC.U ∈ FixedPointSet 4 := by
  have hs : (Real.sqrt 3 / Real.sqrt 2) ^ 2 = (3 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  refine ⟨⟨U_posSemidef, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [FPC.U]
  · intro he
    have h := congrFun (congrFun he 0) 1
    norm_num [FPC.U, onesMat] at h
  · ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, rowLen, rowLenSq, U_centered]
    fin_cases i <;> fin_cases j <;>
      norm_num [-Real.sqrt_div, FPC.U] <;>
      nlinarith [hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma V_fixed : FPC.V ∈ FixedPointSet 4 := by
  have hs : (Real.sqrt 2 / Real.sqrt 3) ^ 2 = (2 : ℝ) / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  refine ⟨⟨V_posSemidef, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [FPC.V]
  · intro he
    have h := congrFun (congrFun he 0) 1
    norm_num [FPC.V, onesMat] at h
  · ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, rowLen, rowLenSq, V_centered]
    fin_cases i <;> fin_cases j <;>
      norm_num [-Real.sqrt_div, FPC.V] <;>
      nlinarith [hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma U_rank : FPC.U.rank = 3 := by
  have hf : FPC.U =
      (!![1, 0, 0; 0, 1, 0; -1, -1, 0; 0, 0, 1] : Matrix (Fin 4) (Fin 3) ℝ) *
      (!![1, -1/2, -1/2, 0; -1/2, 1, -1/2, 0; 0, 0, 0, 1] : Matrix (Fin 3) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.U, Matrix.mul_apply, Fin.sum_univ_succ]
  apply le_antisymm
  · rw [hf]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · let e : Fin 3 → Fin 4 := ![0, 1, 3]
    have hd : (FPC.U.submatrix e e).det ≠ 0 := by
      norm_num [FPC.U, e, Matrix.det_fin_three, Matrix.submatrix]
    have hr := Matrix.rank_of_det_ne_zero hd
    have hl := Matrix.rank_submatrix_le FPC.U e e
    simpa [hr] using hl

lemma V_rank : FPC.V.rank = 3 := by
  have hf : FPC.V =
      (!![1, 0, 0; -1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 4) (Fin 3) ℝ) *
      (!![1, -1, 0, 0; 0, 0, 1, 1/3; 0, 0, 1/3, 1] : Matrix (Fin 3) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.V, Matrix.mul_apply, Fin.sum_univ_succ]
  apply le_antisymm
  · rw [hf]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · let e : Fin 3 → Fin 4 := ![0, 2, 3]
    have hd : (FPC.V.submatrix e e).det ≠ 0 := by
      norm_num [FPC.V, e, Matrix.det_fin_three, Matrix.submatrix]
    have hr := Matrix.rank_of_det_ne_zero hd
    have hl := Matrix.rank_submatrix_le FPC.V e e
    simpa [hr] using hl

lemma orbit_sufficiency (A R : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A ∈ FixedPointSet 4) (hr : A.rank = 3) (hR : R ∈ FPC.Orb A) :
    R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R.rank = 3 ∧
      (∀ i, 0 < rowLen R i) ∧ R * H 4 * R = D R * R * D R := by
  obtain ⟨π, rfl⟩ := hR
  have h := fixed_submatrix_perm A π hA
  exact ⟨h.1.1, h.1.2.1, (Matrix.rank_submatrix A π π).trans hr,
    FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) _ h.1, h.2⟩

lemma balanced_size (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hsame : ¬ EqualRowLengths R) (B : Group.Data 4) (hB : B.GroupedByRowLength R)
    (a : Fin B.s) (ha : (B.localP a).rank = B.size a - 1) :
    B.size a = 2 ∨ B.size a = 3 := by
  classical
  have hp : 1 ≤ (B.localP a).rank := by
    rw [B.rank_localP (hB.1.1.1 a).2.1]
    exact (hB.1.1.1 a).2.2
  have hle : B.size a ≤ 4 := by
    simpa [Group.Data.size] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 4))) (fun i => B.grp i = a)
  have hne : B.size a ≠ 4 := by
    intro he
    have hall : ∀ i, B.grp i = a := by
      have hset : (Finset.univ.filter fun i => B.grp i = a) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa [Group.Data.size] using he.ge)
      intro i
      have hm : i ∈ Finset.univ.filter fun i => B.grp i = a := by rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    exact hsame fun i j => (hB.2.2 a i (hall i)).trans (hB.2.2 a j (hall j)).symm
  omega

lemma balanced_entries (R : Matrix (Fin 4) (Fin 4) ℝ)
    (B : Group.Data 4) (hB : B.GroupedByRowLength R)
    (a : Fin B.s) (hn : 2 ≤ B.size a)
    (hbal : Group.mean (B.localP a) = 0)
    (hproj : B.localP a = 1 - (1 / (B.size a : ℝ)) • onesMat (B.size a)) :
    (∀ i j, B.grp i = a → B.grp j = a → i ≠ j →
      R i j = -1 / ((B.size a : ℝ) - 1)) ∧
    (∀ i j, B.grp i = a → B.grp j ≠ a → R i j = 0) := by
  classical
  have hm : Group.mean (B.P a) = 0 := by
    rwa [← FixedPoints.Proofs.MaxrankLocalReduction.the_corank_one_block_is_the.local_mean B hB.1.1 a]
  have hj : a ∉ B.J := (B.not_mem_J_iff a).mpr hm
  have hdir := Group.dir_of_mean_eq_zero hm
  have hlocal := ((B.localOK_iff_local (fun b => (hB.1.1.1 b).2.1)).mp hB.1.2.2 a).1 hj
  have hd : B.d a ^ 2 = (B.size a : ℝ) / ((B.size a : ℝ) - 1) := by
    have hi := hlocal ⟨0, by omega⟩
    rw [hproj] at hi
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, onesMat, Matrix.of_apply, smul_eq_mul] at hi
    have hn0 : (B.size a : ℝ) ≠ 0 := by positivity
    have hn1 : (B.size a : ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ B.size a := by exact_mod_cast hn
      linarith
    field_simp at hi ⊢
    nlinarith
  constructor
  · intro i j hi hj hij
    obtain ⟨x, rfl⟩ : i ∈ Set.range (B.coords a) := by rw [B.range_coords]; exact hi
    obtain ⟨y, rfl⟩ : j ∈ Set.range (B.coords a) := by rw [B.range_coords]; exact hj
    have hxy : x ≠ y := fun he => hij (congrArg (B.coords a) he)
    have he := B.R_apply_same hB.1.1 hi hj
    rw [hB.1.2.1] at he
    have hP := congrArg (fun M : Matrix (Fin (B.size a)) (Fin (B.size a)) ℝ => M x y) hproj
    simp only [Group.Data.localP, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply_ne hxy,
      Matrix.smul_apply, onesMat, Matrix.of_apply, smul_eq_mul, mul_one, zero_sub] at hP
    rw [hdir] at he
    simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero] at he
    rw [he, hP, hd]
    have hn0 : (B.size a : ℝ) ≠ 0 := by positivity
    field_simp
  · intro i j hi hj
    have he := B.R_apply_cross hB.1.1 (Ne.symm hj) hi rfl
    rw [hB.1.2.1, hdir] at he
    simpa using he

lemma balanced_block_perm (B : Group.Data 4) (a : Fin B.s) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i, B.grp (π i) = a ↔ i.val < B.size a := by
  classical
  have hle : B.size a ≤ 4 := by
    simpa [Group.Data.size] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 4))) (fun i => B.grp i = a)
  let f : Fin (B.size a) → Fin 4 := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have hf : Function.Injective f := by intro i j h; apply Fin.ext; simpa [f] using congrArg (fun x : Fin 4 => x.val) h
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f (B.coords a) hf (B.coords a).injective
  refine ⟨π, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    obtain ⟨x, hx⟩ : π i ∈ Set.range (B.coords a) := by rw [B.range_coords]; exact hi
    have he : f x = i := π.injective ((hπ x).trans hx)
    have hv := congrArg Fin.val he
    dsimp [f] at hv
    omega
  · intro hi
    let x : Fin (B.size a) := ⟨i.val, hi⟩
    have he : f x = i := Fin.ext rfl
    rw [← he, hπ]
    exact B.grp_coords a x

noncomputable def balanced_pair (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, c; 0, 0, c, 1]

lemma balanced_pair_rank_le (c : ℝ) (hc : c ^ 2 = 1) :
    (balanced_pair c).rank ≤ 2 := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; 0, c]
  have he : balanced_pair c = A * Aᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [balanced_pair, A, Matrix.mul_apply, Fin.sum_univ_two, pow_two] at * <;> nlinarith
  rw [he]
  exact (Matrix.rank_mul_le_left A Aᵀ).trans (Matrix.rank_le_width A)

lemma balanced_pair_parameter (c : ℝ)
    (hR : balanced_pair c ∈ FixedPointSet 4) (hr : (balanced_pair c).rank = 3) : c = 1 / 3 := by
  have hlen : rowLen (balanced_pair c) 3 = rowLen (balanced_pair c) 2 := by
    simp [rowLen, rowLenSq, balanced_pair, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    congr 1
    ring
  have hdiag := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 2) hR.2
  have hoff := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) hR.2
  simp only [D, diagonal_mul, mul_diagonal, hlen] at hdiag hoff
  norm_num [balanced_pair, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at hdiag hoff
  have hpoly : (c - 1) * (c + 1) * (3 * c - 1) = 0 := by
    nlinarith [congrArg (fun x : ℝ => c * x) hdiag]
  rcases mul_eq_zero.mp hpoly with h | h
  · have hc : c ^ 2 = 1 := by
      rcases mul_eq_zero.mp h with h | h <;> nlinarith
    have hb := balanced_pair_rank_le c hc
    omega
  · linarith

lemma balanced_case (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ FixedPointSet 4) (hr : R.rank = 3)
    (hsame : ¬ EqualRowLengths R) (B : Group.Data 4) (hB : B.GroupedByRowLength R)
    (a : Fin B.s) (ha : (B.localP a).rank = B.size a - 1)
    (hbal : Group.mean (B.localP a) = 0)
    (hproj : B.localP a = 1 - (1 / (B.size a : ℝ)) • onesMat (B.size a)) :
    R ∈ ({FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V) := by
  classical
  have hsize := balanced_size R hsame B hB a ha
  have hn : 2 ≤ B.size a := by omega
  obtain ⟨hoff, hzero⟩ := balanced_entries R B hB a hn hbal hproj
  obtain ⟨π, hπ⟩ := balanced_block_perm B a
  let S := R.submatrix π π
  have hS : S ∈ FixedPointSet 4 := fixed_submatrix_perm R π hR
  have hSr : S.rank = 3 := by simpa only [S, Matrix.rank_submatrix] using hr
  have hSd : ∀ i, S i i = 1 := hS.1.2.1
  have hSt : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.1.1.isHermitian.eq
  have hsym (i j) : S i j = S j i := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j i) hSt
  have ho (i j : Fin 4) (hi : i.val < B.size a) (hj : j.val < B.size a) (hne : i ≠ j) :
      S i j = -1 / ((B.size a : ℝ) - 1) :=
    hoff (π i) (π j) ((hπ i).mpr hi) ((hπ j).mpr hj) (fun h => hne (π.injective h))
  have hz (i j : Fin 4) (hi : i.val < B.size a) (hj : ¬ j.val < B.size a) : S i j = 0 :=
    hzero (π i) (π j) ((hπ i).mpr hi) (fun h => hj ((hπ j).mp h))
  have hz' (i j : Fin 4) (hi : ¬ i.val < B.size a) (hj : j.val < B.size a) : S i j = 0 :=
    (hsym i j).trans (hz j i hj hi)
  rcases hsize with hn | hn
  · have ho' (i j : Fin 4) (hi : i.val < 2) (hj : j.val < 2) (hne : i ≠ j) : S i j = -1 := by
      have hh := ho i j (by simpa [hn] using hi) (by simpa [hn] using hj) hne
      norm_num [hn] at hh ⊢
      exact hh
    have hz2 (i j : Fin 4) (hi : i.val < 2) (hj : ¬ j.val < 2) : S i j = 0 :=
      hz i j (by simpa [hn] using hi) (by simpa [hn] using hj)
    have hz2' (i j : Fin 4) (hi : ¬ i.val < 2) (hj : j.val < 2) : S i j = 0 :=
      hz' i j (by simpa [hn] using hi) (by simpa [hn] using hj)
    have he : S = balanced_pair (S 2 3) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [balanced_pair]
      all_goals first
      | exact hSd _
      | exact ho' _ _ (by decide) (by decide) (by decide)
      | exact hz2 _ _ (by decide) (by decide)
      | exact hz2' _ _ (by decide) (by decide)
      | exact hsym _ _
    have hc : S 2 3 = 1 / 3 := balanced_pair_parameter (S 2 3) (he ▸ hS) (he ▸ hSr)
    have heV : S = FPC.V := by rw [he, hc]; rfl
    apply Or.inr
    refine ⟨π.symm, ?_⟩
    ext i j
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (π.symm i) (π.symm j)) heV
    simpa [S] using hh
  · have ho' (i j : Fin 4) (hi : i.val < 3) (hj : j.val < 3) (hne : i ≠ j) : S i j = -(1 / 2) := by
      have hh := ho i j (by simpa [hn] using hi) (by simpa [hn] using hj) hne
      norm_num [hn] at hh ⊢
      exact hh
    have hz3 (i j : Fin 4) (hi : i.val < 3) (hj : ¬ j.val < 3) : S i j = 0 :=
      hz i j (by simpa [hn] using hi) (by simpa [hn] using hj)
    have hz3' (i j : Fin 4) (hi : ¬ i.val < 3) (hj : j.val < 3) : S i j = 0 :=
      hz' i j (by simpa [hn] using hi) (by simpa [hn] using hj)
    have heU : S = FPC.U := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [FPC.U]
      all_goals first
      | exact hSd _
      | exact ho' _ _ (by decide) (by decide) (by decide)
      | exact hz3 _ _ (by decide) (by decide)
      | exact hz3' _ _ (by decide) (by decide)
    apply Or.inl ∘ Or.inr
    refine ⟨π.symm, ?_⟩
    ext i j
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (π.symm i) (π.symm j)) heU
    simpa [S] using hh

noncomputable def excludedShape (t c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, t, t, c; t, 1, 2*t^2-1, t*c; t, 2*t^2-1, 1, t*c; c, t*c, t*c, 1]

def shapeE (t c : ℝ) : ℝ := 12*t^2+3*c^2-4*c*t-4*t-2*c-5

def shapeP (t c : ℝ) : ℝ :=
  12*c^4*t^2-12*c^4*t+9*c^4-16*c^3*t^3+8*c^3*t^2-16*c^3*t-12*c^3+
  16*c^2*t^4-32*c^2*t^3+64*c^2*t^2-24*c^2*t+30*c^2-
  16*c*t^3+8*c*t^2-16*c*t-12*c+4*t^2+4*t+1

lemma shape_scalar_excluded (t c : ℝ) (ht : 1/2 < t) (ht' : t < 1)
    (hc : c ≤ 1) (hE : shapeE t c = 0) (hP : shapeP t c = 0) : False := by
  have ht0 : 0 < t := by linarith
  have ht2 : t^2 < 1 := by nlinarith
  have ht3 : 0 < t^3 := pow_pos ht0 _
  have hK : 0 ≤ 4*t^2+4*t-1 := by nlinarith [sq_nonneg t]
  have hcK := mul_nonneg (sub_nonneg.mpr hc) hK
  have hQ : 0 < 12*t^3+2*t^2-4*t+13-c*(4*t^2+4*t-1) := by
    nlinarith
  have hident :
      3 * shapeP t c =
        (12*c^2*t^2-12*c^2*t+9*c^2-12*c*t-6*c-
          32*t^4+32*t^3+16*t^2-48*t+41) * shapeE t c +
        16*(t-1)^2*(2*t+1)*(12*t^3+2*t^2-4*t+13-c*(4*t^2+4*t-1)) := by
    dsimp [shapeP, shapeE]
    ring
  rw [hE, hP] at hident
  have hp : 0 < 16*(t-1)^2*(2*t+1)*
      (12*t^3+2*t^2-4*t+13-c*(4*t^2+4*t-1)) := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith)))
      (by linarith)) hQ
  nlinarith

lemma excludedShape_c_le_one (t c : ℝ) (hpos : (excludedShape t c).PosSemidef) :
    c ≤ 1 := by
  have h := hpos.dotProduct_mulVec_nonneg ![1, 0, 0, -1]
  norm_num [excludedShape, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
  linarith

lemma excludedShape_c_sq_ne_one (t c : ℝ) (hr : (excludedShape t c).rank = 3) :
    c^2 ≠ 1 := by
  intro hc
  let B : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 2*t, -1; c, 0]
  let C : Matrix (Fin 2) (Fin 4) ℝ := !![1, t, t, c; t, 1, 2*t^2-1, t*c]
  have hfac : excludedShape t c = B * C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [excludedShape, B, C, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      nlinarith [hc]
  have hrank := (Matrix.rank_mul_le_left B C).trans (Matrix.rank_le_width B)
  rw [← hfac, hr] at hrank
  norm_num at hrank

lemma excludedShape_00 (t c : ℝ) :
    (excludedShape t c * H 4 * excludedShape t c) 0 0 =
      (3*c^2-4*c*t-2*c+4*t^2-4*t+3)/4 := by
  norm_num [excludedShape, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct]
  ring

lemma excludedShape_11 (t c : ℝ) :
    (excludedShape t c * H 4 * excludedShape t c) 1 1 =
      (3*c^2*t^2-4*c*t^3-2*c*t^2+12*t^4-4*t^3-13*t^2+8)/4 := by
  norm_num [excludedShape, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct]
  ring

lemma excludedShape_03 (t c : ℝ) :
    (excludedShape t c * H 4 * excludedShape t c) 0 3 =
      (-2*c^2*t-c^2+4*c*t^2-4*c*t+6*c-2*t-1)/4 := by
  norm_num [excludedShape, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct]
  ring

lemma excludedShape_33 (t c : ℝ) :
    (excludedShape t c * H 4 * excludedShape t c) 3 3 =
      (4*c^2*t^2-4*c^2*t+3*c^2-4*c*t-2*c+3)/4 := by
  norm_num [excludedShape, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct]
  norm_num [Finset.filter_singleton]
  ring

lemma excludedShape_impossible (t c : ℝ) (ht : 1/2 < t) (ht' : t < 1)
    (hpos : (excludedShape t c).PosSemidef) (hr : (excludedShape t c).rank = 3)
    (hfix : excludedShape t c * H 4 * excludedShape t c =
      D (excludedShape t c) * excludedShape t c * D (excludedShape t c))
    (hlen : rowLen (excludedShape t c) 0 = rowLen (excludedShape t c) 1) : False := by
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hfix
  have h11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 1) hfix
  have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) hfix
  have h33 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 3 3) hfix
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at h00 h11 h03 h33
  rw [excludedShape_00] at h00
  rw [excludedShape_11] at h11
  rw [excludedShape_03] at h03
  rw [excludedShape_33] at h33
  rw [← hlen] at h11
  norm_num [excludedShape] at h00 h11 h03 h33
  have hprod : (t-1)*(t+1)*shapeE t c = 0 := by
    dsimp [shapeE]
    nlinarith [h00, h11]
  have hE : shapeE t c = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h | h <;> linarith
    · exact h
  have hcross : (c^2-1)*shapeP t c = 0 := by
    calc
      (c^2-1)*shapeP t c =
        -16 * (((-(2*c^2*t)-c^2+4*c*t^2-4*c*t+6*c-2*t-1)/4)^2 -
          c^2 * ((3*c^2-4*c*t-2*c+4*t^2-4*t+3)/4) *
          ((4*c^2*t^2-4*c^2*t+3*c^2-4*c*t-2*c+3)/4)) := by
            dsimp [shapeP]
            ring
      _ = 0 := by rw [h00, h03, h33]; ring
  have hP := (mul_eq_zero.mp hcross).resolve_left (sub_ne_zero.mpr (excludedShape_c_sq_ne_one t c hr))
  exact shape_scalar_excluded t c ht ht' (excludedShape_c_le_one t c hpos) hE hP

lemma projection_relabel (B : Group.Data 4) (a : Fin B.s)
    (hn : B.size a = 3) (h : ℝ) (hh : 1 < h ∧ h < 2)
    (u : Fin (B.size a) → ℝ) (σ : Equiv.Perm (Fin (B.size a)))
    (hu : ∀ i, u (σ i) = (if i.val < 2 then 1 else -h) / Real.sqrt (2 + h ^ 2))
    (hP : B.localP a = 1 - vecMulVec u u) :
    ∃ e : Fin 3 ≃ Fin (B.size a),
      (B.localP a).submatrix e e =
        1 - (1 / (2 + 4 * (h / 2) ^ 2)) •
          vecMulVec (![-2 * (h / 2), 1, 1] : Fin 3 → ℝ) ![-2 * (h / 2), 1, 1] := by
  let e : Fin 3 ≃ Fin (B.size a) :=
    (Equiv.swap (0 : Fin 3) 2).trans ((finCongr hn.symm).trans σ)
  refine ⟨e, ?_⟩
  have hs : 0 < Real.sqrt (2 + h ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (2 + h ^ 2) ^ 2 = 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 2 + 4 * (h / 2) ^ 2 = 2 + h ^ 2 := by ring
  rw [hP]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Matrix.one_apply, e, Equiv.trans_apply,
    Equiv.apply_eq_iff_eq, hu, hden]
  fin_cases i <;> fin_cases j <;>
    norm_num [Equiv.swap_apply_def, finCongr_apply] <;>
    field_simp <;> nlinarith [hsq]


lemma size_le_three (R : Matrix (Fin 4) (Fin 4) ℝ)
    (B : Group.Data 4) (hB : B.GroupedByRowLength R)
    (hsame : ¬ EqualRowLengths R) (a : Fin B.s) : B.size a ≤ 3 := by
  classical
  have hex : ∃ b : Fin B.s, b ≠ a := by
    by_contra! h
    apply hsame
    intro i j
    rw [hB.2.2 a i (h (B.grp i)), hB.2.2 a j (h (B.grp j))]
  obtain ⟨b, hb⟩ := hex
  have hs := FixedPoints.Proofs.MaxrankLocalReduction.a_maximal_rank_fixed_point_has.sum_size B
  have hsum := Finset.sum_le_sum_of_subset (f := B.size)
    (Finset.subset_univ ({a, b} : Finset (Fin B.s)))
  rw [Finset.sum_pair hb.symm, hs] at hsum
  have hbp := B.size_pos hB.1.1 b
  omega

noncomputable def smallP (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (1 / (2 + 4 * t ^ 2)) • vecMulVec ![-2*t, 1, 1] ![-2*t, 1, 1]

lemma smallP_dir (t : ℝ) :
    Group.dir (smallP t) 1 = t * Group.dir (smallP t) 0 ∧
    Group.dir (smallP t) 2 = t * Group.dir (smallP t) 0 := by
  have hd : (2 + 4*t^2) ≠ 0 := by positivity
  have hz : ∀ i : Fin 3, i ≠ 0 →
      (smallP t *ᵥ ones 3) i = t * (smallP t *ᵥ ones 3) 0 := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · simp [smallP, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        ones, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Matrix.one_apply]
      field_simp
      <;> ring
    · simp [smallP, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        ones, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Matrix.one_apply]
      field_simp
      <;> ring
  constructor
  · change _ * (smallP t *ᵥ ones 3) 1 = t * (_ * (smallP t *ᵥ ones 3) 0)
    rw [hz 1 (by decide)]
    ring
  · change _ * (smallP t *ᵥ ones 3) 2 = t * (_ * (smallP t *ᵥ ones 3) 0)
    rw [hz 2 (by decide)]
    ring

lemma block_shape (t α g : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hdiag : ∀ i, A i i = 1)
    (hA : ∀ i j, A i j = α * ((smallP t) i j -
      Group.dir (smallP t) i * Group.dir (smallP t) j) +
      g * (Group.dir (smallP t) i * Group.dir (smallP t) j)) :
    A = !![1, t, t; t, 1, 2*t^2-1; t, 2*t^2-1, 1] := by
  have hd : (2 + 4*t^2) ≠ 0 := by positivity
  have hp01 : smallP t 0 1 = t * smallP t 0 0 := by
    simp [smallP, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    field_simp
    <;> ring
  have hp11 : smallP t 1 1 = t^2 * smallP t 0 0 + 1/2 := by
    simp [smallP, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    field_simp
    <;> ring
  have hp12 : smallP t 1 2 = smallP t 1 1 - 1 := by
    simp [smallP, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  have hw := smallP_dir t
  have h0 := hA 0 0
  have h1 := hA 1 1
  rw [hdiag] at h0 h1
  rw [hw.1, hp11] at h1
  have hα : α = 2 * (1-t^2) := by
    nlinarith [congrArg (fun x : ℝ => t^2*x) h0]
  have h01 : A 0 1 = t := by
    rw [hA, hp01, hw.1]
    nlinarith [congrArg (fun x : ℝ => t*x) h0]
  have h12 : A 1 2 = 2*t^2-1 := by
    rw [hA, hp12, hw.1, hw.2, hp11]
    nlinarith [hα]
  have hs : ∀ i j, A i j = A j i := by
    intro i j
    rw [hA, hA]
    have hp : smallP t i j = smallP t j i := by
      fin_cases i <;> fin_cases j <;> simp [smallP]
    rw [hp, mul_comm (Group.dir (smallP t) i)]
  have h02 : A 0 2 = t := by
    rw [hA, hw.2]
    have hp02 : smallP t 0 2 = smallP t 0 1 := by simp [smallP]
    rw [hp02, hp01]
    nlinarith [congrArg (fun x : ℝ => t*x) h0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hdiag, h01, h02, h12, hs 1 0, hs 2 0, hs 2 1]
lemma local_projection_shape
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R ∈ FixedPointSet 4)
    (B : Group.Data 4) (hB : B.GroupedByRowLength R)
    (a : Fin B.s) (e : Fin 3 ≃ Fin (B.size a))
    (t : ℝ) (hP : (B.localP a).submatrix e e = smallP t) :
    ∃ π : Equiv.Perm (Fin 4),
      R.submatrix π π =
        !![1,t,t,R (π 0) (π 3);
           t,1,2*t^2-1,t*R (π 0) (π 3);
           t,2*t^2-1,1,t*R (π 0) (π 3);
           R (π 0) (π 3),t*R (π 0) (π 3),t*R (π 0) (π 3),1] ∧
      rowLen R (π 0) = rowLen R (π 1) ∧ rowLen R (π 0) = rowLen R (π 2) := by
  classical
  have he : Function.Injective (fun i : Fin 3 => B.coords a (e i)) :=
    (B.coords a).injective.comp e.injective
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castSucc : Fin 3 → Fin 4) (fun i => B.coords a (e i)) (Fin.castSucc_injective 3) he
  have hg (i : Fin 3) : B.grp (π i.castSucc) = a := by rw [hπ]; exact B.grp_coords a _
  have hlast : B.grp (π 3) ≠ a := by
    intro hh
    obtain ⟨x, hx⟩ : π 3 ∈ Set.range (B.coords a) := by rw [B.range_coords]; exact hh
    obtain ⟨i, rfl⟩ := e.surjective x
    have hi : i.castSucc = (3 : Fin 4) := π.injective ((hπ i).trans hx)
    have hv := congrArg Fin.val hi
    have hi3 := i.isLt
    change i.val = 3 at hv
    omega
  have hd (i : Fin 3) : Group.dir (B.P a) (π i.castSucc) = Group.dir (smallP t) i := by
    rw [hπ]
    have hd₁ := Group.dir_submatrix (B.coords a) (B.coords a).injective (B.P a)
      (B.supp_range (hB.1.1.1 a).2.1) (e i)
    have hd₂ := Group.dir_submatrix e e.injective (B.localP a)
      (fun i j _ => ⟨e.surjective i, e.surjective j⟩) i
    rw [hP] at hd₂
    exact hd₁.symm.trans hd₂.symm
  have hp (i j : Fin 3) : B.P a (π i.castSucc) (π j.castSucc) = smallP t i j := by
    rw [hπ, hπ]
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hP
  have hblock : R.submatrix (fun i : Fin 3 => π i.castSucc) (fun i : Fin 3 => π i.castSucc) =
      !![1,t,t; t,1,2*t^2-1; t,2*t^2-1,1] := by
    apply block_shape t (B.d a ^ 2) (B.Gfull a a)
    · intro i; exact hR.1.2.1 _
    · intro i j
      have hf := B.R_apply_same hB.1.1 (hg i) (hg j)
      rw [hB.1.2.1, hp, hd, hd] at hf
      exact hf
  have hsmall (i j : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hblock
  have hc (i : Fin 3) : R (π i.castSucc) (π 3) =
      B.Gfull a (B.grp (π 3)) *
        (Group.dir (smallP t) i * Group.dir (B.P (B.grp (π 3))) (π 3)) := by
    have hf := B.R_apply_cross hB.1.1 (Ne.symm hlast) (hg i) rfl
    rwa [hB.1.2.1, hd] at hf
  have hc1 : R (π 1) (π 3) = t * R (π 0) (π 3) := by
    have h0 := hc 0
    have h1 := hc 1
    rw [(smallP_dir t).1] at h1
    change R (π 0) (π 3) = _ at h0
    change R (π 1) (π 3) = _ at h1
    rw [h0, h1]
    ring
  have hc2 : R (π 2) (π 3) = t * R (π 0) (π 3) := by
    have h0 := hc 0
    have h2 := hc 2
    rw [(smallP_dir t).2] at h2
    change R (π 0) (π 3) = _ at h0
    change R (π 2) (π 3) = _ at h2
    rw [h0, h2]
    ring
  have hsymm (i j : Fin 4) : R i j = R j i := by
    have hs := congrFun (congrFun hR.1.1.1 i) j
    simpa [Matrix.conjTranspose_apply] using hs.symm
  have hs01 : R (π 0) (π 1) = t := by simpa using hsmall 0 1
  have hs02 : R (π 0) (π 2) = t := by simpa using hsmall 0 2
  have hs12 : R (π 1) (π 2) = 2*t^2-1 := by simpa using hsmall 1 2
  refine ⟨π, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, hc1, hc2, hs01, hs02, hs12,
        hsymm (π 1) (π 0), hsymm (π 2) (π 0), hsymm (π 2) (π 1),
        hsymm (π 3) (π 0), hsymm (π 3) (π 1), hsymm (π 3) (π 2), hR.1.2.1]
  · exact (hB.2.2 a _ (hg 0)).trans (hB.2.2 a _ (hg 1)).symm
  · exact (hB.2.2 a _ (hg 0)).trans (hB.2.2 a _ (hg 2)).symm

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
  (R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R.rank = 3 ∧
    (∀ i, 0 < rowLen R i) ∧ R * H 4 * R = D R * R * D R) ↔
  R ∈ ({FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V) := by
  intro R
  constructor
  · rintro ⟨hpos, hdiag, hr, hlen, heq⟩
    have hR : R ∈ FixedPointSet 4 :=
      ⟨⟨hpos, hdiag, rank_three_ne_ones R hr⟩, heq⟩
    by_cases hsame : EqualRowLengths R
    · simp [equal_lengths R hR hr hsame]
    · obtain ⟨B, hB, hBr⟩ := FixedPoints.Normal.every_fixed_point_has_the_normal hR
      obtain ⟨a, ha, huniq, hfull⟩ :=
        FixedPoints.MaxrankLocalReduction.a_maximal_rank_fixed_point_has
          (by norm_num : 1 ≤ 4) hR hr B hB (B.size_pos hB.1.1)
      have hmean := FixedPoints.MaxrankLocalReduction.the_corank_one_block_s_average
        (by norm_num : 1 ≤ 4) hR hr B hB a (B.size_pos hB.1.1 a) ha
      have hshape := FixedPoints.MaxrankLocalReduction.the_corank_one_block_is_the
        4 (by norm_num) R hR hr B hB (B.size_pos hB.1.1) a ha huniq hmean
      rcases hshape with ⟨hbal, hproj⟩ | ⟨hu, ht, m, k, h, u, σ,
        hkm, hk, hmk, hh, hhmk, he, hproj⟩
      · exact balanced_case R hR hr hsame B hB a ha hbal hproj
      · have hsize := balanced_size R hsame B hB a ha
        have hm : m = 2 := by omega
        have hk1 : k = 1 := by omega
        have hn : B.size a = 3 := by omega
        subst m
        subst k
        have hh2 : h < 2 := by simpa using hhmk
        obtain ⟨e, hp⟩ := projection_relabel B a hn h ⟨hh, hh2⟩ u σ
          (by simpa using he) hproj
        obtain ⟨π, hπ, hl01, hl02⟩ := local_projection_shape R hR B hB a e (h/2) hp
        let c := R (π 0) (π 3)
        have hs : R.submatrix π π = excludedShape (h/2) c := hπ
        have hf := fixed_submatrix_perm R π hR
        have hr' : (R.submatrix π π).rank = 3 := (Matrix.rank_submatrix R π π).trans hr
        rw [hs] at hf hr'
        have hlen' : rowLen (excludedShape (h/2) c) 0 = rowLen (excludedShape (h/2) c) 1 := by
          rw [← hs, rowLen_submatrix_perm, rowLen_submatrix_perm]
          exact hl01
        exact (excludedShape_impossible (h/2) c (by linarith) (by linarith)
          hf.1.1 hr' hf.2 hlen').elim
  · intro h
    rcases h with (h | h) | h
    · have he : R = FPC.T := h
      subst R
      exact ⟨tetrahedron_fixed.1.1.1, tetrahedron_fixed.1.1.2.1,
        tetrahedron_fixed.2.1,
        FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) _
          tetrahedron_fixed.1.1, tetrahedron_fixed.1.2⟩
    · exact orbit_sufficiency FPC.U R U_fixed U_rank h
    · exact orbit_sufficiency FPC.V R V_fixed V_rank h

end FixedPoints.Proofs.FPC.four_dimensional_rank_three_classification
