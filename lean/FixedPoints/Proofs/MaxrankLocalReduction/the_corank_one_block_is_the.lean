import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.CorankOneLocal.the_0_t_n_case_a
import FixedPoints.Cards.Core.G_diag_gt
import FixedPoints.Cards.Core.deficit_formula
open Matrix
open FixedPoints.MaxrankLocalReduction
namespace FixedPoints.Proofs.MaxrankLocalReduction.the_corank_one_block_is_the

open FixedPoints

lemma mean_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsOrthProj P) :
    Group.mean P ≤ (n : ℝ) := by
  have he : (P *ᵥ ones n) ⬝ᵥ (P *ᵥ ones n) = ones n ⬝ᵥ (P *ᵥ ones n) := by
    calc
      _ = ones n ⬝ᵥ (P *ᵥ (P *ᵥ ones n)) := by
        symm
        calc
          _ = (ones n ᵥ* P) ⬝ᵥ (P *ᵥ ones n) := dotProduct_mulVec _ _ _
          _ = _ := by rw [← hP.2, vecMul_transpose, hP.2]
      _ = _ := by rw [mulVec_mulVec, hP.1]
  have hh : 0 ≤ (ones n - P *ᵥ ones n) ⬝ᵥ (ones n - P *ᵥ ones n) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ ones n),
    he] at hh
  have ho : ones n ⬝ᵥ ones n = (n : ℝ) := by simp [ones, dotProduct]
  rw [ho] at hh
  dsimp [Group.mean]
  linarith

lemma local_mean {p : ℕ} (D : Group.Data p) (hD : D.Valid) (a : Fin D.s) :
    Group.mean (D.localP a) = Group.mean (D.P a) :=
  Group.mean_submatrix (D.coords a) (D.coords a).injective (D.P a)
    (D.supp_range (hD.1 a).2.1)

lemma size_sum {p : ℕ} (D : Group.Data p) : ∑ a, (D.size a : ℝ) = p := by
  classical
  have hn : ∑ a, D.size a = p := by
    simp only [Group.Data.size, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  exact_mod_cast hn

lemma core_sum {p : ℕ} (D : Group.Data p) :
    ∑ i, D.coreT i = ∑ a, Group.mean (D.P a) := by
  classical
  have h : ∑ i, D.coreT i = ∑ a ∈ D.J, Group.mean (D.P a) := by
    calc
      _ = ∑ a : D.J, Group.mean (D.P a) :=
        Equiv.sum_comp (D.J.orderIsoOfFin rfl).toEquiv _
      _ = _ := by
        rw [← Finset.sum_attach D.J]
        rfl
  rw [h]
  apply Finset.sum_subset (Finset.subset_univ _) 
  intro a _ ha
  exact (D.not_mem_J_iff a).mp ha


lemma core_inv_diag {m p : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    (hs : ∑ i, t i < (p : ℝ)) (i : Fin m) :
    (Core.K0 p t)⁻¹ i i = 1 + t i / ((p : ℝ) - ∑ j, t j) := by
  have hp : (0 : ℝ) < p := lt_of_le_of_lt (Finset.sum_nonneg fun j _ => (ht j).le) hs
  have hd : (p : ℝ) - ∑ j, t j ≠ 0 := ne_of_gt (sub_pos.mpr hs)
  have hq : Core.q t ⬝ᵥ Core.q t = ∑ j, t j := by
    simp only [dotProduct, Core.q, ← pow_two, Real.sq_sqrt (ht _).le]
  have hinv : (Core.K0 p t)⁻¹ =
      1 + ((p : ℝ) - ∑ j, t j)⁻¹ • vecMulVec (Core.q t) (Core.q t) := by
    apply Matrix.inv_eq_left_inv
    simp only [Core.K0, Core.K, add_mul, mul_sub, one_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, vecMulVec_mul_vecMulVec,
      hq, vecMulVec_smul]
    ext j k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [hinv]
  simp only [Matrix.add_apply, one_apply_eq, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    Core.q, ← pow_two]
  rw [Real.sq_sqrt (ht i).le]
  simp [div_eq_mul_inv, mul_comm]

lemma core_conditions {p : ℕ} (D : Group.Data p) (hD : D.Valid) :
    (∀ i, 0 < D.coreT i) ∧ (∑ i, D.coreT i) < (p : ℝ) ∧
      (∀ i, 0 < D.coreAlpha i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hh := D.J.orderEmbOfFin_mem rfl i
    exact (Finset.mem_filter.mp hh).2
  · rw [core_sum]
    exact hD.2.2
  · intro i
    exact sq_pos_of_pos (hD.2.1 _)

lemma deficit_size {p : ℕ} (D : Group.Data p) (hD : D.Valid) (a : Fin D.s) :
    (D.size a : ℝ) - Group.mean (D.localP a) ≤ (p : ℝ) - ∑ i, D.coreT i := by
  have hn (b : Fin D.s) : 0 ≤ (D.size b : ℝ) - Group.mean (D.P b) := by
    rw [← local_mean D hD b]
    exact sub_nonneg.mpr (mean_le _ (D.isOrthProj_localP (hD.1 b).2.1 (hD.1 b).1))
  have hh := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => hn b)
    (Finset.mem_univ a)
  rw [Finset.sum_sub_distrib, size_sum, ← core_sum, ← local_mean D hD a] at hh
  exact hh

lemma local_core_bounds {p : ℕ} (D : Group.Data p) (hD : D.Valid) (a : Fin D.s)
    (ha : a ∈ D.J) :
    D.d a ^ 2 < D.Gfull a a ∧
    D.Gfull a a ≤ D.d a ^ 2 *
      (1 + Group.mean (D.localP a) / ((p : ℝ) - ∑ i, D.coreT i)) := by
  classical
  obtain ⟨ht, hs, hα⟩ := core_conditions D hD
  let i := (D.J.orderIsoOfFin rfl).symm ⟨a, ha⟩
  have hi : D.coreEmb i = a := by
    exact congrArg Subtype.val ((D.J.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)
  have hg := FixedPoints.Core.G_diag_gt D.coreT D.coreAlpha ht hs hα i
  have hb := FixedPoints.Core.deficit_formula D.coreT D.coreAlpha ht hs hα i
  have hu : Core.G (Core.K0 p D.coreT) D.coreAlpha i i ≤
      D.coreAlpha i * (1 + D.coreT i / ((p : ℝ) - ∑ j, D.coreT j)) := by
    rw [core_inv_diag D.coreT ht hs i] at hb
    linarith [hb.1, hb.2]
  have hgfull : D.Gfull a a = D.coreG i i := by
    simp [Group.Data.Gfull, ha, i]
  rw [hgfull, local_mean D hD]
  simpa only [Group.Data.coreAlpha, Group.Data.coreT, hi, Group.Data.coreG] using And.intro hg hu


open FixedPoints.Proofs.CorankOneLocal.the_0_t_n_case_a in
lemma balanced_projection {n : ℕ} (hn : 2 ≤ n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsOrthProj P)
    (hr : P.rank = n - 1) (ht : Group.mean P = 0) :
    P = 1 - (1 / (n : ℝ)) • onesMat n := by
  obtain ⟨u, hu, hPu⟩ := kernel_vector hn P hP hr
  have havg : (∑ i, ((P *ᵥ ones n) i) ^ 2) = 0 := by
    simpa only [Group.mean, dotProduct, pow_two] using ht
  have hs := projection_t_formula u hu P hPu 0 havg
  have hz (i : Fin n) : (P *ᵥ ones n) i = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg ((P *ᵥ ones n) j))).mp havg i
      (Finset.mem_univ i)
    exact eq_zero_of_pow_eq_zero hh
  have hi (i : Fin n) : (∑ j, u j) * u i = 1 := by
    have := projection_ones_formula u P hPu i
    rw [hz] at this
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hij (i j : Fin n) : u i * u j = 1 / (n : ℝ) := by
    apply (eq_div_iff hn0).mpr
    calc
      u i * u j * (n : ℝ) = ((∑ k, u k) * u i) * ((∑ k, u k) * u j) := by
        rw [show (n : ℝ) = (∑ k, u k) ^ 2 by linarith]
        ring
      _ = 1 := by rw [hi, hi]; ring
  rw [hPu]
  congr 1
  ext i j
  simp [vecMulVec_apply, hij, onesMat]

open FixedPoints.Proofs.CorankOneLocal.the_0_t_n_case_a in
lemma local_trace {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsOrthProj P) (hr : P.rank = n - 1) (g α t : ℝ) (ht : 0 < t)
    (havg : ∑ i, (P *ᵥ ones n) i ^ 2 = t)
    (hdiag : ∀ i, α * P i i + (g - α) * ((P *ᵥ ones n) i / Real.sqrt t) ^ 2 = 1) :
    g + ((n : ℝ) - 2) * α = n := by
  obtain ⟨u, hu, hPu⟩ := kernel_vector hn P hP hr
  have htr : ∑ i, P i i = (n : ℝ) - 1 := by
    simp only [hPu, Matrix.sub_apply, one_apply_eq, vecMulVec_apply, ← pow_two,
      Finset.sum_sub_distrib, hu]
    simp
  have hw : ∑ i, ((P *ᵥ ones n) i / Real.sqrt t) ^ 2 = 1 := by
    simp only [div_pow, Real.sq_sqrt ht.le, ← Finset.sum_div, havg,
      div_self (ne_of_gt ht)]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hdiag i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htr, hw, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  linarith

theorem solution :
    ∀ (p : ℕ) (hp : 1 ≤ p)
    (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R ∈ FixedPointSet p) (hrank : R.rank = p - 1)
    (D : Group.Data p) (hgroup : D.GroupedByRowLength R)
    (hsize : ∀ b : Fin D.s, 1 ≤ D.size b)
    (a : Fin D.s)
    (hcorank : (D.localP a).rank = D.size a - 1)
    (hunique : ∀ b : Fin D.s,
      (D.localP b).rank = D.size b - 1 → b = a)
    (ht : Group.mean (D.localP a) ≠ (D.size a : ℝ)),
    (Group.mean (D.localP a) = 0 ∧
      D.localP a = 1 - (1 / (D.size a : ℝ)) • onesMat (D.size a)) ∨
    (0 < Group.mean (D.localP a) ∧
      Group.mean (D.localP a) < (D.size a : ℝ) ∧
      ∃ (m k : ℕ) (h : ℝ)
        (u : Fin (D.size a) → ℝ) (σ : Equiv.Perm (Fin (D.size a))),
        k < m ∧ 1 ≤ k ∧ m + k = D.size a ∧
        1 < h ∧ h < (m : ℝ) / (k : ℝ) ∧
        (∀ i : Fin (D.size a),
          u (σ i) = (if i.val < m then 1 else -h) /
            Real.sqrt ((m : ℝ) + (k : ℝ) * h ^ 2)) ∧
        D.localP a = 1 - vecMulVec u u) := by
  classical
  intro p hp R hR hrank D hgroup hsize a hcorank hunique htne
  have hD : D.Valid := hgroup.1.1
  have hP := D.isOrthProj_localP (hD.1 a).2.1 (hD.1 a).1
  have hn : 2 ≤ D.size a := by
    have hh := (hD.1 a).2.2
    rw [← D.rank_localP (hD.1 a).2.1, hcorank] at hh
    omega
  by_cases ht0 : Group.mean (D.localP a) = 0
  · exact Or.inl ⟨ht0, balanced_projection hn _ hP hcorank ht0⟩
  have htpos : 0 < Group.mean (D.localP a) :=
    lt_of_le_of_ne (Group.mean_nonneg _) (Ne.symm ht0)
  have htle := mean_le _ hP
  have htlt : Group.mean (D.localP a) < (D.size a : ℝ) :=
    lt_of_le_of_ne htle htne
  have ha : a ∈ D.J := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rwa [← local_mean D hD]
  obtain ⟨hgα, hgupper⟩ := local_core_bounds D hD a ha
  have hα : 0 < D.d a ^ 2 := sq_pos_of_pos (hD.2.1 a)
  have hB : 0 < (p : ℝ) - ∑ i, D.coreT i :=
    sub_pos.mpr (core_conditions D hD).2.1
  have hscatter : (D.size a : ℝ) * (D.Gfull a a - D.d a ^ 2) ≤
      D.Gfull a a * Group.mean (D.localP a) := by
    have hmul := mul_le_mul_of_nonneg_right hgupper hB.le
    have he : (1 + Group.mean (D.localP a) / ((p : ℝ) - ∑ i, D.coreT i)) *
        ((p : ℝ) - ∑ i, D.coreT i) =
        ((p : ℝ) - ∑ i, D.coreT i) + Group.mean (D.localP a) := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hB)]
    rw [mul_assoc, he] at hmul
    have hh := mul_le_mul_of_nonneg_left (deficit_size D hD a) (sub_pos.mpr hgα).le
    nlinarith
  have havg : (∑ i, ((D.localP a *ᵥ ones (D.size a)) i) ^ 2) =
      Group.mean (D.localP a) := by
    simp only [Group.mean, dotProduct, pow_two]
  have hdiag : ∀ i, D.d a ^ 2 * D.localP a i i + (D.Gfull a a - D.d a ^ 2) *
      ((D.localP a *ᵥ ones (D.size a)) i / Real.sqrt (Group.mean (D.localP a))) ^ 2 = 1 := by
    have hh := ((D.localOK_iff_local (fun b => (hD.1 b).2.1)).mp hgroup.1.2.2 a).2 ha
    intro i
    have hhi := hh i
    have hw : Group.dir (D.localP a) i =
        (D.localP a *ᵥ ones (D.size a)) i / Real.sqrt (Group.mean (D.localP a)) := by
      simp [Group.dir, div_eq_mul_inv, mul_comm]
    rw [hw] at hhi
    nlinarith only [hhi]
  have htrace := local_trace hn _ hP hcorank _ _ _ htpos havg hdiag
  obtain ⟨m, k, h, J, u, σ, hkm, hk, hmk, hh, hhmk, hu, hPu, _⟩ :=
    FixedPoints.CorankOneLocal.the_0_t_n_case_a (D.size a) (D.Gfull a a) (D.d a ^ 2)
      (Group.mean (D.localP a)) (D.localP a) hn hgα hα htrace htpos htle hscatter
      hP hcorank havg hdiag htlt
  refine Or.inr ⟨htpos, htlt, m, k, h, u, σ, hkm, hk, hmk, hh, hhmk, ?_, hPu⟩
  intro i
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hu i

end FixedPoints.Proofs.MaxrankLocalReduction.the_corank_one_block_is_the
