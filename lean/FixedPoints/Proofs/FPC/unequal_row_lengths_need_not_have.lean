import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
open Matrix
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.unequal_row_lengths_need_not_have

noncomputable def aSq (c : ℝ) : ℝ := (3 - 2 * c + 11 * c ^ 2) / 4
noncomputable def bSq (c : ℝ) : ℝ := (11 - 2 * c + 3 * c ^ 2) / 4
noncomputable def cross (c : ℝ) : ℝ := (14 * c - 1 - c ^ 2) / 4
noncomputable def gramRows (c : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![1, 0], ![c, Real.sqrt (1 - c ^ 2)],
    ![c, Real.sqrt (1 - c ^ 2)], -![c, Real.sqrt (1 - c ^ 2)]]

lemma centered (c : ℝ) :
    W c * H 4 * W c =
      !![aSq c, cross c, cross c, -cross c;
         cross c, bSq c, bSq c, -bSq c;
         cross c, bSq c, bSq c, -bSq c;
         -cross c, -bSq c, -bSq c, bSq c] := by
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [W, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, aSq, bSq, cross] <;>
    norm_num [Finset.filter_singleton] <;> ring

lemma lengths (c : ℝ) :
    rowLen (W c) = ![Real.sqrt (aSq c), Real.sqrt (bSq c),
      Real.sqrt (bSq c), Real.sqrt (bSq c)] := by
  ext i
  fin_cases i <;> simp [rowLen, rowLenSq, centered]

lemma gram_eq (c : ℝ) (hc : 0 ≤ 1 - c ^ 2) :
    gramRows c * (gramRows c)ᵀ = W c := by
  have hs := Real.sq_sqrt hc
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gramRows, W, Fin.sum_univ_succ] <;> nlinarith

lemma unit_rows (c : ℝ) (hc : 0 ≤ 1 - c ^ 2) :
    ∀ i, gramRows c i ⬝ᵥ gramRows c i = 1 := by
  intro i
  have hs := Real.sq_sqrt hc
  fin_cases i <;> simp [gramRows, dotProduct, Fin.sum_univ_succ] <;> nlinarith

lemma rank_two (c : ℝ) (hc : 0 < 1 - c ^ 2) : (W c).rank = 2 := by
  have hupper : (W c).rank ≤ 2 := by
    rw [← gram_eq c hc.le]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  let e : Fin 2 → Fin 4 := ![0, 1]
  have hminor : ((W c).submatrix e e).det ≠ 0 := by
    simpa [Matrix.det_fin_two, Matrix.submatrix, e, W, pow_two] using ne_of_gt hc
  have hlower := Matrix.rank_submatrix_le (W c) e e
  rw [Matrix.rank_of_det_ne_zero hminor] at hlower
  simpa using Nat.le_antisymm hupper hlower

lemma scalar_facts (c : ℝ) (hlo : 121 / 1000 < c) (hhi : c < 122 / 1000)
    (hpoly : 33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0) :
    0 < c ∧ 0 < 1 - c ^ 2 ∧ 0 < aSq c ∧ 0 < bSq c ∧
      Real.sqrt (aSq c) * Real.sqrt (bSq c) * c = cross c := by
  have hc : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hcsq : 0 < 1 - c ^ 2 := by nlinarith
  have ha : 0 < aSq c := by dsimp [aSq]; nlinarith [sq_nonneg c]
  have hb : 0 < bSq c := by dsimp [bSq]; nlinarith [sq_nonneg c]
  have hn : 0 < cross c := by dsimp [cross]; nlinarith
  have hfactor : aSq c * bSq c * c ^ 2 - cross c ^ 2 =
      (c ^ 2 - 1) * (33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1) / 16 := by
    dsimp [aSq, bSq, cross]
    ring
  rw [hpoly] at hfactor
  have hsqa := Real.sq_sqrt ha.le
  have hsqb := Real.sq_sqrt hb.le
  have heq : (Real.sqrt (aSq c) * Real.sqrt (bSq c) * c) ^ 2 = cross c ^ 2 := by
    rw [mul_pow, mul_pow, hsqa, hsqb]
    nlinarith [hfactor]
  have hpos : 0 < Real.sqrt (aSq c) * Real.sqrt (bSq c) * c :=
    mul_pos (mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)) hc
  exact ⟨hc, hcsq, ha, hb, by nlinarith⟩

lemma fixed_matrix (c : ℝ) (hlo : 121 / 1000 < c) (hhi : c < 122 / 1000)
    (hpoly : 33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0) :
    W c ∈ FixedPointSet 4 := by
  obtain ⟨hc, hcsq, ha, hb, hab⟩ := scalar_facts c hlo hhi hpoly
  have hgram := gram_eq c hcsq.le
  have hpsd : (W c).PosSemidef := by
    rw [← hgram]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (gramRows c)
  have hdiag : ∀ i, W c i i = 1 := by
    intro i
    fin_cases i <;> norm_num [W]
  have hne : W c ≠ onesMat 4 := by
    intro heq
    have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 3) heq
    norm_num [W, onesMat] at hentry
  refine ⟨⟨hpsd, hdiag, hne⟩, ?_⟩
  have hsqa := Real.sq_sqrt ha.le
  have hsqb := Real.sq_sqrt hb.le
  rw [centered]
  ext i j
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, lengths]
  fin_cases i <;> fin_cases j <;> simp [W] <;> nlinarith

lemma pearson_of_fixed {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R ∈ FixedPointSet p) (hpos : ∀ i, 0 < rowLen R i) : pearson R = R := by
  ext i j
  simp only [pearson, hR.2, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  field_simp [(hpos i).ne', (hpos j).ne']


lemma first_span (a b : Fin 2 → ℝ) (d : Fin 4 → ℝ)
    (h01 : d 0 ≠ d 1) (h12 : d 1 = d 2) (h23 : d 2 = d 3) :
    Submodule.span ℝ {v | ∃ i : Fin 4, d i = d 0 ∧ v = (![a, b, b, -b] : Fin 4 → Fin 2 → ℝ) i} =
      Submodule.span ℝ ({a} : Set (Fin 2 → ℝ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, hi, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (by simp)
    · exact False.elim (h01 hi.symm)
    · exact False.elim (h01 (hi.symm.trans h12.symm))
    · exact False.elim (h01 (hi.symm.trans (h12.trans h23).symm))
  · apply Submodule.span_mono
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact ⟨0, rfl, rfl⟩

lemma second_span (a b : Fin 2 → ℝ) (d : Fin 4 → ℝ)
    (h01 : d 0 ≠ d 1) :
    Submodule.span ℝ {v | ∃ i : Fin 4, d i = d 1 ∧ v = (![a, b, b, -b] : Fin 4 → Fin 2 → ℝ) i} =
      Submodule.span ℝ ({b} : Set (Fin 2 → ℝ)) := by
  have hb : b ∈ Submodule.span ℝ ({b} : Set (Fin 2 → ℝ)) :=
    Submodule.subset_span (Set.mem_singleton b)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, hi, rfl⟩
    fin_cases i
    · exact False.elim (h01 hi)
    · exact hb
    · exact hb
    · exact Submodule.neg_mem _ hb
  · apply Submodule.span_mono
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact ⟨1, rfl, rfl⟩

theorem solution :
    ∀ (_hcStar : ∃! c : ℝ,
    (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
  (fun (c : ℝ) =>
    (fun (a b : Fin 2 → ℝ) =>
      (fun (X : Matrix (Fin 4) (Fin 2) ℝ) =>
        (fun (d : Fin 4 → ℝ) =>
          (121 / 1000 < c ∧ c < 122 / 1000) ∧
          33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 ∧
          FPC.W c ∈ FixedPointSet 4 ∧
          pearson (FPC.W c) = FPC.W c ∧
          (FPC.W c).rank = 2 ∧
          (∀ i, 0 < d i) ∧
          d 1 = d 2 ∧ d 2 = d 3 ∧
          d 1 ^ 2 - d 0 ^ 2 = 2 * (1 - c ^ 2) ∧
          0 < 2 * (1 - c ^ 2) ∧
          X * Xᵀ = FPC.W c ∧
          (∀ i, X i ⬝ᵥ X i = 1) ∧
          Submodule.span ℝ {v : Fin 2 → ℝ | ∃ i : Fin 4, d i = d 0 ∧ v = X i} =
            Submodule.span ℝ ({a} : Set (Fin 2 → ℝ)) ∧
          Submodule.span ℝ {v : Fin 2 → ℝ | ∃ i : Fin 4, d i = d 1 ∧ v = X i} =
            Submodule.span ℝ ({b} : Set (Fin 2 → ℝ)) ∧
          a ⬝ᵥ b = c ∧ 0 < c ∧
          (¬ ∀ u ∈ Submodule.span ℝ ({a} : Set (Fin 2 → ℝ)),
              ∀ v ∈ Submodule.span ℝ ({b} : Set (Fin 2 → ℝ)), u ⬝ᵥ v = 0) ∧
          ¬ (∀ (p r : ℕ), 2 ≤ p →
              ∀ R : Matrix (Fin p) (Fin p) ℝ, R ∈ FixedPointSet p →
              ∀ Y : Matrix (Fin p) (Fin r) ℝ, R = Y * Yᵀ →
                (∀ i, Y i ⬝ᵥ Y i = 1) →
              ∀ i j : Fin p, rowLen R i ≠ rowLen R j →
              ∀ u ∈ Submodule.span ℝ
                {v : Fin r → ℝ | ∃ k : Fin p, rowLen R k = rowLen R i ∧ v = Y k},
              ∀ v ∈ Submodule.span ℝ
                {w : Fin r → ℝ | ∃ k : Fin p, rowLen R k = rowLen R j ∧ w = Y k},
                u ⬝ᵥ v = 0))
          (rowLen (FPC.W c)))
        ![a, b, b, -b])
      ![1, 0] ![c, Real.sqrt (1 - c ^ 2)])
    FPC.cStar := by
  intro hcStar
  have hstar : (121 / 1000 < cStar ∧ cStar < 122 / 1000) ∧
      33 * cStar ^ 4 - 28 * cStar ^ 3 + 166 * cStar ^ 2 - 28 * cStar + 1 = 0 := by
    unfold cStar
    rw [dite_eq_left hcStar]
    exact Classical.choose_spec hcStar.exists
  generalize hcdef : cStar = c at hstar ⊢
  dsimp only
  obtain ⟨hc, hcsq, ha, hb, hab⟩ := scalar_facts c hstar.1.1 hstar.1.2 hstar.2
  have hfixed := fixed_matrix c hstar.1.1 hstar.1.2 hstar.2
  have hpos : ∀ i, 0 < rowLen (W c) i := by
    intro i
    fin_cases i <;> simp [lengths, Real.sqrt_pos, ha, hb]
  have h12 : rowLen (W c) 1 = rowLen (W c) 2 := by simp [lengths]
  have h23 : rowLen (W c) 2 = rowLen (W c) 3 := by simp [lengths]
  have hsq0 : rowLen (W c) 0 ^ 2 = aSq c := by
    simpa [lengths] using Real.sq_sqrt ha.le
  have hsq1 : rowLen (W c) 1 ^ 2 = bSq c := by
    simpa [lengths] using Real.sq_sqrt hb.le
  have hdiff : rowLen (W c) 1 ^ 2 - rowLen (W c) 0 ^ 2 = 2 * (1 - c ^ 2) := by
    rw [hsq0, hsq1]
    dsimp [aSq, bSq]
    ring
  have hdiffpos : 0 < 2 * (1 - c ^ 2) := by positivity
  have h01 : rowLen (W c) 0 ≠ rowLen (W c) 1 := by
    intro heq
    rw [heq] at hdiff
    linarith
  have hgram := gram_eq c hcsq.le
  have hunits := unit_rows c hcsq.le
  have hsp0 := first_span ![1, 0] ![c, Real.sqrt (1 - c ^ 2)]
    (rowLen (W c)) h01 h12 h23
  have hsp1 := second_span ![1, 0] ![c, Real.sqrt (1 - c ^ 2)]
    (rowLen (W c)) h01
  have hdot : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![c, Real.sqrt (1 - c ^ 2)] = c := by
    simp [dotProduct, Fin.sum_univ_succ]
  have hmem0 : (![1, 0] : Fin 2 → ℝ) ∈
      Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) :=
    Submodule.subset_span (Set.mem_singleton _)
  have hmem1 : (![c, Real.sqrt (1 - c ^ 2)] : Fin 2 → ℝ) ∈
      Submodule.span ℝ ({![c, Real.sqrt (1 - c ^ 2)]} : Set (Fin 2 → ℝ)) :=
    Submodule.subset_span (Set.mem_singleton _)
  refine ⟨hstar.1, hstar.2, hfixed, pearson_of_fixed _ hfixed hpos,
    rank_two c hcsq, hpos, h12, h23, hdiff, hdiffpos, hgram, hunits,
    hsp0, hsp1, hdot, hc, ?_, ?_⟩
  · intro horth
    have hz := horth _ hmem0 _ hmem1
    rw [hdot] at hz
    exact hc.ne' hz
  · intro hall
    have hz := hall 4 2 (by norm_num) (W c) hfixed (gramRows c) hgram.symm hunits
      0 1 h01
      ![1, 0] (Submodule.subset_span ⟨0, rfl, rfl⟩)
      ![c, Real.sqrt (1 - c ^ 2)] (Submodule.subset_span ⟨1, rfl, rfl⟩)
    rw [hdot] at hz
    exact hc.ne' hz

end FixedPoints.Proofs.FPC.unequal_row_lengths_need_not_have
