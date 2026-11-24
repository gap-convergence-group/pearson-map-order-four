import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.CFP.unbalanced_four_dimensional_continuum_fixed_points
import FixedPoints.Cards.FPC.centered_isotropy_equal_length_fixed_points
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.rank_cardinality_continuous_family

lemma H_perm {p : ℕ} (π : Equiv.Perm (Fin p)) :
    (H p).submatrix π π = H p := by
  ext i j
  simp [H, onesMat, Matrix.submatrix_apply, Matrix.one_apply, π.injective.eq_iff]

lemma centered_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    R.submatrix π π * H p * R.submatrix π π = (R * H p * R).submatrix π π := by
  calc
    R.submatrix π π * H p * R.submatrix π π =
        R.submatrix π π * (H p).submatrix π π * R.submatrix π π := by rw [H_perm]
    _ = _ := by simp only [Matrix.submatrix_mul_equiv]

lemma rowLen_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (i : Fin p) :
    rowLen (R.submatrix π π) i = rowLen R (π i) := by
  simp only [rowLen, rowLenSq, centered_perm, Matrix.submatrix_apply]

lemma D_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    D (R.submatrix π π) = (D R).submatrix π π := by
  ext i j
  simp [D, rowLen_perm, Matrix.submatrix_apply, Matrix.diagonal_apply,
    π.injective.eq_iff]

lemma fixed_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (hR : R ∈ FixedPointSet p) :
    R.submatrix π π ∈ FixedPointSet p := by
  rcases hR with ⟨⟨hpos, hdiag, hne⟩, hfixed⟩
  refine ⟨⟨hpos.submatrix π, fun i => hdiag (π i), ?_⟩, ?_⟩
  · intro he
    apply hne
    ext i j
    have hij := congrArg (fun M => M (π.symm i) (π.symm j)) he
    simpa [Matrix.submatrix_apply, onesMat] using hij
  · rw [centered_perm, D_perm, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hfixed]

lemma fixed_of_pearson {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hN : NaturalDomain R) (hd : ∀ i, 0 < rowLen R i)
    (hf : pearson R = R) : R ∈ FixedPointSet p := by
  refine ⟨hN, ?_⟩
  ext i j
  have he := congrArg (fun M => M i j) hf
  simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hi := ne_of_gt (hd i)
  have hj := ne_of_gt (hd j)
  field_simp at he
  nlinarith [he]

lemma family_properties (u : ℝ) (hu : u ∈ Set.Icc (1 / 3 : ℝ) 1) :
    (CFP.R u).rank = 2 ∧ CFP.R u ∈ FixedPointSet 4 ∧
      (∀ i, 0 < rowLen (CFP.R u) i) ∧ EqualRowLengths (CFP.R u) := by
  let v : ℝ → ℝ := fun t => (-t + Real.sqrt (12 - 8 * t ^ 2)) / 3
  let X : ℝ → Matrix (Fin 4) (Fin 2) ℝ := fun t =>
    !![t, Real.sqrt (1 - t ^ 2); t, -Real.sqrt (1 - t ^ 2);
      -v t, Real.sqrt (1 - (v t) ^ 2); -v t, -Real.sqrt (1 - (v t) ^ 2)]
  have hfamily := FixedPoints.CFP.unbalanced_four_dimensional_continuum_fixed_points
    v X (fun _ _ => rfl) (fun _ _ => rfl)
  have h := hfamily.2.2 u hu
  have hiso := (FixedPoints.FPC.centered_isotropy_equal_length_fixed_points
    4 2 (by norm_num) (by norm_num) (X u) (CFP.R u) h.2.1 h.1).1
    ((u + v u) ^ 2) h.2.2.2.1 h.2.2.1
  refine ⟨hiso.2.2.2.2.1, fixed_of_pearson _ hiso.2.1 hiso.2.2.1 hiso.2.2.2.1,
    hiso.2.2.1, ?_⟩
  intro i j
  have hi := hiso.2.2.1 i
  have hj := hiso.2.2.1 j
  have hsq : rowLen (CFP.R u) i ^ 2 = rowLen (CFP.R u) j ^ 2 :=
    (hiso.2.2.2.2.2 i).trans (hiso.2.2.2.2.2 j).symm
  nlinarith

theorem solution :
    ∀ (h4 : 2 ≤ (4 : ℕ)),
  ¬ FPC.A.Countable ∧
    ∀ R : Matrix (Fin 4) (Fin 4) ℝ, R ∈ FPC.A →
      R.rank = 2 ∧ R ∈ FixedPointSet 4 ∧
        (∀ i : Fin 4, 0 < rowLen R i) ∧ EqualRowLengths R := by
  intro h4
  let v : ℝ → ℝ := fun t => (-t + Real.sqrt (12 - 8 * t ^ 2)) / 3
  let X : ℝ → Matrix (Fin 4) (Fin 2) ℝ := fun t =>
    !![t, Real.sqrt (1 - t ^ 2); t, -Real.sqrt (1 - t ^ 2);
      -v t, Real.sqrt (1 - (v t) ^ 2); -v t, -Real.sqrt (1 - (v t) ^ 2)]
  have hinj := (FixedPoints.CFP.unbalanced_four_dimensional_continuum_fixed_points
    v X (fun _ _ => rfl) (fun _ _ => rfl)).2.1
  have hmap : Set.MapsTo CFP.R (Set.Icc (1 / 3 : ℝ) 1) FPC.A := by
    intro u hu
    exact ⟨u, hu, Equiv.refl _, rfl⟩
  constructor
  · intro hc
    have hcount := hmap.countable_of_injOn hinj hc
    have hz := hcount.measure_zero MeasureTheory.volume
    rw [Real.volume_Icc] at hz
    norm_num at hz
  · intro R hR
    rcases hR with ⟨u, hu, π, rfl⟩
    rcases family_properties u hu with ⟨hrank, hfixed, hpos, heq⟩
    refine ⟨?_, fixed_perm _ π hfixed, ?_, ?_⟩
    · simpa only [Matrix.rank_submatrix] using hrank
    · intro i
      rw [rowLen_perm]
      exact hpos (π i)
    · intro i j
      simpa only [rowLen_perm] using heq (π i) (π j)

end FixedPoints.Proofs.FPC.rank_cardinality_continuous_family
