import FixedPoints.Defs
open Matrix Filter Topology
open FixedPoints
namespace FixedPoints.Proofs.rangeProj_ones_sq_lt

lemma action_mul_aux {p : ℕ}
    (A B : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    A *ᵥ (B *ᵥ x) = (A * B) *ᵥ x := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma action_symm_aux {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : Aᵀ = A)
    (x y : Fin p → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  classical
  have hs (i j : Fin p) : A j i = A i j := by
    exact congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) hA
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hs i j]
  ring

theorem solution :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) (hPR : range P = range R), ones p ∉ range R ↔ (P *ᵥ ones p) ⬝ᵥ (P *ᵥ ones p) < p := by
  classical
  intro p R P hP hPR
  rw [← hPR]
  let v : Fin p → ℝ := P *ᵥ ones p
  have hvfix : P *ᵥ v = v := by
    dsimp only [v]
    rw [action_mul_aux, hP.1]
  have hdot : v ⬝ᵥ v = ones p ⬝ᵥ v := by
    calc
      v ⬝ᵥ v = ones p ⬝ᵥ (P *ᵥ v) :=
        action_symm_aux P hP.2 (ones p) v
      _ = ones p ⬝ᵥ v := by rw [hvfix]
  have hsum : (∑ i : Fin p, v i) = v ⬝ᵥ v := by
    simpa only [dotProduct, ones, one_mul] using hdot.symm
  have henergy :
      (∑ i : Fin p, (1 - v i) ^ 2) = (p : ℝ) - v ⬝ᵥ v := by
    calc
      (∑ i : Fin p, (1 - v i) ^ 2) =
          (∑ i : Fin p, (1 : ℝ)) -
            2 * (∑ i : Fin p, v i) +
            (∑ i : Fin p, v i * v i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (p : ℝ) - v ⬝ᵥ v := by
        rw [hsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        change (p : ℝ) - 2 * (v ⬝ᵥ v) + (v ⬝ᵥ v) =
          (p : ℝ) - (v ⬝ᵥ v)
        ring
  change ones p ∉ range P ↔ v ⬝ᵥ v < (p : ℝ)
  constructor
  · intro hnot
    have hvne : v ≠ ones p := by
      intro heq
      apply hnot
      change ones p ∈ LinearMap.range P.mulVecLin
      apply LinearMap.mem_range.mpr
      refine ⟨ones p, ?_⟩
      change v = ones p
      exact heq
    obtain ⟨i, hi⟩ : ∃ i : Fin p, v i ≠ 1 := by
      by_contra h
      push_neg at h
      apply hvne
      funext i
      exact h i
    have hsq : 0 < (1 - v i) ^ 2 := by
      apply sq_pos_of_ne_zero
      intro hz
      apply hi
      linarith
    have hle :
        (1 - v i) ^ 2 ≤ ∑ j : Fin p, (1 - v j) ^ 2 := by
      exact Finset.single_le_sum
        (fun j _ => sq_nonneg (1 - v j)) (Finset.mem_univ i)
    linarith only [henergy, hsq, hle]
  · intro hlt hmem
    change ones p ∈ LinearMap.range P.mulVecLin at hmem
    rcases LinearMap.mem_range.mp hmem with ⟨x, hx⟩
    change P *ᵥ x = ones p at hx
    have heq : v = ones p := by
      calc
        v = P *ᵥ (P *ᵥ x) := by
          change P *ᵥ ones p = P *ᵥ (P *ᵥ x)
          rw [hx]
        _ = (P * P) *ᵥ x := action_mul_aux P P x
        _ = P *ᵥ x := by rw [hP.1]
        _ = ones p := hx
    have hnorm : v ⬝ᵥ v = (p : ℝ) := by
      rw [heq]
      simp [ones, dotProduct]
    linarith only [hlt, hnorm]

end FixedPoints.Proofs.rangeProj_ones_sq_lt
