import FixedPoints.Defs
open Matrix Filter Topology
open FixedPoints
namespace FixedPoints.Proofs.D_comm_rangeProj

lemma dc_mul_apply {p : ℕ}
    (A B : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) := by
  simp only [Matrix.mulVec_mulVec]

lemma dc_eq_of_mulVec {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ}
    (h : ∀ x : Fin p → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext i j
  have hh := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using hh

lemma dc_symm_dot {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = A)
    (x y : Fin p → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  classical
  have hij (i j : Fin p) : A i j = A j i := by
    exact congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M j i) hA
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hij j i]
  ring

lemma dc_move {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = A)
    (x y : Fin p → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  calc
    (A *ᵥ x) ⬝ᵥ y = y ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _
    _ = x ⬝ᵥ (A *ᵥ y) := dc_symm_dot hA y x

lemma dc_vec_zero {p : ℕ} {x : Fin p → ℝ}
    (h : x ⬝ᵥ x = 0) : x = 0 := by
  classical
  funext i
  change x i = 0
  have hle : x i * x i ≤ ∑ j : Fin p, x j * x j :=
    Finset.single_le_sum
      (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  change x i * x i ≤ x ⬝ᵥ x at hle
  rw [h] at hle
  have hz : x i * x i = 0 :=
    le_antisymm hle (mul_self_nonneg (x i))
  exact (mul_eq_zero.mp hz).elim id id

lemma dc_psd_zero {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin p → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    {x : Fin p → ℝ} (hx : x ⬝ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hcross (y : Fin p → ℝ) : y ⬝ᵥ (A *ᵥ x) = 0 := by
    by_contra hb
    let a : ℝ := y ⬝ᵥ (A *ᵥ y)
    let b : ℝ := y ⬝ᵥ (A *ᵥ x)
    have hb' : b ≠ 0 := hb
    let t : ℝ := -(a + 1) / (2 * b)
    have ht : 2 * t * b = -(a + 1) := by
      dsimp only [t]
      field_simp [hb'] <;> ring
    have hxy := dc_symm_dot hA x y
    have hp := hpos (y + t • x)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hx, hxy] at hp
    dsimp only [a, b] at ht
    nlinarith
  exact dc_vec_zero (hcross (A *ᵥ x))

theorem solution :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R ∈ FixedPointSet p) (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) (hPR : range P = range R), D R * P = P * D R := by
  intro p R hR P hP hPR
  classical
  rcases hR with ⟨hNat, hEq⟩
  have hpsd : R.PosSemidef := hNat.1
  have hRt : Rᵀ = R := by
    ext i j
    have hh :=
      congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) hpsd.1
    simpa using hh
  have hDt : (D R)ᵀ = D R := by
    simp [D]
  have hpos (x : Fin p → ℝ) : 0 ≤ x ⬝ᵥ (R *ᵥ x) := by
    first
    | exact hpsd.dotProduct_mulVec_nonneg x
    | exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    | simpa [Finsupp.sum_fintype, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]
        using hpsd.2 (Finsupp.equivFunOnFinite.symm x)
  have hPPv (x : Fin p → ℝ) :
      P *ᵥ (P *ᵥ x) = P *ᵥ x := by
    rw [← dc_mul_apply, hP.1]
  have hPRm : P * R = R := by
    apply dc_eq_of_mulVec
    intro x
    rw [dc_mul_apply]
    have hx : R *ᵥ x ∈ range R := ⟨x, rfl⟩
    rw [← hPR] at hx
    rcases hx with ⟨y, hy⟩
    change P *ᵥ y = R *ᵥ x at hy
    rw [← hy, hPPv]
  have hRPm : R * P = R := by
    have hh := congrArg Matrix.transpose hPRm
    simpa only [Matrix.transpose_mul, hRt, hP.2] using hh
  have hker (z : Fin p → ℝ) (hz : R *ᵥ z = 0) :
      P *ᵥ z = 0 := by
    have hv : P *ᵥ z ∈ range R := by
      rw [← hPR]
      exact ⟨z, rfl⟩
    rcases hv with ⟨w, hw⟩
    change R *ᵥ w = P *ᵥ z at hw
    apply dc_vec_zero
    calc
      (P *ᵥ z) ⬝ᵥ (P *ᵥ z)
          = z ⬝ᵥ (P *ᵥ (P *ᵥ z)) := dc_move hP.2 z (P *ᵥ z)
      _ = z ⬝ᵥ (P *ᵥ z) := by rw [hPPv]
      _ = z ⬝ᵥ (R *ᵥ w) := by rw [hw]
      _ = w ⬝ᵥ (R *ᵥ z) := dc_symm_dot hRt z w
      _ = 0 := by simp [hz]
  have hDker (z : Fin p → ℝ) (hz : R *ᵥ z = 0) :
      R *ᵥ (D R *ᵥ z) = 0 := by
    apply dc_psd_zero hRt hpos
    calc
      (D R *ᵥ z) ⬝ᵥ (R *ᵥ (D R *ᵥ z))
          = z ⬝ᵥ (D R *ᵥ (R *ᵥ (D R *ᵥ z))) :=
        dc_move hDt z (R *ᵥ (D R *ᵥ z))
      _ = z ⬝ᵥ ((D R * R * D R) *ᵥ z) := by
        simp only [dc_mul_apply]
      _ = z ⬝ᵥ ((R * H p * R) *ᵥ z) := by rw [hEq]
      _ = 0 := by
        simp only [dc_mul_apply, hz, Matrix.mulVec_zero, dotProduct_zero]
  have hAbs : P * D R * P = P * D R := by
    apply dc_eq_of_mulVec
    intro x
    have hRPv : R *ᵥ (P *ᵥ x) = R *ᵥ x := by
      rw [← dc_mul_apply, hRPm]
    have hz : R *ᵥ (x - P *ᵥ x) = 0 := by
      rw [Matrix.mulVec_sub, hRPv, sub_self]
    have hh := hker (D R *ᵥ (x - P *ᵥ x)) (hDker _ hz)
    have hh' :
        P *ᵥ (D R *ᵥ x) - P *ᵥ (D R *ᵥ (P *ᵥ x)) = 0 := by
      simpa only [Matrix.mulVec_sub] using hh
    simpa only [dc_mul_apply] using (sub_eq_zero.mp hh').symm
  have hAbsT : P * D R * P = D R * P := by
    have hh := congrArg Matrix.transpose hAbs
    simpa only [Matrix.transpose_mul, hP.2, hDt, Matrix.mul_assoc] using hh
  exact hAbsT.symm.trans hAbs

end FixedPoints.Proofs.D_comm_rangeProj
