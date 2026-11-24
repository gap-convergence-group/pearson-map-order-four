import FixedPoints.Helpers.N4.Spectra

/-!
# Eigenbases of the derivative at `P`, `Q` and `T` (teacher route)

At the fixed points `P = FPC.V`, `Q = FPC.U` and `T = FPC.T` the derivative of `GC4.coordMap` is the
matrix `JP √3`, `JQ √2`, `JT` of `N4Spectra`. Each is diagonalizable over `ℝ`: an explicit matrix
of left eigenvectors `B` satisfies `B * J = diagonal lam * B`, with the inverse written out. The
eigenvalues are those of the card `GC4.spectra_at_fixed_points`:

* `P`: `0, 1/√3, 1/√3, 4/√3, 4/√3, 2`;
* `Q`: `0, 1/√2, 3/2, 3/2, 3/√2, 3/√2`;
* `T`: `0, 4/3, 4/3, 4/3, 2, 2`.

In each case index `0` carries the eigenvalue `0` (the direction across the rank-three stratum),
the indices of modulus greater than one form the set `I` with `3`, `4`, `5` elements, and the
remaining indices have `0 < |lam i| < 1`. The data are moved to every point of the orbit by the
permutation equivariance `N4Spectra.fderiv_perm`.
-/

open Matrix FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra

namespace FixedPoints.Helpers.N4EigenTeacher

/-- The continuous linear equivalence `z ↦ M *ᵥ z` of an invertible matrix. -/
noncomputable def matCLE (M Minv : Matrix (Fin 6) (Fin 6) ℝ) (h : M * Minv = 1) :
    (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M))
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Minv))
    (fun z => by
      simp [Matrix.mulVec_mulVec, mul_eq_one_comm.mp h])
    (fun z => by simp [Matrix.mulVec_mulVec, h])

lemma matCLE_apply (M Minv : Matrix (Fin 6) (Fin 6) ℝ) (h : M * Minv = 1) (z : Fin 6 → ℝ) :
    matCLE M Minv h z = M *ᵥ z := rfl

/-- A matrix identity `M * J = diagonal lam * M` gives the coordinate form of the eigen relation. -/
lemma diag_of_matrix (M Minv J : Matrix (Fin 6) (Fin 6) ℝ) (h : M * Minv = 1) (lam : Fin 6 → ℝ)
    (hJ : M * J = Matrix.diagonal lam * M) (z : Fin 6 → ℝ) (i : Fin 6) :
    matCLE M Minv h (J *ᵥ z) i = lam i * matCLE M Minv h z i := by
  rw [matCLE_apply, matCLE_apply, Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]

/-! ### Type `P` -/

/-- Left eigenvectors of `JP q` (rows). -/
noncomputable def BP (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     -1, 1, 0, 1, 0, 0;
     -1, 0, 1, 0, 1, 0;
     0, -1, 0, 1, 0, 0;
     0, 0, -1, 0, 1, 0;
     1 + 2 * q, -6 - q, -6 - q, -6 - q, -6 - q, 33]

noncomputable def BPinv (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     1/2, 1/2, 0, -1/2, 0, 0;
     1/2, 0, 1/2, 0, -1/2, 0;
     1/2, 1/2, 0, 1/2, 0, 0;
     1/2, 0, 1/2, 0, 1/2, 0;
     1/3, q/33 + 2/11, q/33 + 2/11, 0, 0, 1/33]

noncomputable def lamP (q : ℝ) : Fin 6 → ℝ := ![0, q/3, q/3, 4*q/3, 4*q/3, 2]

def IP : Finset (Fin 6) := {3, 4, 5}

lemma BP_mul_inv (q : ℝ) : BP q * BPinv q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BP, BPinv, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma BP_diag (q : ℝ) (hq : q ^ 2 = 3) : BP q * JP q = Matrix.diagonal (lamP q) * BP q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BP, JP, lamP, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    ring_nf <;> linarith [hq]

/-! ### Type `Q` -/

noncomputable def BQ (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 1, 0, 1, 0, 0;
     -2, -2, 3, -2, 3, 3;
     -1, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0;
     0, q + 2, -9, -2 - q, 9, 0;
     q + 2, 0, -9, -2 - q, 0, 9]

noncomputable def BQinv (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/3, 0, -1/3, -1/3, 0, 0;
     1/3, 0, 2/3, -1/3, 0, 0;
     2/9, 1/9, q/27 + 2/27, -2*q/27 - 4/27, -1/27, -1/27;
     1/3, 0, -1/3, 2/3, 0, 0;
     2/9, 1/9, -2*q/27 - 4/27, q/27 + 2/27, 2/27, -1/27;
     2/9, 1/9, q/27 + 2/27, q/27 + 2/27, -1/27, 2/27]

noncomputable def lamQ (q : ℝ) : Fin 6 → ℝ := ![0, q/2, 3/2, 3/2, 3*q/2, 3*q/2]

def IQ : Finset (Fin 6) := {2, 3, 4, 5}

lemma BQ_mul_inv (q : ℝ) : BQ q * BQinv q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BQ, BQinv, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma BQ_diag (q : ℝ) (hq : q ^ 2 = 2) : BQ q * JQ q = Matrix.diagonal (lamQ q) * BQ q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BQ, JQ, lamQ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    ring_nf <;> linarith [hq]

/-! ### Type `T` -/

noncomputable def BT : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 1, 1, 1, 1, 1;
     0, 0, -1, 1, 0, 0;
     0, -1, 0, 0, 1, 0;
     -1, 0, 0, 0, 0, 1;
     0, 1, -1, -1, 1, 0;
     1, 0, -1, -1, 0, 1]

noncomputable def BTinv : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/6, 0, 0, -1/2, -1/6, 1/3;
     1/6, 0, -1/2, 0, 1/3, -1/6;
     1/6, -1/2, 0, 0, -1/6, -1/6;
     1/6, 1/2, 0, 0, -1/6, -1/6;
     1/6, 0, 1/2, 0, 1/3, -1/6;
     1/6, 0, 0, 1/2, -1/6, 1/3]

noncomputable def lamT : Fin 6 → ℝ := ![0, 4/3, 4/3, 4/3, 2, 2]

def IT : Finset (Fin 6) := {1, 2, 3, 4, 5}

lemma BT_mul_inv : BT * BTinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BT, BTinv, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

lemma BT_diag : BT * JT = Matrix.diagonal lamT * BT := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BT, JT, lamT, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;> norm_num

/-! ### Base points and the move along an orbit -/

lemma corr_offVec_V : corrOfVec (offVec FPC.V) = FPC.V := by
  apply corr_offVec
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

lemma corr_offVec_U : corrOfVec (offVec FPC.U) = FPC.U := by
  apply corr_offVec
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

lemma corr_offVec_T : corrOfVec (offVec FPC.T) = FPC.T := by
  apply corr_offVec
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [FPC.T, onesMat]
  · intro i
    fin_cases i <;> norm_num [FPC.T, onesMat, Matrix.one_apply]

lemma offVec_V_mem : offVec FPC.V ∈ coordDomain := by
  change ∀ i, 0 < (corrOfVec (offVec FPC.V) * H 4 * corrOfVec (offVec FPC.V)) i i
  rw [corr_offVec_V]
  intro i
  fin_cases i <;>
    norm_num [FPC.V, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.one_apply, Matrix.vecMul, dotProduct, Finset.filter_singleton]

lemma offVec_U_mem : offVec FPC.U ∈ coordDomain := by
  change ∀ i, 0 < (corrOfVec (offVec FPC.U) * H 4 * corrOfVec (offVec FPC.U)) i i
  rw [corr_offVec_U]
  intro i
  fin_cases i <;>
    norm_num [FPC.U, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.one_apply, Matrix.vecMul, dotProduct, Finset.filter_singleton]

lemma offVec_T_mem : offVec FPC.T ∈ coordDomain := by
  change ∀ i, 0 < (corrOfVec (offVec FPC.T) * H 4 * corrOfVec (offVec FPC.T)) i i
  rw [corr_offVec_T]
  intro i
  fin_cases i <;>
    norm_num [FPC.T, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- Eigen data at a base point `offVec A` move to the point `permEquiv π (offVec A)` of its orbit:
the derivative there is the conjugate by the permutation (`N4Spectra.fderiv_perm`). -/
lemma orbit_transfer (A : Matrix (Fin 4) (Fin 4) ℝ) (M Minv J : Matrix (Fin 6) (Fin 6) ℝ)
    (h : M * Minv = 1) (lam : Fin 6 → ℝ) (hJ : M * J = Matrix.diagonal lam * M)
    (hcorr : corrOfVec (offVec A) = A) (hdom : offVec A ∈ coordDomain)
    (hder : ∀ z, offVec (entryDerivative A (delta z)) = J *ᵥ z) (π : Equiv.Perm (Fin 4)) :
    ∃ B : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ),
      corrOfVec (permEquiv π (offVec A)) = A.submatrix π π ∧
      permEquiv π (offVec A) ∈ coordDomain ∧
      ∀ z i, B (fderiv ℝ coordMap (permEquiv π (offVec A)) z) i = lam i * B z i := by
  set P := permEquiv π with hP
  refine ⟨P.symm.toContinuousLinearEquiv.trans (matCLE M Minv h), ?_, coordDomain_perm π _ hdom,
    fun z i => ?_⟩
  · rw [corr_perm, hcorr]
  · have hbase : ∀ w, fderiv ℝ coordMap (offVec A) w = J *ᵥ w := fun w => by
      rw [coord_fderiv_apply _ _ hdom, hcorr, hder]
    have hconj := congrArg (fun T : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) => T z) (fderiv_perm π (offVec A))
    simp only [ContinuousLinearMap.coe_coe, LinearEquiv.conj_apply_apply] at hconj
    simp only [ContinuousLinearEquiv.trans_apply, LinearEquiv.coe_toContinuousLinearEquiv']
    rw [hconj, ← hP, LinearEquiv.symm_apply_apply, hbase]
    exact diag_of_matrix M Minv J h lam hJ _ i

/-- The eigen data at every point of type `P`, `Q` or `T`. -/
theorem eigen_data (N : Matrix (Fin 4) (Fin 4) ℝ) (u : ℕ)
    (hN : (N ∈ FPC.Orb FPC.V ∧ u = 3) ∨ (N ∈ FPC.Orb FPC.U ∧ u = 4) ∨ (N = FPC.T ∧ u = 5)) :
    ∃ (v : Fin 6 → ℝ) (B : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ)) (lam : Fin 6 → ℝ)
      (I : Finset (Fin 6)),
      corrOfVec v = N ∧ v ∈ coordDomain ∧
      (∀ z i, B (fderiv ℝ coordMap v z) i = lam i * B z i) ∧
      I.card = u ∧ (∀ i, i ∈ I ↔ 1 < |lam i|) ∧ (∀ i, i ∉ I → |lam i| < 1) ∧
      lam 0 = 0 ∧ ∀ i, i ≠ 0 → lam i ≠ 0 := by
  rcases hN with ⟨⟨π, rfl⟩, rfl⟩ | ⟨⟨π, rfl⟩, rfl⟩ | ⟨rfl, rfl⟩
  · -- type `P`
    set q := Real.sqrt 3 with hqdef
    have hq : q ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hq0 : 0 < q := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨B, hc, hd, hB⟩ := orbit_transfer FPC.V (BP q) (BPinv q) (JP q) (BP_mul_inv q)
      (lamP q) (BP_diag q hq) corr_offVec_V offVec_V_mem derivative_P π
    have e1 : |q / 3| = q / 3 := abs_of_pos (by positivity)
    have e2 : |4 * q / 3| = 4 * q / 3 := abs_of_pos (by positivity)
    refine ⟨_, B, lamP q, IP, hc, hd, hB, by decide, fun i => ?_, fun i hi => ?_, rfl,
      fun i hi => ?_⟩
    · fin_cases i <;> simp [IP, lamP, e1, e2] <;> nlinarith
    · fin_cases i <;> simp [IP, lamP, e1] at hi ⊢ <;> nlinarith
    · fin_cases i <;> simp [lamP] at hi ⊢ <;> positivity
  · -- type `Q`
    set q := Real.sqrt 2 with hqdef
    have hq : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hq0 : 0 < q := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨B, hc, hd, hB⟩ := orbit_transfer FPC.U (BQ q) (BQinv q) (JQ q) (BQ_mul_inv q)
      (lamQ q) (BQ_diag q hq) corr_offVec_U offVec_U_mem derivative_Q π
    have e1 : |q / 2| = q / 2 := abs_of_pos (by positivity)
    have e2 : |3 * q / 2| = 3 * q / 2 := abs_of_pos (by positivity)
    refine ⟨_, B, lamQ q, IQ, hc, hd, hB, by decide, fun i => ?_, fun i hi => ?_, rfl,
      fun i hi => ?_⟩
    · fin_cases i <;> simp [IQ, lamQ, e1, e2] <;> norm_num <;> nlinarith
    · fin_cases i <;> simp [IQ, lamQ, e1] at hi ⊢
      nlinarith
    · fin_cases i <;> simp [lamQ] at hi ⊢ <;> positivity
  · -- type `T`
    obtain ⟨B, hc, hd, hB⟩ := orbit_transfer FPC.T BT BTinv JT BT_mul_inv lamT BT_diag
      corr_offVec_T offVec_T_mem derivative_T (Equiv.refl _)
    refine ⟨_, B, lamT, IT, by simpa using hc, hd, hB, by decide, fun i => ?_, fun i hi => ?_, rfl,
      fun i hi => ?_⟩
    · fin_cases i <;> simp [IT, lamT] <;> norm_num
    · fin_cases i <;> simp [IT, lamT] at hi ⊢
    · fin_cases i <;> simp [lamT] at hi ⊢

end FixedPoints.Helpers.N4EigenTeacher
