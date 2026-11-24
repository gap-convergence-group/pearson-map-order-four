import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.D_comm_rangeProj
import FixedPoints.Cards.ones_not_mem_range
import FixedPoints.Cards.rangeProj_ones_sq_lt
import FixedPoints.Cards.posEq_existsUnique
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
open FixedPoints.Normal
namespace FixedPoints.Proofs.Normal.every_fixed_point_has_the_normal

lemma spectral_projection {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hs : R.IsHermitian) :
    ∃ P : Matrix (Fin p) (Fin p) ℝ,
      IsOrthProj P ∧ range P = range R ∧ P * R = R ∧ R * P = R := by
  classical
  let U : Matrix (Fin p) (Fin p) ℝ := hs.eigenvectorUnitary
  let e := hs.eigenvalues
  let v : Fin p → ℝ := fun i => if e i = 0 then 0 else 1
  let P := U * diagonal v * Uᵀ
  let T := U * diagonal (fun i => (e i)⁻¹) * Uᵀ
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hs.eigenvectorUnitary
  have hR : R = U * diagonal e * Uᵀ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hs.spectral_theorem
  have hmul (a b : Fin p → ℝ) :
      (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) =
        U * diagonal (fun i => a i * b i) * Uᵀ := by
    calc
      _ = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUtU]; simp [Matrix.mul_assoc]
  have hvv : (fun i => v i * v i) = v := by
    funext i; dsimp [v]; split_ifs <;> norm_num
  have hve : (fun i => v i * e i) = e := by
    funext i; dsimp [v]; split_ifs with hi <;> simp_all
  have hev : (fun i => e i * v i) = e := by
    funext i; dsimp [v]; split_ifs with hi <;> simp_all
  have hieve : (fun i => (e i)⁻¹ * e i) = v := by
    funext i; dsimp [v]; split_ifs with hi <;> simp_all
  have hPR : P * R = R := by rw [hR]; dsimp only [P]; rw [hmul, hve]
  have hRP : R * P = R := by rw [hR]; dsimp only [P]; rw [hmul, hev]
  have hRT : R * T = P := by
    rw [hR]; dsimp only [T, P]; rw [hmul]
    have hei : (fun i => e i * (e i)⁻¹) = v := by
      simpa only [mul_comm] using hieve
    rw [hei]
  refine ⟨P, ⟨?_, ?_⟩, ?_, hPR, hRP⟩
  · dsimp only [P]; rw [hmul, hvv]
  · simp [P, Matrix.transpose_mul, Matrix.mul_assoc]
  · apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨T *ᵥ x, ?_⟩
      change R *ᵥ (T *ᵥ x) = P *ᵥ x
      rw [Matrix.mulVec_mulVec, hRT]
    · rintro y ⟨x, rfl⟩
      refine ⟨R *ᵥ x, ?_⟩
      change P *ᵥ (R *ᵥ x) = R *ᵥ x
      rw [Matrix.mulVec_mulVec, hPR]


lemma proj_trace {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : P * P = P) : P.trace = (P.rank : ℝ) := by
  have hi : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin ∘ₗ P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hP]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have htrace : LinearMap.trace ℝ _ P.mulVecLin = P.trace := by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  rw [htrace] at ht
  exact ht

lemma projection_diagonal_nonzero {p : ℕ}
    (P R : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P)
    (hPR : P * R = R) (hR : ∀ i, R i i = 1) : ∀ i, P i i ≠ 0 := by
  intro i hi
  have hpsd : P.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hP.2, hP.1]
      using Matrix.posSemidef_self_mul_conjTranspose P
  have hz : P *ᵥ Pi.single i 1 = 0 :=
    hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using hi)
  have hrow : ∀ j, P i j = 0 := by
    intro j
    have hj := congrFun hz j
    have hs := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i j) hP.2
    have hs' : P j i = P i j := hs
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, hs'] using hj
  have he := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i i) hPR
  simp [Matrix.mul_apply, hrow, hR] at he

open Classical in
noncomputable def piece {p s : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (g : Fin p → Fin s) (a : Fin s) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if g i = a then P i j else 0

lemma pieces {p s : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (g : Fin p → Fin s) (hg : Function.Surjective g)
    (hP : IsOrthProj P) (hcross : ∀ i j, g i ≠ g j → P i j = 0)
    (hdiag : ∀ i, P i i ≠ 0) :
    (∀ a, IsOrthProj (piece P g a) ∧ Group.SupportedOn g a (piece P g a) ∧
      1 ≤ (piece P g a).rank) ∧
    (∑ a, piece P g a) = P ∧
    (∑ a, Group.mean (piece P g a)) = Group.mean P ∧
    P.rank = ∑ a, (piece P g a).rank := by
  classical
  have hs (i j : Fin p) : P j i = P i j := congrFun (congrFun hP.2 i) j
  have hsup (a : Fin s) : Group.SupportedOn g a (piece P g a) := by
    intro i j hij
    have hi : g i = a := by
      by_contra hi
      exact hij (by simp [piece, hi])
    refine ⟨hi, ?_⟩
    by_contra hj
    have hn : g i ≠ g j := by simpa [hi] using Ne.symm hj
    exact hij (by simp [piece, hcross i j hn])
  have hsym (a : Fin s) : (piece P g a)ᵀ = piece P g a := by
    ext i j
    by_cases hi : g i = a
    · by_cases hj : g j = a
      · simp [piece, Matrix.transpose_apply, hi, hj, hs]
      · have hc : g i ≠ g j := by simpa [hi] using Ne.symm hj
        simp [piece, Matrix.transpose_apply, hi, hj, hcross i j hc]
    · by_cases hj : g j = a
      · have hc : g j ≠ g i := by simpa [hj] using Ne.symm hi
        simp [piece, Matrix.transpose_apply, hi, hj, hcross j i hc]
      · simp [piece, Matrix.transpose_apply, hi, hj]
  have hmul (a : Fin s) : piece P g a * piece P g a = piece P g a := by
    ext i j
    by_cases hi : g i = a
    · change (∑ k, (if g i = a then P i k else 0) *
          (if g k = a then P k j else 0)) = if g i = a then P i j else 0
      simp only [hi, ite_true]
      calc
        _ = ∑ k, P i k * P k j := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : g k = a
          · simp [hk]
          · have hc : g i ≠ g k := by simpa [hi] using Ne.symm hk
            simp [hk, hcross i k hc]
        _ = P i j := congrFun (congrFun hP.1 i) j
    · simp [Matrix.mul_apply, piece, hi]
  have hsum : (∑ a, piece P g a) = P := by
    ext i j
    simp only [Matrix.sum_apply, piece]
    simp
  have hrank (a : Fin s) : 1 ≤ (piece P g a).rank := by
    obtain ⟨i, hi⟩ := hg a
    by_contra hh
    have hz : (piece P g a).rank = 0 := by omega
    have hzrange : range (piece P g a) = ⊥ := Submodule.finrank_eq_zero.mp hz
    have hv : (piece P g a) *ᵥ Pi.single i 1 = 0 := by
      have hm : (piece P g a) *ᵥ Pi.single i 1 ∈ range (piece P g a) :=
        ⟨Pi.single i 1, rfl⟩
      rw [hzrange] at hm
      exact hm
    have hvi := congrFun hv i
    simp [piece, hi] at hvi
    exact hdiag i hvi
  refine ⟨fun a => ⟨⟨hmul a, hsym a⟩, hsup a, hrank a⟩, hsum, ?_, ?_⟩
  · have hact (a : Fin s) (i : Fin p) :
        (piece P g a *ᵥ ones p) i = if g i = a then (P *ᵥ ones p) i else 0 := by
      by_cases hi : g i = a <;> simp [piece, Matrix.mulVec, dotProduct, hi]
    simp only [Group.mean, dotProduct, hact]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  · have ht : (P.rank : ℝ) = ∑ a, ((piece P g a).rank : ℝ) := by
      calc
        (P.rank : ℝ) = P.trace := (proj_trace P hP.1).symm
        _ = (∑ a, piece P g a).trace := congrArg Matrix.trace hsum.symm
        _ = ∑ a, (piece P g a).trace := Matrix.trace_sum _ _
        _ = _ := Finset.sum_congr rfl (fun a _ => proj_trace _ (hmul a))
    exact_mod_cast ht


lemma grouped_projection {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) (hPR : range P = range R) (hleft : P * R = R) :
    ∃ B : Group.Data p,
      B.Valid ∧ Function.Injective B.d ∧
      (∀ a i, B.grp i = a → rowLen R i = B.d a) ∧
      (∑ a, B.P a) = P ∧ R.rank = ∑ a, (B.P a).rank := by
  classical
  let A := Set.range (rowLen R)
  letI : Fintype A := Fintype.ofFinite A
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let g : Fin p → Fin (Fintype.card A) := fun i => e ⟨rowLen R i, ⟨i, rfl⟩⟩
  let d : Fin (Fintype.card A) → ℝ := fun a => (e.symm a).val
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨i, hi⟩ := (e.symm a).property
    refine ⟨i, ?_⟩
    change e ⟨rowLen R i, _⟩ = a
    apply e.symm.injective
    simp only [e.symm_apply_apply]
    exact Subtype.ext hi
  have hd : Function.Injective d := by
    intro a b h
    exact e.symm.injective (Subtype.ext h)
  have hgd (i : Fin p) : d (g i) = rowLen R i := by simp [d, g]
  have hcross (i j : Fin p) (hij : g i ≠ g j) : P i j = 0 := by
    have hcomm := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j)
      (FixedPoints.D_comm_rangeProj hR P hP hPR)
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
    have hne : rowLen R i ≠ rowLen R j := by
      intro h
      exact hij (hd (by simpa only [hgd] using h))
    exact (mul_eq_zero.mp (show (rowLen R i - rowLen R j) * P i j = 0 by
      nlinarith [hcomm])).resolve_left (sub_ne_zero.mpr hne)
  have hrowpos (i : Fin p) : 0 < rowLen R i :=
    FixedPoints.Goal.every_d_i_is_positive_on p (by have := i.isLt; omega) R hR.1 i
  obtain ⟨hpieces, hsum, hmean, hrank⟩ := pieces P g hg hP hcross
    (projection_diagonal_nonzero P R hP hleft hR.1.2.1)
  let B : Group.Data p := ⟨Fintype.card A, g, piece P g, d⟩
  refine ⟨B, ⟨hpieces, ?_, ?_⟩, hd, ?_, hsum, ?_⟩
  · intro a
    obtain ⟨i, rfl⟩ := hg a
    change 0 < d (g i)
    rw [hgd]
    exact hrowpos i
  · change (∑ a, Group.mean (piece P g a)) < (p : ℝ)
    rw [hmean]
    exact (FixedPoints.rangeProj_ones_sq_lt P hP hPR).mp
      (FixedPoints.ones_not_mem_range hR)
  · intro a i hi
    change g i = a at hi
    change rowLen R i = d a
    rw [← hi, hgd]
  · have heq : R.rank = P.rank := by
      change Module.finrank ℝ (range R) = Module.finrank ℝ (range P)
      rw [hPR]
    exact heq.trans hrank


lemma transpose_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma proj_psd {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsOrthProj P) : P.PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hP.2, hP.1]
    using Matrix.posSemidef_self_mul_conjTranspose P

lemma complement_proj {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsOrthProj P) : IsOrthProj (1 - P) := by
  constructor
  · simp only [sub_mul, mul_sub, one_mul, mul_one, hP.1, sub_self, sub_zero]
  · simp [Matrix.transpose_sub, hP.2]

lemma kernel_of_range {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℝ}
    (hA : Aᵀ = A) (hP : IsOrthProj P) (hrange : range P = range A)
    (x : Fin p → ℝ) (hx : A *ᵥ x = 0) : P *ᵥ x = 0 := by
  have hm : P *ᵥ x ∈ range A := hrange ▸ (show P *ᵥ x ∈ range P from ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := hm
  change A *ᵥ y = P *ᵥ x at hy
  apply dotProduct_self_eq_zero.mp
  calc
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ (P *ᵥ x)) := by
      rw [transpose_dot P x (P *ᵥ x), hP.2]
    _ = x ⬝ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_mulVec, hP.1]
    _ = x ⬝ᵥ (A *ᵥ y) := by rw [hy]
    _ = 0 := by rw [transpose_dot, hA, hx, zero_dotProduct]

lemma positive_extension {p : ℕ} {A P E : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hP : IsOrthProj P) (hE : E.PosDef)
    (hEP : E * P = P * E)
    (hker : ∀ x, A *ᵥ x = 0 → P *ᵥ x = 0) :
    (A + E * (1 - P) * E).PosDef := by
  have hEt : Eᵀ = E := by simpa [Matrix.IsHermitian] using hE.isHermitian
  have hQ := proj_psd (complement_proj hP)
  have hF : (E * (1 - P) * E).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hEt] using
      hQ.conjTranspose_mul_mul_same E
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(hA.add hF).isHermitian, ?_⟩
  intro x hx
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have hax : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
  have hfx : 0 ≤ x ⬝ᵥ ((E * (1 - P) * E) *ᵥ x) := by
    simpa using hF.dotProduct_mulVec_nonneg x
  by_contra hn
  have hzero : x ⬝ᵥ (A *ᵥ x) = 0 ∧
      x ⬝ᵥ ((E * (1 - P) * E) *ᵥ x) = 0 := by constructor <;> linarith
  have hPx : P *ᵥ x = 0 := hker x (hA.dotProduct_mulVec_zero_iff.mp (by simpa using hzero.1))
  have hQx : (1 - P) *ᵥ (E *ᵥ x) = 0 := by
    apply hQ.dotProduct_mulVec_zero_iff.mp
    have hz := hzero.2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_dot, hEt] at hz
    simpa only [star_trivial] using hz
  have hPEx : P *ᵥ (E *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hEP, ← Matrix.mulVec_mulVec, hPx, Matrix.mulVec_zero]
  have hEx : E *ᵥ x = 0 := by simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, hPEx, sub_zero] using hQx
  exact hx ((Matrix.mulVec_injective_iff_isUnit.mpr hE.isUnit)
    (by simpa only [Matrix.mulVec_zero] using hEx))

lemma kernel_positive {m : ℕ} (c : ℝ) (z : Fin m → ℝ)
    (hc : 0 < c) (hz : z ⬝ᵥ z < c) :
    (1 - c⁻¹ • vecMulVec z z).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · apply Matrix.isHermitian_one.sub
    exact (Matrix.posSemidef_vecMulVec_self_star z |>.smul (inv_pos.mpr hc).le).isHermitian
  · intro x hx
    have hxx : 0 < x ⬝ᵥ x := by simpa using (dotProduct_star_self_pos_iff.mpr hx)
    have hcs : (z ⬝ᵥ x) ^ 2 ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x) := by
      simpa only [dotProduct, pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z x
    have hbound : (z ⬝ᵥ x) ^ 2 < c * (x ⬝ᵥ x) :=
      lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right hz hxx)
    have hh : c⁻¹ * (z ⬝ᵥ x) ^ 2 < x ⬝ᵥ x := by
      simpa [mul_assoc, ne_of_gt hc] using mul_lt_mul_of_pos_left hbound (inv_pos.mpr hc)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x z]
    simp only [op_smul_eq_smul, smul_eq_mul]
    nlinarith


lemma extension_equation {p : ℕ} (A P E K : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) (hPA : P * A = A) (hAP : A * P = A)
    (hEP : E * P = P * E)
    (hKQ : K * (1 - P) = 1 - P) (hQK : (1 - P) * K = 1 - P)
    (hA : A * K * A = E * A * E) :
    (A + E * (1 - P) * E) * K * (A + E * (1 - P) * E) =
      E * (A + E * (1 - P) * E) * E := by
  let Q := 1 - P
  let F := E * Q * E
  have hQQ : Q * Q = Q := (complement_proj hP).1
  have hAQ : A * Q = 0 := by simp [Q, mul_sub, hAP]
  have hQA : Q * A = 0 := by simp [Q, sub_mul, hPA]
  have hEQ : E * Q = Q * E := by simp [Q, mul_sub, sub_mul, hEP]
  have hFl : F = E * E * Q := by
    dsimp only [F]
    rw [Matrix.mul_assoc, ← hEQ, ← Matrix.mul_assoc]
  have hFr : F = Q * E * E := by dsimp only [F]; rw [hEQ]
  have hKF : K * F = F := by
    rw [hFr]
    simpa only [← Matrix.mul_assoc] using congrArg (fun X => X * E * E) hKQ
  have hFK : F * K = F := by
    rw [hFl]
    simpa only [Matrix.mul_assoc] using congrArg (fun X => E * E * X) hQK
  have hAF : A * F = 0 := by rw [hFr]; simp only [← Matrix.mul_assoc, hAQ, zero_mul]
  have hFA : F * A = 0 := by rw [hFl]; simp only [Matrix.mul_assoc, hQA, mul_zero]
  have hFF : F * F = E * F * E := by
    calc
      F * F = (E * E * Q) * (Q * E * E) := congrArg₂ (· * ·) hFl hFr
      _ = E * E * (Q * Q) * E * E := by simp only [Matrix.mul_assoc]
      _ = E * F * E := by rw [hQQ]; simp only [F, Matrix.mul_assoc]
  change (A + F) * K * (A + F) = E * (A + F) * E
  calc
    _ = A * K * A + A * (K * F) + (F * K) * A + (F * K) * F := by noncomm_ring
    _ = _ := by rw [hA, hKF, hFK, hAF, hFA, hFF]; simp [mul_add, add_mul]

lemma axial_equation {p m : ℕ}
    (W : Matrix (Fin p) (Fin m) ℝ) (K E : Matrix (Fin p) (Fin p) ℝ)
    (C F S : Matrix (Fin m) (Fin m) ℝ)
    (hEt : Eᵀ = E) (hFt : Fᵀ = F)
    (hEW : E * W = W * F) (hK : Wᵀ * K * W = C)
    (hS : S * C * S = F * S * F) :
    (W * S * Wᵀ) * K * (W * S * Wᵀ) = E * (W * S * Wᵀ) * E := by
  have hWE : Wᵀ * E = F * Wᵀ := by
    simpa only [Matrix.transpose_mul, hEt, hFt, Matrix.transpose_transpose]
      using congrArg Matrix.transpose hEW
  calc
    _ = W * (S * (Wᵀ * K * W) * S) * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = W * (F * S * F) * Wᵀ := by rw [hK, hS]
    _ = (E * W) * S * (Wᵀ * E) := by rw [hEW, hWE]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]


lemma outer_conj {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) (v : Fin m → ℝ) :
    A * vecMulVec v v * Aᵀ = vecMulVec (A *ᵥ v) (A *ᵥ v) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

lemma kernel_complement {p : ℕ} (c : ℝ) (z : Fin p → ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) (hz : P *ᵥ z = z) :
    (1 - c • vecMulVec z z) * (1 - P) = 1 - P ∧
      (1 - P) * (1 - c • vecMulVec z z) = 1 - P := by
  have hQz : (1 - P) *ᵥ z = 0 := by simp only [Matrix.sub_mulVec, Matrix.one_mulVec, hz, sub_self]
  have hQt := (complement_proj hP).2
  have hright : (1 - P) * (1 - c • vecMulVec z z) = 1 - P := by
    simp [mul_sub, Matrix.mul_vecMulVec, hQz]
  refine ⟨?_, hright⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, hQt] using
    congrArg Matrix.transpose hright

lemma identify_core {p m : ℕ} (R P E : Matrix (Fin p) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin m) ℝ) (q : Fin m → ℝ)
    (F S : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosSemidef) (hP : IsOrthProj P) (hrange : range P = range R)
    (hPR : P * R = R) (hRP : R * P = R) (hE : E.PosDef)
    (hEP : E * P = P * E) (hfix : R * H p * R = E * R * E)
    (hW : Wᵀ * W = 1) (hEW : E * W = W * F) (hFt : Fᵀ = F)
    (hz : P *ᵥ ones p = W *ᵥ q) (hq : q ⬝ᵥ q < (p : ℝ))
    (hS : S.PosDef)
    (hSeq : S * (1 - (p : ℝ)⁻¹ • vecMulVec q q) * S = F * S * F) :
    R + E * (1 - P) * E = W * S * Wᵀ + E * (1 - W * Wᵀ) * E := by
  have hRt : Rᵀ = R := by simpa [Matrix.IsHermitian] using hR.isHermitian
  have hEt : Eᵀ = E := by simpa [Matrix.IsHermitian] using hE.isHermitian
  let O := W * Wᵀ
  let A := W * S * Wᵀ
  let z := W *ᵥ q
  let K : Matrix (Fin p) (Fin p) ℝ := 1 - (p : ℝ)⁻¹ • vecMulVec z z
  have hO : IsOrthProj O := by
    constructor
    · dsimp only [O]
      calc
        _ = W * (Wᵀ * W) * Wᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW, Matrix.mul_one]
    · simp [O, Matrix.transpose_mul]
  have hOz : O *ᵥ z = z := by
    dsimp only [O, z]
    have hh : Wᵀ *ᵥ (W *ᵥ q) = q := by
      rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hh]
  have hPz : P *ᵥ z = z := by
    change P *ᵥ (W *ᵥ q) = W *ᵥ q
    rw [← hz, Matrix.mulVec_mulVec, hP.1]
  have hznorm : z ⬝ᵥ z = q ⬝ᵥ q := by
    dsimp only [z]
    rw [dotProduct_comm, transpose_dot W (W *ᵥ q) q,
      Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hp : (0 : ℝ) < p := lt_of_le_of_lt (by
    simpa using dotProduct_star_self_nonneg q) hq
  have hK : K.PosDef := kernel_positive _ _ hp (hznorm ▸ hq)
  have hEO : E * O = O * E := by
    have hWE : Wᵀ * E = F * Wᵀ := by
      simpa only [Matrix.transpose_mul, hEt, hFt, Matrix.transpose_transpose]
        using congrArg Matrix.transpose hEW
    dsimp only [O]
    calc
      E * (W * Wᵀ) = (W * F) * Wᵀ := by rw [← Matrix.mul_assoc, hEW]
      _ = W * (Wᵀ * E) := by rw [hWE, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_assoc]
  have hOA : O * A = A := by
    dsimp only [O, A]
    calc
      _ = W * (Wᵀ * W) * S * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]
  have hAO : A * O = A := by
    dsimp only [O, A]
    calc
      _ = W * S * (Wᵀ * W) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]
  have hA : A.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      using hS.posSemidef.conjTranspose_mul_mul_same Wᵀ
  have hAker (x : Fin p → ℝ) (hx : A *ᵥ x = 0) : O *ᵥ x = 0 := by
    have hh : (Wᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Wᵀ *ᵥ x)) = 0 := by
      have hd := congrArg (fun v => x ⬝ᵥ v) hx
      simpa only [A, ← Matrix.mulVec_mulVec, transpose_dot, dotProduct_zero] using hd
    have hv : Wᵀ *ᵥ x = 0 := by
      by_contra hn
      have ht := hS.dotProduct_mulVec_pos hn
      simp only [star_trivial, hh] at ht
      exact lt_irrefl _ ht
    simp only [O, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hRpos : (R + E * (1 - P) * E).PosDef :=
    positive_extension hR hP hE hEP (kernel_of_range hRt hP hrange)
  have hApos : (A + E * (1 - O) * E).PosDef := positive_extension hA hO hE hEO hAker
  have hKexpand : K = P * H p * P + (1 - P) := by
    have hv : vecMulVec (ones p) (ones p) = onesMat p := by
      ext i j; simp [vecMulVec, ones, onesMat]
    dsimp only [K, z]
    rw [← hz]
    have ho := outer_conj P (ones p)
    rw [hP.2, hv] at ho
    simp only [H, mul_sub, Matrix.mul_smul, mul_one, sub_mul, smul_mul, hP.1, ho]
    abel
  have hRKR : R * K * R = E * R * E := by
    rw [hKexpand]
    calc
      _ = (R * P) * H p * (P * R) + (R - R * P) * R := by noncomm_ring
      _ = _ := by rw [hRP, hPR, sub_self, zero_mul, add_zero, hfix]
  have hWKW : Wᵀ * K * W = 1 - (p : ℝ)⁻¹ • vecMulVec q q := by
    have hWz : Wᵀ *ᵥ z = q := by dsimp only [z]; rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    have ho := outer_conj Wᵀ z
    simp only [Matrix.transpose_transpose, hWz] at ho
    dsimp only [K]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, hW, ho]
  have hAKR : A * K * A = E * A * E :=
    axial_equation W K E _ F S hEt hFt hEW hWKW hSeq
  have heqR := extension_equation R P E K hP hPR hRP hEP
    (kernel_complement _ z P hP hPz).1 (kernel_complement _ z P hP hPz).2 hRKR
  have heqA := extension_equation A O E K hO hOA hAO hEO
    (kernel_complement _ z O hO hOz).1 (kernel_complement _ z O hO hOz).2 hAKR
  exact (FixedPoints.posEq_existsUnique K E hK hE).unique ⟨hRpos, heqR⟩ ⟨hApos, heqA⟩


lemma dir_facts {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsOrthProj P) :
    P *ᵥ Group.dir P = Group.dir P ∧
    Real.sqrt (Group.mean P) • Group.dir P = P *ᵥ ones p ∧
    (0 < Group.mean P → Group.dir P ⬝ᵥ Group.dir P = 1) := by
  have ht := Group.mean_nonneg P
  have hv : P *ᵥ (P *ᵥ ones p) = P *ᵥ ones p := by rw [Matrix.mulVec_mulVec, hP.1]
  constructor
  · simp only [Group.dir, Matrix.mulVec_smul, hv]
  constructor
  · by_cases hzero : Group.mean P = 0
    · have hz : P *ᵥ ones p = 0 := dotProduct_self_eq_zero.mp hzero
      simp [Group.dir_of_mean_eq_zero hzero, hz]
    · simp [Group.dir, smul_smul, Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne ht (Ne.symm hzero))]
  · intro hpos
    have hs := Real.sq_sqrt hpos.le
    have hn : Real.sqrt (Group.mean P) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    simp only [Group.dir, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    change (Real.sqrt (Group.mean P))⁻¹ * ((Real.sqrt (Group.mean P))⁻¹ * Group.mean P) = 1
    field_simp [hn]
    nlinarith [hs]

lemma dir_support {p s : ℕ} (g : Fin p → Fin s) (a : Fin s)
    (P : Matrix (Fin p) (Fin p) ℝ) (hP : Group.SupportedOn g a P)
    (i : Fin p) (hi : g i ≠ a) : Group.dir P i = 0 := by
  have hz (j : Fin p) : P i j = 0 := by
    by_contra hn
    exact hi (hP i j hn).1
  simp [Group.dir, Matrix.mulVec, dotProduct, hz]

lemma sum_core {p : ℕ} (B : Group.Data p) {M : Type*} [AddCommMonoid M]
    (f : Fin B.s → M) (hf : ∀ a, a ∉ B.J → f a = 0) :
    (∑ a, f a) = ∑ k, f (B.coreEmb k) := by
  classical
  symm
  apply Fintype.sum_of_injective B.coreEmb B.coreEmb.injective
  · intro a ha
    apply hf a
    intro hj
    apply ha
    change a ∈ Set.range (B.J.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact hj
  · intro k; rfl

lemma core_mem {p : ℕ} (B : Group.Data p) (k : Fin B.J.card) : B.coreEmb k ∈ B.J := by
  simp [Group.Data.coreEmb]

lemma full_on_core {p : ℕ} (B : Group.Data p) (i j : Fin B.J.card) :
    B.Gfull (B.coreEmb i) (B.coreEmb j) = B.coreG i j := by
  have hh : B.coreEmb i ∈ B.J ∧ B.coreEmb j ∈ B.J := ⟨core_mem B i, core_mem B j⟩
  rw [Group.Data.Gfull, dif_pos hh]
  change B.coreG ((B.J.orderIsoOfFin rfl).symm ((B.J.orderIsoOfFin rfl) i))
    ((B.J.orderIsoOfFin rfl).symm ((B.J.orderIsoOfFin rfl) j)) = _
  simp

noncomputable def axes {p : ℕ} (B : Group.Data p) : Matrix (Fin p) (Fin B.J.card) ℝ :=
  fun i k => Group.dir (B.P (B.coreEmb k)) i

lemma axes_facts {p : ℕ} (B : Group.Data p) (hB : B.Valid) :
    (axes B)ᵀ * axes B = 1 ∧
    (∑ a, B.P a) *ᵥ ones p = axes B *ᵥ Core.q B.coreT ∧
    Core.q B.coreT ⬝ᵥ Core.q B.coreT = ∑ a, Group.mean (B.P a) ∧
    (∑ a, vecMulVec (Group.dir (B.P a)) (Group.dir (B.P a))) = axes B * (axes B)ᵀ ∧
    (∑ a, ∑ b, B.Gfull a b • vecMulVec (Group.dir (B.P a)) (Group.dir (B.P b))) =
      axes B * B.coreG * (axes B)ᵀ := by
  classical
  have ht (k : Fin B.J.card) : 0 < Group.mean (B.P (B.coreEmb k)) := by
    have hh := core_mem B k
    simpa [Group.Data.J] using hh
  have hd0 (a : Fin B.s) (ha : a ∉ B.J) : Group.dir (B.P a) = 0 :=
    Group.dir_of_mean_eq_zero ((B.not_mem_J_iff a).mp ha)
  have hdot (a b : Fin B.s) (hab : a ≠ b) :
      Group.dir (B.P a) ⬝ᵥ Group.dir (B.P b) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : B.grp i = a
    · have hb : B.grp i ≠ b := by simpa [hi] using hab
      rw [dir_support B.grp b (B.P b) (hB.1 b).2.1 i hb, mul_zero]
    · rw [dir_support B.grp a (B.P a) (hB.1 a).2.1 i hi, zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    change Group.dir (B.P (B.coreEmb i)) ⬝ᵥ Group.dir (B.P (B.coreEmb j)) = (1 : Matrix _ _ ℝ) i j
    by_cases hij : i = j
    · subst j
      rw [(dir_facts _ (hB.1 _).1).2.2 (ht i)]
      simp
    · rw [hdot _ _ (fun hh => hij (B.coreEmb.injective hh))]
      simp [hij]
  · rw [Matrix.sum_mulVec]
    have hh := sum_core B (fun a => B.P a *ᵥ ones p) (by
      intro a ha
      exact dotProduct_self_eq_zero.mp ((B.not_mem_J_iff a).mp ha))
    rw [hh]
    ext i
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    have he := congrFun (dir_facts _ (hB.1 (B.coreEmb k)).1).2.1 i
    simpa only [Pi.smul_apply, smul_eq_mul, axes, Core.q, Group.Data.coreT, Matrix.mulVec, dotProduct, mul_comm] using he.symm
  · change (∑ k, Real.sqrt (B.coreT k) * Real.sqrt (B.coreT k)) = _
    rw [sum_core B (fun a => Group.mean (B.P a)) (fun a ha => (B.not_mem_J_iff a).mp ha)]
    apply Finset.sum_congr rfl
    intro k _
    exact Real.mul_self_sqrt (ht k).le
  · rw [sum_core B _ (by intro a ha; simp [hd0 a ha])]
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, axes, Matrix.vecMulVec]
  · rw [sum_core B _ (by intro a ha; simp [hd0 a ha])]
    have hreindex (a : Fin B.s) :
        (∑ b, B.Gfull a b • vecMulVec (Group.dir (B.P a)) (Group.dir (B.P b))) =
          ∑ k, B.Gfull a (B.coreEmb k) • vecMulVec (Group.dir (B.P a))
            (Group.dir (B.P (B.coreEmb k))) :=
      sum_core B _ (by intro b hb; simp [hd0 b hb])
    simp_rw [hreindex, full_on_core]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
      Matrix.mul_apply, Matrix.transpose_apply, axes, Finset.sum_mul, Matrix.of_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring


lemma supported_scale {p : ℕ} (B : Group.Data p) (R : Matrix (Fin p) (Fin p) ℝ)
    (hrow : ∀ a i, B.grp i = a → rowLen R i = B.d a)
    (a : Fin B.s) (M : Matrix (Fin p) (Fin p) ℝ)
    (hM : Group.SupportedOn B.grp a M) :
    D R * M * D R = (B.d a ^ 2) • M := by
  ext i j
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hm : M i j = 0
  · simp [hm]
  · obtain ⟨hi, hj⟩ := hM i j hm
    rw [hrow a i hi, hrow a j hj]
    ring

lemma outer_supported {p : ℕ} (B : Group.Data p) (hB : B.Valid) (a : Fin B.s) :
    Group.SupportedOn B.grp a (vecMulVec (Group.dir (B.P a)) (Group.dir (B.P a))) := by
  intro i j hij
  constructor
  · by_contra hn
    exact hij (by simp [Matrix.vecMulVec, dir_support B.grp a _ (hB.1 a).2.1 i hn])
  · by_contra hn
    exact hij (by simp [Matrix.vecMulVec, dir_support B.grp a _ (hB.1 a).2.1 j hn])

lemma assembled_formula {p : ℕ} (B : Group.Data p) (hB : B.Valid)
    (R P : Matrix (Fin p) (Fin p) ℝ) (hsum : ∑ a, B.P a = P)
    (hrow : ∀ a i, B.grp i = a → rowLen R i = B.d a) :
    B.R = D R * (P - axes B * (axes B)ᵀ) * D R + axes B * B.coreG * (axes B)ᵀ := by
  obtain ⟨_, _, _, houters, hcore⟩ := axes_facts B hB
  have hscale (a : Fin B.s) :
      (B.d a ^ 2) • (B.P a - vecMulVec (Group.dir (B.P a)) (Group.dir (B.P a))) =
        D R * (B.P a - vecMulVec (Group.dir (B.P a)) (Group.dir (B.P a))) * D R := by
    rw [Matrix.mul_sub, Matrix.sub_mul,
      supported_scale B R hrow a _ (hB.1 a).2.1,
      supported_scale B R hrow a _ (outer_supported B hB a), smul_sub]
  unfold Group.Data.R
  simp_rw [hscale]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, Finset.sum_sub_distrib, hsum, houters, hcore]

lemma axes_row_lengths {p : ℕ} (B : Group.Data p) (hB : B.Valid)
    (R : Matrix (Fin p) (Fin p) ℝ)
    (hrow : ∀ a i, B.grp i = a → rowLen R i = B.d a) :
    D R * axes B = axes B * diagonal (fun k => B.d (B.coreEmb k)) := by
  ext i k
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, axes]
  by_cases hi : B.grp i = B.coreEmb k
  · rw [hrow _ i hi, mul_comm]
  · rw [dir_support _ _ _ (hB.1 _).2.1 i hi]
    simp

lemma assembled_diagonal {p : ℕ} (B : Group.Data p) (hB : B.Valid)
    (a : Fin B.s) (i : Fin p) (hi : B.grp i = a) :
    B.R i i = B.d a ^ 2 * (B.P a i i - Group.dir (B.P a) i ^ 2) +
      B.Gfull a a * Group.dir (B.P a) i ^ 2 := by
  classical
  have hdir (b : Fin B.s) (hb : b ≠ a) : Group.dir (B.P b) i = 0 :=
    dir_support _ _ _ (hB.1 b).2.1 i (by simpa [hi] using Ne.symm hb)
  have hentry (b : Fin B.s) (hb : b ≠ a) : B.P b i i = 0 := by
    by_contra hn
    exact hb (((hB.1 b).2.1 i i hn).1.symm.trans hi)
  simp only [Group.Data.R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · ring
      · intro b _ hb; simp [hdir b hb]
      · simp
    · intro b _ hb; simp [hdir b hb]
    · simp
  · intro b _ hb; simp [hdir b hb, hentry b hb]
  · simp


lemma reconstruct {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (P : Matrix (Fin p) (Fin p) ℝ)
    (hP : IsOrthProj P) (hrange : range P = range R)
    (hPR : P * R = R) (hRP : R * P = R)
    (B : Group.Data p) (hB : B.Valid)
    (hrow : ∀ a i, B.grp i = a → rowLen R i = B.d a)
    (hsum : ∑ a, B.P a = P) : B.R = R := by
  classical
  obtain ⟨hW, hz, hnorm, _, _⟩ := axes_facts B hB
  rw [hsum] at hz
  have hq : Core.q B.coreT ⬝ᵥ Core.q B.coreT < (p : ℝ) := hnorm.trans_lt hB.2.2
  have hp : (0 : ℝ) < p := lt_of_le_of_lt (by
    simpa using dotProduct_star_self_nonneg (Core.q B.coreT)) hq
  let F : Matrix (Fin B.J.card) (Fin B.J.card) ℝ := diagonal fun k => B.d (B.coreEmb k)
  have hE0 : Core.E B.coreAlpha = F := by
    ext i j
    simp only [Core.E, Group.Data.coreAlpha, F]
    congr 2
    funext k
    exact Real.sqrt_sq (hB.2.1 _).le
  have hF : F.PosDef := Matrix.posDef_diagonal_iff.mpr (fun k => hB.2.1 _)
  have hK : (Core.K0 p B.coreT).PosDef := by
    simpa only [Core.K0, Core.K, one_div] using kernel_positive (p : ℝ) (Core.q B.coreT) hp hq
  have hex := FixedPoints.posEq_existsUnique (Core.K0 p B.coreT) (Core.E B.coreAlpha)
    hK (hE0.symm ▸ hF)
  have hG : B.coreG.PosDef ∧
      B.coreG * Core.K0 p B.coreT * B.coreG = Core.E B.coreAlpha * B.coreG * Core.E B.coreAlpha := by
    unfold Group.Data.coreG Core.G
    rw [dif_pos hex]
    exact Classical.choose_spec hex.exists
  have hD : (D R).PosDef := Matrix.posDef_diagonal_iff.mpr (fun i =>
    FixedPoints.Goal.every_d_i_is_positive_on p (by have := i.isLt; omega) R hR.1 i)
  have hseq : B.coreG * (1 - (p : ℝ)⁻¹ • vecMulVec (Core.q B.coreT) (Core.q B.coreT)) * B.coreG =
      F * B.coreG * F := by
    simpa only [Core.K0, Core.K, one_div, hE0] using hG.2
  have heq := identify_core R P (D R) (axes B) (Core.q B.coreT) F B.coreG
    hR.1.1 hP hrange hPR hRP hD (FixedPoints.D_comm_rangeProj hR P hP hrange)
    hR.2 hW (axes_row_lengths B hB R hrow) (by simp [F]) hz hq hG.1 hseq
  rw [assembled_formula B hB R P hsum hrow]
  simp only [mul_sub, sub_mul, mul_one] at heq ⊢
  ext i j
  have hij := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) heq
  simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
  linarith

theorem solution :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ},
  R ∈ FixedPointSet p →
    ∃ B : Group.Data p,
      B.GroupedByRowLength R ∧ R.rank = ∑ a : Fin B.s, (B.P a).rank := by
  intro p R hR
  obtain ⟨P, hP, hPR, hleft, hright⟩ := spectral_projection R hR.1.1.isHermitian
  obtain ⟨B, hB, hd, hrow, hsum, hrank⟩ := grouped_projection hR P hP hPR hleft
  have heq := reconstruct hR P hP hPR hleft hright B hB hrow hsum
  refine ⟨B, ⟨⟨hB, heq, ?_⟩, hd, hrow⟩, hrank⟩
  intro a i hi
  rw [← assembled_diagonal B hB a i hi, heq]
  exact hR.1.2.1 i

end FixedPoints.Proofs.Normal.every_fixed_point_has_the_normal
