import FixedPoints.Defs
import FixedPoints.Cards.Core.G_diag_bounds
import FixedPoints.Cards.Core.G_analytic
open Filter
open scoped Topology
open FixedPoints.PartialCoreFinite
namespace FixedPoints.Proofs.PartialCoreFinite.linear_convergence_rate_of_the_outer

lemma parameters {p m : ℕ} (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ)) :
    0 < Core.eps p t ∧
    0 < (1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t)) ∧
    ∀ i, 0 < 1 + t i / ((p : ℝ) - ∑ j, t j) := by
  have he := (FixedPoints.Proofs.Core.G_loewner_bounds.kernel_bounds p t ht hs).1
  refine ⟨he, div_pos (by linarith) (mul_pos (by norm_num) (Real.sqrt_pos.mpr he)), ?_⟩
  intro i
  have hq := div_pos (ht i) (sub_pos.mpr hs)
  linarith

lemma rate_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : ℝ) (κ d : ι → ℝ) (hμ : 0 ≤ μ) (hκ : ∀ i, 0 < κ i)
    (hfull : ∀ i, μ * κ i < d i) :
    sSup (Set.range (fun i => κ i * (1 + μ) / (d i + κ i))) < 1 := by
  apply (Set.finite_range _).csSup_lt_iff (Set.range_nonempty _)|>.mpr
  rintro _ ⟨i, rfl⟩
  have hd : 0 < d i := (mul_nonneg hμ (hκ i).le).trans_lt (hfull i)
  apply (div_lt_one (add_pos hd (hκ i))).mpr
  nlinarith [hfull i]

lemma iterates_pos {p m : ℕ} (t n r α : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (hα : ∀ i, 0 < α i) :
    ∀ j i, 0 < ((Core.T (Core.K0 p t) n r)^[j] α) i := by
  intro j
  induction j with
  | zero => simpa using hα
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro i
    apply div_pos (mul_pos (hn i) (ih i))
    have hg := (FixedPoints.Core.G_diag_bounds t _ ht hs ih i).1
    have hm := mul_nonneg (sub_nonneg.mpr (hr i)) (ih i).le
    exact add_pos_of_nonneg_of_pos hm ((ih i).trans_le hg)


open Matrix
open scoped MatrixOrder Matrix.Norms.Elementwise

lemma linearized_nonneg {m : ℕ} [NeZero m]
    (K D X W : Matrix (Fin m) (Fin m) ℝ)
    (hK : K.PosDef) (hD : D.PosDef) (hX : X.PosDef) (hW : W.IsHermitian)
    (heq : X * K * X = D * X * D)
    (hL : 0 ≤ W * K * X + X * K * W - D * W * D) : 0 ≤ W := by
  let f : ℝ → selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := fun s =>
    ⟨X + s • W, hX.isHermitian.add (by
      change star (s • W) = s • W
      rw [star_smul, star_trivial, show star W = W from hW])⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    fun_prop
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, (X + s • W).PosDef :=
    hc.continuousAt.tendsto.eventually
      (FixedPoints.Proofs.Core.G_analytic.posDef_near (f 0) (by simpa [f] using hX))
  have hp : ∀ᶠ s : ℝ in 𝓝[Set.Ioi 0] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hpos⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hp).exists
  have hid : (X + s • W) * K * (X + s • W) - D * (X + s • W) * D =
      s • (W * K * X + X * K * W - D * W * D) +
      (s * s) • (W * K * W) := by
    calc
      _ = (X * K * X - D * X * D) +
          s • (W * K * X + X * K * W - D * W * D) +
          (s * s) • (W * K * W) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
        module
      _ = _ := by rw [heq, sub_self, zero_add]
  have hsup : D * (X + s • W) * D ≤ (X + s • W) * K * (X + s • W) := by
    rw [← sub_nonneg, hid]
    apply add_nonneg (smul_nonneg hpos.le hL)
    have hquad := hK.posSemidef.mul_mul_conjTranspose_same W
    rw [hW.eq] at hquad
    exact smul_nonneg (mul_self_nonneg s) hquad.nonneg
  have hcomp := FixedPoints.Proofs.Core.G_loewner_bounds.riccati_compare
    K D X (X + s • W) hK hD hX hs heq.le hsup
  have hw : 0 ≤ s • W := by simpa only [le_add_iff_nonneg_right] using hcomp
  have hi := smul_nonneg (inv_nonneg.mpr hpos.le) hw
  simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using hi

lemma real_mul_nonneg {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : Commute A B) : 0 ≤ A * B :=
  Commute.mul_nonneg ha hb hc

lemma quadratic_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (a b : ℝ)
    (hM : M.IsHermitian) (hl : a • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ M)
    (hu : M ≤ b • (1 : Matrix (Fin m) (Fin m) ℝ)) (v : Fin m → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) + a * b * (v ⬝ᵥ v) ≤ (a + b) * (v ⬝ᵥ (M *ᵥ v)) := by
  have hp := real_mul_nonneg (M - a • 1) (b • 1 - M)
    (sub_nonneg.mpr hl) (sub_nonneg.mpr hu) (by
      change (M - a • 1) * (b • 1 - M) = (b • 1 - M) * (M - a • 1)
      simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
      module)
  have h := hp.posSemidef.dotProduct_mulVec_nonneg v
  have hv : v ⬝ᵥ (M *ᵥ (M *ᵥ v)) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_mulVec, ← vecMul_transpose]
    have ht : Mᵀ = M := by simpa using hM.eq
    rw [ht]
  simp only [star_trivial, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
    one_mul, mul_one, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  rw [← mulVec_mulVec, hv] at h
  nlinarith

lemma scalar_angle_bound (e A B C J N : ℝ)
    (he : 0 < e) (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hquad : C + e * A ≤ (e + 1) * B)
    (hcs : J ^ 2 ≤ N ^ 2 * A * C) :
    |J| ≤ ((1 + e) / (2 * Real.sqrt e)) * N * B := by
  have hkant : 4 * e * (A * C) ≤ (e + 1) ^ 2 * B ^ 2 := by
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hquad),
      sq_nonneg ((e + 1) * B - 2 * e * A)]
  have hsq : (2 * Real.sqrt e * |J|) ^ 2 ≤ ((1 + e) * N * B) ^ 2 := calc
    _ = (4 * e) * J ^ 2 := by rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt he.le]; ring
    _ ≤ (4 * e) * (N ^ 2 * A * C) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = N ^ 2 * (4 * e * (A * C)) := by ring
    _ ≤ N ^ 2 * ((e + 1) ^ 2 * B ^ 2) := mul_le_mul_of_nonneg_left hkant (sq_nonneg N)
    _ = _ := by ring
  have hright : 0 ≤ (1 + e) * N * B := by positivity
  have hlinear : 2 * Real.sqrt e * |J| ≤ (1 + e) * N * B := by nlinarith
  have hh : |J| ≤ ((1 + e) * N * B) / (2 * Real.sqrt e) :=
    (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr he))).mpr (by nlinarith [hlinear])
  convert hh using 1
  ring

lemma diagonal_angle_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (e : ℝ) (he : 0 < e) (hM : M.IsHermitian)
    (hl : e • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ M)
    (hu : M ≤ (1 : Matrix (Fin m) (Fin m) ℝ)) (x v : Fin m → ℝ) :
    |(fun i => x i * v i) ⬝ᵥ (M *ᵥ v)| ≤
      ((1 + e) / (2 * Real.sqrt e)) * ‖x‖ * (v ⬝ᵥ (M *ᵥ v)) := by
  have hq := quadratic_bound M e 1 hM hl (by simpa using hu) v
  have hpos : 0 ≤ M := (smul_nonneg he.le zero_le_one).trans hl
  have hB : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
    simpa using hpos.posSemidef.dotProduct_mulVec_nonneg v
  have hA : 0 ≤ v ⬝ᵥ v := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hC : 0 ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsum : (∑ i, (x i * v i) ^ 2) ≤ ‖x‖ ^ 2 * (v ⬝ᵥ v) := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hx : |x i| ≤ ‖x‖ := by simpa using norm_le_pi_norm x i
    have hxsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxsq) (sq_nonneg (v i))]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => x i * v i) (M *ᵥ v)
  have hcs : ((fun i => x i * v i) ⬝ᵥ (M *ᵥ v)) ^ 2 ≤
      ‖x‖ ^ 2 * (v ⬝ᵥ v) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
    calc
      _ ≤ (∑ i, (x i * v i) ^ 2) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
        simpa only [dotProduct, pow_two] using hc
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hC
  exact scalar_angle_bound e _ _ _ _ _ he hA hB (norm_nonneg x) (by simpa using hq) hcs

lemma diag_mv {m : ℕ} (x y : Fin m → ℝ) : diagonal x *ᵥ y = x * y := by
  ext i
  exact mulVec_diagonal x y i

lemma jordan_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (e : ℝ) (he : 0 < e) (hM : M.IsHermitian)
    (hl : e • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ M)
    (hu : M ≤ (1 : Matrix (Fin m) (Fin m) ℝ)) (x : Fin m → ℝ) :
    (1 / 2 : ℝ) • (diagonal x * M + M * diagonal x) ≤
      (((1 + e) / (2 * Real.sqrt e)) * ‖x‖) • M := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · have hd : (diagonal x).IsHermitian := isHermitian_diagonal x
    have ha : (diagonal x * M + M * diagonal x).IsHermitian := by
      change star (diagonal x * M + M * diagonal x) = diagonal x * M + M * diagonal x
      simp only [star_add, Matrix.star_mul, show star M = M from hM,
        show star (diagonal x) = diagonal x from hd]
      exact add_comm ..
    change star ((((1 + e) / (2 * Real.sqrt e)) * ‖x‖) • M - (1 / 2 : ℝ) • (diagonal x * M + M * diagonal x)) = _
    simp only [star_sub, star_smul, star_trivial, show star M = M from hM,
      show star (diagonal x * M + M * diagonal x) = _ from ha]
  · intro v
    have h := (le_abs_self _).trans (diagonal_angle_bound M e he hM hl hu x v)
    have ht : Mᵀ = M := by simpa using hM.eq
    have hx : v ⬝ᵥ (M *ᵥ (diagonal x *ᵥ v)) =
        (fun i => x i * v i) ⬝ᵥ (M *ᵥ v) := by
      rw [dotProduct_mulVec, ← vecMul_transpose M, ht, dotProduct_comm]
      simp only [diag_mv, Pi.mul_def]
    simp only [star_trivial, sub_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec,
      diag_mv, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
    have hx' : v ⬝ᵥ (M *ᵥ (x * v)) = (x * v) ⬝ᵥ (M *ᵥ v) := by simpa only [diag_mv, Pi.mul_def] using hx
    rw [hx']
    have hx'' : v ⬝ᵥ (x * (M *ᵥ v)) = (x * v) ⬝ᵥ (M *ᵥ v) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.mul_apply]
      ring
    rw [hx'']
    change 0 ≤ _ - 1 / 2 * (_ + _)
    simp only [Pi.mul_def] at *
    linarith

lemma relative_jordan_bound {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) (e : ℝ) (he : 0 < e)
    (hG : G.IsHermitian) (hl : diagonal (fun i => d i ^ 2) ≤ G)
    (hu : G ≤ e⁻¹ • diagonal (fun i => d i ^ 2)) (x : Fin m → ℝ) :
    (1 / 2 : ℝ) • (diagonal x * G + G * diagonal x) ≤
      (((1 + e) / (2 * Real.sqrt e)) * ‖x‖) • G := by
  let A := diagonal d
  let B := diagonal (fun i => (d i)⁻¹)
  let M := e • (B * G * B)
  have hsB : star B = B := isHermitian_diagonal _
  have hn (i) : d i ≠ 0 := (hd i).ne'
  have hid : B * diagonal (fun i => d i ^ 2) * B = 1 := by
    dsimp only [B]
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    have hv : (fun i => (d i)⁻¹ * d i ^ 2 * (d i)⁻¹) = (fun _ => 1) := by
      funext i
      field_simp [hn i]
    rw [hv, diagonal_one]
  have hML : e • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ M := by
    have h := star_right_conjugate_le_conjugate hl B
    rw [hsB, hid] at h
    exact smul_le_smul_of_nonneg_left h he.le
  have hMU : M ≤ (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h := star_right_conjugate_le_conjugate hu B
    rw [hsB, mul_smul_comm, smul_mul_assoc, hid] at h
    have hh := smul_le_smul_of_nonneg_left h he.le
    simpa only [smul_smul, mul_inv_cancel₀ he.ne', one_smul] using hh
  have hMs : M.IsHermitian := by
    change star M = M
    simp only [M, star_smul, star_trivial, Matrix.star_mul, hsB, show star G = G from hG,
      mul_assoc]
  let c := ((1 + e) / (2 * Real.sqrt e)) * ‖x‖
  have hj := jordan_bound M e he hMs hML hMU x
  have h := hj.mul_mul_conjTranspose_same A
  have hid' : A * (c • M - (1 / 2 : ℝ) • (diagonal x * M + M * diagonal x)) * A =
      e • (c • G - (1 / 2 : ℝ) • (diagonal x * G + G * diagonal x)) := by
    ext i j
    simp only [A, M, B, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [hn i, hn j]
  rw [show Aᴴ = A by simp [A], hid'] at h
  have hh := smul_nonneg (inv_nonneg.mpr he.le) h.nonneg
  simpa only [smul_smul, inv_mul_cancel₀ he.ne', one_smul, sub_nonneg] using hh

lemma linearized_upper {m : ℕ} [NeZero m]
    (K D G Z R : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (hK : K.PosDef) (hD : D.PosDef) (hG : G.PosDef) (hZ : Z.IsHermitian)
    (heq : G * K * G = D * G * D)
    (hlin : Z * K * G + G * K * Z - D * Z * D = R)
    (hR : R ≤ c • (D * G * D)) : Z ≤ c • G := by
  apply sub_nonneg.mp
  apply linearized_nonneg K D G (c • G - Z) hK hD hG
  · change star (c • G - Z) = c • G - Z
    simp only [star_sub, star_smul, star_trivial,
      show star G = G from hG.isHermitian, show star Z = Z from hZ]
  · exact heq
  · have hid : (c • G - Z) * K * G + G * K * (c • G - Z) - D * (c • G - Z) * D =
        c • (D * G * D) - R := by
      calc
        _ = c • (G * K * G + G * K * G - D * G * D) -
            (Z * K * G + G * K * Z - D * Z * D) := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
          module
        _ = _ := by rw [hlin, heq, add_sub_cancel_left]
    rw [hid]
    exact sub_nonneg.mpr hR

lemma core_derivative_bound {p m : ℕ} [NeZero m]
    (t α x : Fin m → ℝ) (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hα : ∀ i, 0 < α i) (Z : Matrix (Fin m) (Fin m) ℝ) (hZ : Z.IsHermitian)
    (hlin : Z * Core.K0 p t * Core.G (Core.K0 p t) α +
      Core.G (Core.K0 p t) α * Core.K0 p t * Z - Core.E α * Z * Core.E α =
      Core.E α * ((1 / 2 : ℝ) • (diagonal x * Core.G (Core.K0 p t) α +
        Core.G (Core.K0 p t) α * diagonal x)) * Core.E α) :
    ∀ i, |Z i i| ≤ ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
      ‖x‖ * Core.G (Core.K0 p t) α i i := by
  obtain ⟨he, hK, _, _⟩ := FixedPoints.Proofs.Core.G_loewner_bounds.kernel_bounds p t ht hs
  obtain ⟨hG, heq⟩ := FixedPoints.Proofs.Core.deficit_formula.core_spec _ α hK hα
  obtain ⟨hl, hu⟩ := FixedPoints.Core.G_loewner_bounds p t α ht hs hα
  have hd : ∀ i, 0 < Real.sqrt (α i) := fun i => Real.sqrt_pos.mpr (hα i)
  have hD : (Core.E α).PosDef := PosDef.diagonal hd
  have hb (y : Fin m → ℝ) := relative_jordan_bound _ (fun i => Real.sqrt (α i)) hd
    (Core.eps p t) he hG.isHermitian
    (by simpa only [Real.sq_sqrt (hα _).le] using hl)
    (by simpa only [Real.sq_sqrt (hα _).le] using hu) y
  have upper (W : Matrix (Fin m) (Fin m) ℝ) (hw : W.IsHermitian) (y : Fin m → ℝ)
      (h : W * Core.K0 p t * Core.G (Core.K0 p t) α +
        Core.G (Core.K0 p t) α * Core.K0 p t * W - Core.E α * W * Core.E α =
        Core.E α * ((1 / 2 : ℝ) • (diagonal y * Core.G (Core.K0 p t) α +
          Core.G (Core.K0 p t) α * diagonal y)) * Core.E α) :
      W ≤ (((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) * ‖y‖) •
        Core.G (Core.K0 p t) α := by
    apply linearized_upper _ _ _ W _ _ hK hD hG hw heq h
    have hcon := star_right_conjugate_le_conjugate (hb y) (Core.E α)
    simpa only [show star (Core.E α) = Core.E α from hD.isHermitian,
      mul_smul_comm, smul_mul_assoc] using hcon
  have hupper := upper Z hZ x hlin
  have hlower := upper (-Z) hZ.neg (-x) (by
    calc
      _ = -(Z * Core.K0 p t * Core.G (Core.K0 p t) α +
        Core.G (Core.K0 p t) α * Core.K0 p t * Z - Core.E α * Z * Core.E α) := by
          simp only [neg_mul, mul_neg]; abel
      _ = _ := by
        rw [hlin]
        ext i j
        simp only [Core.E, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
          Matrix.neg_apply, Matrix.add_apply, Pi.neg_apply]
        ring)
  intro i
  have hu := hupper.diag_nonneg (i := i)
  have hl := hlower.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, norm_neg] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩


lemma mat_deriv_mul {m : ℕ} {f g : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {f' g' : Matrix (Fin m) (Fin m) ℝ} {u : ℝ}
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun s => f s * g s) (f' * g u + f u * g') u := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) l).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg l) j))
  simpa only [mul_apply, Matrix.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using h

lemma diag_deriv {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {u : ℝ}
    (hf : HasDerivAt f f' u) :
    HasDerivAt (fun s => diagonal (f s)) (diagonal f') u := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : i = j
  · subst j
    simpa only [diagonal_apply_eq] using hasDerivAt_pi.mp hf i
  · simpa only [diagonal_apply_ne _ h] using hasDerivAt_const u (0 : ℝ)

lemma core_path_derivative {p m : ℕ} [NeZero m] (t a x : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ)) (u : ℝ) :
    ∃ Z : Matrix (Fin m) (Fin m) ℝ,
      HasDerivAt (fun s => Core.G (Core.K0 p t) (fun i => Real.exp (a i + s * x i))) Z u ∧
      ∀ i, |Z i i| ≤ ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
        ‖x‖ * Core.G (Core.K0 p t) (fun i => Real.exp (a i + u * x i)) i i := by
  let α : ℝ → Fin m → ℝ := fun s i => Real.exp (a i + s * x i)
  let D : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s => Core.E (α s)
  let G : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s => Core.G (Core.K0 p t) (α s)
  have hα (s i) : 0 < α s i := Real.exp_pos _
  have hαd : HasDerivAt α (fun i => α u i * x i) u := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [α, id_eq, one_mul] using
      (((hasDerivAt_id u).mul_const (x i)).const_add (a i)).exp
  have hK := (FixedPoints.Proofs.Core.G_loewner_bounds.kernel_bounds p t ht hs).2.1
  have hg : DifferentiableAt ℝ G u := by
    exact (FixedPoints.Core.G_analytic ⟨Core.K0 p t, hK.isHermitian⟩ (α u) hK (hα u)).differentiableAt.comp u
      ((differentiableAt_const (c := (⟨Core.K0 p t, hK.isHermitian⟩ : selfAdjoint _))).prodMk
        hαd.differentiableAt)
  let Z := deriv G u
  have hGd : HasDerivAt G Z u := hg.hasDerivAt
  have hDd : HasDerivAt D ((1 / 2 : ℝ) • (diagonal x * D u)) u := by
    have hv : HasDerivAt (fun s i => Real.sqrt (α s i))
        (fun i => (1 / 2 : ℝ) * x i * Real.sqrt (α u i)) u := by
      apply hasDerivAt_pi.mpr
      intro i
      convert (hasDerivAt_pi.mp hαd i).sqrt (hα u i).ne' using 1
      have hn : Real.sqrt (α u i) ≠ 0 := (Real.sqrt_pos.mpr (hα u i)).ne'
      field_simp
      rw [Real.sq_sqrt (hα u i).le]
    change HasDerivAt (fun s => diagonal (fun i => Real.sqrt (α s i))) _ u
    convert diag_deriv hv using 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, Core.E, diagonal_mul_diagonal, mul_assoc]
    · simp [D, Core.E, diagonal_mul_diagonal, hij]
  have hspec (s) := FixedPoints.Proofs.Core.deficit_formula.core_spec _ (α s) hK (hα s)
  have hZ : Z.IsHermitian := by
    apply IsHermitian.ext_iff.mpr
    intro i j
    have he : (fun s => G s j i) = (fun s => G s i j) := by
      funext s
      simpa only [star_trivial] using (hspec s).1.isHermitian.apply i j
    have hij := hasDerivAt_pi.mp (hasDerivAt_pi.mp hGd i) j
    have hji := hasDerivAt_pi.mp (hasDerivAt_pi.mp hGd j) i
    rw [he] at hji
    simpa only [star_trivial] using hji.unique hij
  have hleft := mat_deriv_mul (mat_deriv_mul hGd (hasDerivAt_const u (Core.K0 p t))) hGd
  have hright := mat_deriv_mul (mat_deriv_mul hDd hGd) hDd
  have hfun : (fun s => G s * Core.K0 p t * G s) = (fun s => D s * G s * D s) :=
    funext fun s => (hspec s).2
  rw [hfun] at hleft
  have hdeq := hleft.unique hright
  have hlin : Z * Core.K0 p t * G u + G u * Core.K0 p t * Z - D u * Z * D u =
      D u * ((1 / 2 : ℝ) • (diagonal x * G u + G u * diagonal x)) * D u := by
    simp only [mul_zero, add_zero] at hdeq
    rw [hdeq]
    ext i j
    simp only [D, Core.E, diagonal_mul_diagonal, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
      mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    ring
  exact ⟨Z, hGd, core_derivative_bound t (α u) x ht hs (hα u) Z hZ hlin⟩

lemma kernel_inv_diag {p m : ℕ} (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ)) (i : Fin m) :
    (Core.K0 p t)⁻¹ i i = 1 + t i / ((p : ℝ) - ∑ j, t j) := by
  have hp : 0 < (p : ℝ) := (Finset.sum_nonneg (fun j _ => (ht j).le)).trans_lt hs
  have hd : (p : ℝ) - ∑ j, t j ≠ 0 := (sub_pos.mpr hs).ne'
  let J := vecMulVec (Core.q t) (Core.q t)
  have hq : Core.q t ⬝ᵥ Core.q t = ∑ j, t j := by
    apply Finset.sum_congr rfl
    intro j _
    exact Real.mul_self_sqrt (ht j).le
  have hJJ : J * J = (∑ j, t j) • J := by
    simp only [J, vecMulVec_mul_vecMulVec, hq]
    ext j l
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinv : (Core.K0 p t)⁻¹ = 1 + ((p : ℝ) - ∑ j, t j)⁻¹ • J := by
    apply inv_eq_left_inv
    change (1 + ((p : ℝ) - ∑ j, t j)⁻¹ • J) * (1 - (1 / (p : ℝ)) • J) = 1
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      hJJ, smul_smul]
    have hc : ((p : ℝ) - ∑ j, t j)⁻¹ - 1 / (p : ℝ) -
        ((p : ℝ) - ∑ j, t j)⁻¹ * (1 / (p : ℝ)) * (∑ j, t j) = 0 := by
      field_simp
      ring
    linear_combination (norm := module) hc • J
  rw [hinv]
  simp only [Matrix.add_apply, one_apply_eq, Matrix.smul_apply, smul_eq_mul, J, vecMulVec_apply,
    Core.q, Real.mul_self_sqrt (ht i).le]
  ring

lemma sharp_bound {p m : ℕ} (t α : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ)) (hα : ∀ i, 0 < α i) (i : Fin m) :
    Core.G (Core.K0 p t) α i i ≤ α i * (1 + t i / ((p : ℝ) - ∑ j, t j)) := by
  obtain ⟨h, hnonneg⟩ := FixedPoints.Core.deficit_formula t α ht hs hα i
  rw [kernel_inv_diag t ht hs i] at h
  linarith

lemma scalar_outer_bound (a g κ μ d x z N : ℝ)
    (ha : 0 < a) (hg : 0 < g) (hκ : 0 < κ) (hμ : 0 ≤ μ) (hd : 0 ≤ d)
    (hN : 0 ≤ N) (hx : |x| ≤ N) (hz : |z| ≤ μ * N * g) (hbound : g ≤ a * κ) :
    |(g * x - z) / (d * a + g)| ≤ κ * (1 + μ) / (d + κ) * N := by
  have hden : 0 < d * a + g := add_pos_of_nonneg_of_pos (mul_nonneg hd ha.le) hg
  have hden' : 0 < d + κ := add_pos_of_nonneg_of_pos hd hκ
  have hratio : g / (d * a + g) ≤ κ / (d + κ) := by
    apply (div_le_div_iff₀ hden hden').mpr
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hbound)]
  have hnum : |g * x - z| ≤ g * (1 + μ) * N := calc
    _ ≤ |g * x| + |z| := abs_sub _ _
    _ = g * |x| + |z| := by rw [abs_mul, abs_of_pos hg]
    _ ≤ g * N + μ * N * g := add_le_add (mul_le_mul_of_nonneg_left hx hg.le) hz
    _ = _ := by ring
  calc
    _ = |g * x - z| / (d * a + g) := by rw [abs_div, abs_of_pos hden]
    _ ≤ (g * (1 + μ) * N) / (d * a + g) := div_le_div_of_nonneg_right hnum hden.le
    _ = (g / (d * a + g)) * ((1 + μ) * N) := by ring
    _ ≤ (κ / (d + κ)) * ((1 + μ) * N) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

noncomputable def logmap {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (n r a : Fin m → ℝ) : Fin m → ℝ :=
  fun i => Real.log (Core.T K n r (fun j => Real.exp (a j)) i)

lemma outer_pos {p m : ℕ} (t n r α : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (hα : ∀ i, 0 < α i) (i : Fin m) :
    0 < Core.T (Core.K0 p t) n r α i := by
  exact iterates_pos t n r α ht hs hn hr hα 1 i

lemma outer_path_derivative {p m : ℕ} [NeZero m] (t n r a x : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (u : ℝ) (i : Fin m) :
    ∃ v : ℝ,
      HasDerivAt (fun s => logmap (Core.K0 p t) n r (fun j => a j + s * x j) i) v u ∧
      |v| ≤ (1 + t i / ((p : ℝ) - ∑ j, t j)) *
        (1 + (1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) /
        (r i - 1 + (1 + t i / ((p : ℝ) - ∑ j, t j))) * ‖x‖ := by
  let α : ℝ → Fin m → ℝ := fun s j => Real.exp (a j + s * x j)
  let g : ℝ → ℝ := fun s => Core.G (Core.K0 p t) (α s) i i
  let d := r i - 1
  have hd : 0 ≤ d := sub_nonneg.mpr (hr i)
  have hα (s j) : 0 < α s j := Real.exp_pos _
  have hg (s) : 0 < g s := (hα s i).trans_le (FixedPoints.Core.G_diag_bounds t (α s) ht hs (hα s) i).1
  have hden (s) : 0 < d * α s i + g s :=
    add_pos_of_nonneg_of_pos (mul_nonneg hd (hα s i).le) (hg s)
  obtain ⟨Z, hZ, hb⟩ := core_path_derivative t a x ht hs u
  have hgd : HasDerivAt g (Z i i) u := hasDerivAt_pi.mp (hasDerivAt_pi.mp hZ i) i
  have had : HasDerivAt (fun s => α s i) (α u i * x i) u := by
    simpa only [α, id_eq, one_mul] using
      (((hasDerivAt_id u).mul_const (x i)).const_add (a i)).exp
  have hdd := ((had.const_mul d).add hgd).log (hden u).ne'
  have hlin := (((hasDerivAt_id u).mul_const (x i)).const_add (Real.log (n i) + a i)).sub hdd
  have hf : (fun s => Real.log (n i) + a i + s * x i - Real.log (d * α s i + g s)) =
      (fun s => logmap (Core.K0 p t) n r (fun j => a j + s * x j) i) := by
    funext s
    dsimp only [logmap, Core.T]
    rw [Real.log_div (mul_pos (hn i) (hα s i)).ne' (hden s).ne',
      Real.log_mul (hn i).ne' (hα s i).ne', Real.log_exp]
    dsimp only [d, α, g]
    ring
  simp only [Pi.sub_def, Pi.add_apply, id_eq, one_mul] at hlin
  rw [hf] at hlin
  refine ⟨(g u * x i - Z i i) / (d * α u i + g u), ?_, ?_⟩
  · convert hlin using 1
    field_simp [(hden u).ne']
    ring
  · obtain ⟨he, hμ, hκ⟩ := parameters t ht hs
    exact scalar_outer_bound (α u i) (g u) _ _ d (x i) (Z i i) ‖x‖
      (hα u i) (hg u) (hκ i) hμ.le hd (norm_nonneg x)
      (by simpa using norm_le_pi_norm x i) (hb i) (sharp_bound t (α u) ht hs (hα u) i)

noncomputable def coordinateRate {m : ℕ} (p : ℕ) (t r : Fin m → ℝ) (i : Fin m) : ℝ :=
  (1 + t i / ((p : ℝ) - ∑ j, t j)) *
    (1 + (1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) /
    (r i - 1 + (1 + t i / ((p : ℝ) - ∑ j, t j)))

noncomputable def maxRate {m : ℕ} (p : ℕ) (t r : Fin m → ℝ) : ℝ :=
  sSup (Set.range (coordinateRate p t r))

lemma rate_nonneg {p m : ℕ} (t r : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hr : ∀ i, 1 ≤ r i) (i : Fin m) : 0 ≤ coordinateRate p t r i := by
  obtain ⟨he, hμ, hκ⟩ := parameters t ht hs
  have hd := sub_nonneg.mpr (hr i)
  exact div_nonneg (mul_nonneg (hκ i).le (by linarith)) (add_nonneg hd (hκ i).le)

lemma rate_le_max {p m : ℕ} (t r : Fin m → ℝ) (i : Fin m) :
    coordinateRate p t r i ≤ maxRate p t r :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

lemma maxRate_nonneg {p m : ℕ} [NeZero m] (t r : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hr : ∀ i, 1 ≤ r i) : 0 ≤ maxRate p t r :=
  (rate_nonneg t r ht hs hr 0).trans (rate_le_max t r 0)

lemma logmap_bound {p m : ℕ} [NeZero m] (t n r : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (a b : Fin m → ℝ) :
    ‖logmap (Core.K0 p t) n r a - logmap (Core.K0 p t) n r b‖ ≤
      maxRate p t r * ‖a - b‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (maxRate_nonneg t r ht hs hr) (norm_nonneg _))).mpr
  intro i
  have hder (s : ℝ) := outer_path_derivative t n r b (a - b) ht hs hn hr s i
  choose v hv hb using hder
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hv s).hasDerivWithinAt)
    (fun s _ => show ‖v s‖ ≤ coordinateRate p t r i * ‖a - b‖ by
      simpa only [Real.norm_eq_abs, coordinateRate] using hb s)
  have he1 : (fun j => b j + (1 : ℝ) * (a - b) j) = a := by
    funext j
    simp only [one_mul, Pi.sub_apply]
    ring
  have he0 : (fun j => b j + (0 : ℝ) * (a - b) j) = b := by simp
  rw [he1, he0] at h
  exact h.trans (mul_le_mul_of_nonneg_right (rate_le_max t r i) (norm_nonneg _))


lemma convergence_of_rate_lt {p m : ℕ} [NeZero m] (t n r : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, t i) < (p : ℝ))
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i) (hq : maxRate p t r < 1)
    (α₀ : Fin m → ℝ) (hα₀ : ∀ i, 0 < α₀ i) :
    ∃ αstar : Fin m → ℝ,
      Core.Normalized (Core.K0 p t) n r αstar ∧
      (∀ j i, 0 < ((Core.T (Core.K0 p t) n r)^[j] α₀) i) ∧
      Tendsto (fun j : ℕ => (Core.T (Core.K0 p t) n r)^[j] α₀) atTop (𝓝 αstar) ∧
      ∀ j : ℕ,
        ‖(fun i => Real.log (((Core.T (Core.K0 p t) n r)^[j + 1] α₀) i) - Real.log (αstar i))‖ ≤
        maxRate p t r *
          ‖(fun i => Real.log (((Core.T (Core.K0 p t) n r)^[j] α₀) i) - Real.log (αstar i))‖ := by
  let F := logmap (Core.K0 p t) n r
  let q : NNReal := .mk (maxRate p t r) (maxRate_nonneg t r ht hs hr)
  have hcon : ContractingWith q F := by
    refine ⟨hq, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [dist_eq_norm, F, q, NNReal.coe_mk] using logmap_bound t n r ht hs hn hr a b
  let astar := ContractingWith.fixedPoint F hcon
  let αstar : Fin m → ℝ := fun i => Real.exp (astar i)
  have hfix : F astar = astar := hcon.fixedPoint_isFixedPt
  have hstar : ∀ i, 0 < αstar i := fun i => Real.exp_pos _
  have hTstar : Core.T (Core.K0 p t) n r αstar = αstar := by
    funext i
    have h := congrArg (fun a : Fin m → ℝ => Real.exp (a i)) hfix
    change Real.exp (Real.log (Core.T (Core.K0 p t) n r αstar i)) = αstar i at h
    rwa [Real.exp_log (outer_pos t n r αstar ht hs hn hr hstar i)] at h
  have hnorm : Core.Normalized (Core.K0 p t) n r αstar := by
    refine ⟨hstar, ?_⟩
    intro i
    have hden : 0 < (r i - 1) * αstar i + Core.G (Core.K0 p t) αstar i i := by
      apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hr i)) (hstar i).le)
      exact (hstar i).trans_le (FixedPoints.Core.G_diag_bounds t αstar ht hs hstar i).1
    have hTi : n i * αstar i / ((r i - 1) * αstar i + Core.G (Core.K0 p t) αstar i i) = αstar i :=
      congrFun hTstar i
    have heq := (div_eq_iff hden.ne').mp hTi
    apply mul_right_cancel₀ (hstar i).ne'
    nlinarith [heq]
  let a₀ : Fin m → ℝ := fun i => Real.log (α₀ i)
  have hiter (j : ℕ) : (Core.T (Core.K0 p t) n r)^[j] α₀ =
      fun i => Real.exp ((F^[j] a₀) i) := by
    induction j with
    | zero =>
      funext i
      exact (Real.exp_log (hα₀ i)).symm
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext i
      exact (Real.exp_log (outer_pos t n r _ ht hs hn hr (fun l => Real.exp_pos _) i)).symm
  refine ⟨αstar, hnorm, iterates_pos t n r α₀ ht hs hn hr hα₀, ?_, ?_⟩
  · have hc : Continuous (fun a : Fin m → ℝ => fun i => Real.exp (a i)) := by
      fun_prop
    have hlim := hc.continuousAt.tendsto.comp (hcon.tendsto_iterate_fixedPoint a₀)
    convert hlim using 1
    exact funext hiter
  · intro j
    have h := logmap_bound t n r ht hs hn hr (F^[j] a₀) astar
    change ‖F (F^[j] a₀) - F astar‖ ≤ maxRate p t r * ‖F^[j] a₀ - astar‖ at h
    rw [hfix] at h
    simpa only [hiter, Real.log_exp, αstar, Function.iterate_succ_apply', Pi.sub_def] using h

theorem solution :
    ∀ (p k : ℕ) (t n : Fin (k + 1) → ℝ) (r : Fin (k + 1) → ℕ)
  (ht : ∀ i, 0 < t i)
  (htsum : (∑ i, t i) < (p : ℝ))
  (hn : ∀ i, 0 < n i)
  (hfull : ∀ i,
    ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
      (1 + t i / ((p : ℝ) - ∑ j, t j)) < (r i : ℝ) - 1),
  sSup (Set.range (fun i : Fin (k + 1) =>
    (1 + t i / ((p : ℝ) - ∑ j, t j)) *
      (1 + (1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) /
      ((r i : ℝ) - 1 + (1 + t i / ((p : ℝ) - ∑ j, t j))))) < 1 ∧
  ∀ (α₀ : Fin (k + 1) → ℝ), (∀ i, 0 < α₀ i) →
    ∃ αstar : Fin (k + 1) → ℝ,
      Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) αstar ∧
      (∀ (j : ℕ) (i : Fin (k + 1)),
        0 < ((Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j] α₀) i) ∧
      Tendsto (fun j : ℕ => (Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j] α₀)
        atTop (𝓝 αstar) ∧
      ∀ j : ℕ,
        ‖(fun i => Real.log (((Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j + 1] α₀) i) -
          Real.log (αstar i))‖ ≤
        sSup (Set.range (fun i : Fin (k + 1) =>
          (1 + t i / ((p : ℝ) - ∑ l, t l)) *
            (1 + (1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) /
            ((r i : ℝ) - 1 + (1 + t i / ((p : ℝ) - ∑ l, t l))))) *
          ‖(fun i => Real.log (((Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j] α₀) i) -
            Real.log (αstar i))‖ := by
  intro p k t n r ht htsum hn hfull
  obtain ⟨he, hμ, hκ⟩ := parameters t ht htsum
  have hrate : maxRate p t (fun i => (r i : ℝ)) < 1 :=
    rate_lt_one _ _ _ hμ.le hκ hfull
  refine ⟨hrate, ?_⟩
  intro α₀ hα₀
  have hr : ∀ i, 1 ≤ (r i : ℝ) := by
    intro i
    have h := (mul_pos hμ (hκ i)).trans (hfull i)
    linarith
  exact convergence_of_rate_lt t n (fun i => (r i : ℝ)) ht htsum hn hr hrate α₀ hα₀

end FixedPoints.Proofs.PartialCoreFinite.linear_convergence_rate_of_the_outer
