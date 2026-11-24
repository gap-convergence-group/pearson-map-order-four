import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.angR
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.spectra_on_rank_two_stratum
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
import FixedPoints.Helpers.N4.Coord
import FixedPoints.Helpers.N4.CurveCover

/-! Proof of card `derivative_block_form_rank_two` (01a2067e-72d5).

Manuscript `global_convergence_n4`, L4033–L4050.

* Which fixed points (scope of the card): a rank-two fixed point of `F` in the natural domain is of
  type `A`, `B` or on `𝒞` (`classify`). The constant orbit is a legal orbit of rank two; card
  `convergence_rank_at_most_two` puts its limit, the point itself, among the sign-fixed matrices
  (rank one by card `other_fixed_points_rank_at_most_two`, excluded), the orbits of `Q`, of
  `W c*`, or `FPC.A`, and `FPC.A` is covered by the orbits of `curveC t`, `0 ≤ t ≤ 1/3`
  (`Helpers.N4CurveCover.curve_cover`).
* The derivative in angular coordinates (L4033): `Dc` is the derivative of the chart, and the
  chain rule with `D = fderiv coordMap v₀` gives `Dc ∘ L = D ∘ Dc` (`HasFDerivAt.unique`).
  `Dc` is injective (`dc_injective`): along a line `w₀ + s d` the six off-diagonal entries of
  `angR` have the explicit derivatives of `angR_01` … `angR_23`, and if they all vanish then, in
  order, `d₀ = 0` (`sin θ₂ ≠ 0`), `d₁ = d₃ = 0`, `d₂ = d₅ = 0`, `d₄ = 0`: the block-triangular
  pivots.
* The `ξ`-directions go to the tangent space `K` of the rank-two stratum (L4036–L4038):
  `tangent_mem`. Along a line with `E = 0` the matrix `corrOfVec (angChart σ w)` is a relabelled
  `X Xᵀ`, positive semidefinite (`chart_psd`); for a kernel vector `a` of `R_*` the quadratic form
  `aᵀ R(s) a` has a minimum `0` at `s = 0`, so its derivative `aᵀ (D_s R) a` vanishes, and
  polarization gives `xᵀ (D_s R) y = 0` for kernel vectors `x`, `y` — the defining condition of
  `K` in card `spectra_on_rank_two_stratum`.
* Block form `[[A₂, B₀], [0, 0]]` (L4039–L4040): `Dc` maps the `ξ`-subspace isomorphically onto
  `K` (dimension three). `D` maps everything into `K` (card `spectra_on_rank_two_stratum`), so
  `Dc (L z) ∈ K = Dc (ξ-subspace)` and `L z` has `E`-part zero; `L (x, 0) = (A₂ x, 0)` by
  linearity (`apply_append`).
* `A₂` is the derivative of the restriction to the stratum (L4041): `D|K` is the conjugate of
  `A₂` by `Dc`, so they have the same characteristic polynomial (`LinearEquiv.charpoly_conj`).
* Eigenvalues (L4042–L4050): those of card `spectra_on_rank_two_stratum` for `A`, `B` and `𝒞`;
  for `B`, `η = √((11c² − 2c + 3)/(3c² − 2c + 11)) > 0`; `2 − 6t² ≥ 4/3` from `t ≤ 1/3`. All are
  nonzero, so `det A₂ ≠ 0`.
-/

open Matrix
open scoped ContDiff

namespace FixedPoints.Proofs.GC4.derivative_block_form_rank_two

open FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Coord

/-! ### Entries of `angR` -/

lemma bf_angR_apply (w : Fin 6 → ℝ) (i j : Fin 4) :
    angR w i j = (∑ k : Fin 2, angX w i k * angX w j k) + (angZ * angE w * angZᵀ) i j := by
  simp only [angR, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]

lemma bf_angR_symm (w : Fin 6 → ℝ) (a b : Fin 4) : angR w a b = angR w b a := by
  rw [bf_angR_apply, bf_angR_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply] <;> ring

lemma bf_angR_diag (w : Fin 6 → ℝ) (h3 : w 3 ≤ 1) (h5 : w 5 ≤ 1) (a : Fin 4) :
    angR w a a = 1 := by
  have s3 : Real.sqrt (1 - w 3) ^ 2 = 1 - w 3 := Real.sq_sqrt (by linarith)
  have s5 : Real.sqrt (1 - w 5) ^ 2 = 1 - w 5 := Real.sq_sqrt (by linarith)
  have c0 := Real.cos_sq_add_sin_sq (w 0)
  have c1 := Real.cos_sq_add_sin_sq (w 1)
  have c2 := Real.cos_sq_add_sin_sq (w 2)
  rw [bf_angR_apply]
  fin_cases a <;>
    simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]
  · linear_combination c0
  · linear_combination (Real.cos (w 1) ^ 2 + Real.sin (w 1) ^ 2) * s3 + (1 - w 3) * c1
  · linear_combination (Real.cos (w 2) ^ 2 + Real.sin (w 2) ^ 2) * s5 + (1 - w 5) * c2

lemma angR_01 (w : Fin 6 → ℝ) : angR w 0 1 = Real.cos (w 0) := by
  rw [bf_angR_apply]; simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]

lemma angR_02 (w : Fin 6 → ℝ) : angR w 0 2 = √(1 - w 3) * Real.cos (w 1) := by
  rw [bf_angR_apply]; simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]

lemma angR_03 (w : Fin 6 → ℝ) : angR w 0 3 = √(1 - w 5) * Real.cos (w 2) := by
  rw [bf_angR_apply]; simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]

lemma angR_12 (w : Fin 6 → ℝ) :
    angR w 1 2 = Real.cos (w 0) * (√(1 - w 3) * Real.cos (w 1)) +
      Real.sin (w 0) * (√(1 - w 3) * Real.sin (w 1)) := by
  rw [bf_angR_apply]; simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]

lemma angR_13 (w : Fin 6 → ℝ) :
    angR w 1 3 = Real.cos (w 0) * (√(1 - w 5) * Real.cos (w 2)) +
      Real.sin (w 0) * (√(1 - w 5) * Real.sin (w 2)) := by
  rw [bf_angR_apply]; simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]

lemma angR_23 (w : Fin 6 → ℝ) :
    angR w 2 3 = √(1 - w 3) * Real.cos (w 1) * (√(1 - w 5) * Real.cos (w 2)) +
      √(1 - w 3) * Real.sin (w 1) * (√(1 - w 5) * Real.sin (w 2)) + w 4 := by
  rw [bf_angR_apply]; simp [Fin.sum_univ_two, angX, angZ, angE, symTwo, eCoord, Matrix.mul_apply]

/-! ### The chart and the off-diagonal matrix `delta` -/

/-- The chart relabels the off-diagonal entries of `angR w` by `σ`. -/
lemma delta_angChart_off (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ) (p q : Fin 4) (hpq : p ≠ q) :
    delta (angChart σ w) p q = angR w (σ.symm p) (σ.symm q) := by
  fin_cases p <;> fin_cases q <;> simp [delta, angChart] at hpq ⊢ <;> exact bf_angR_symm w _ _

lemma delta_angChart (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ) (i j : Fin 4) (hij : i ≠ j) :
    delta (angChart σ w) (σ i) (σ j) = angR w i j := by
  simpa using delta_angChart_off σ w (σ i) (σ j) (σ.injective.ne hij)

lemma corrOfVec_angChart_eq (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ) (h3 : w 3 ≤ 1)
    (h5 : w 5 ≤ 1) : corrOfVec (angChart σ w) = (angR w).submatrix σ.symm σ.symm := by
  ext p q
  rw [corr_delta, Matrix.add_apply, Matrix.submatrix_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [delta_diag, bf_angR_diag w h3 h5, Matrix.one_apply_eq, add_zero]
  · rw [delta_angChart_off σ w p q hpq, Matrix.one_apply_ne hpq, zero_add]

/-- With `E = 0` the chart gives a positive semidefinite matrix. -/
lemma chart_psd (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ) (h : eCoord w = 0) (a : Fin 4 → ℝ) :
    0 ≤ a ⬝ᵥ (corrOfVec (angChart σ w) *ᵥ a) := by
  have h3 : w 3 = 0 := by simpa [eCoord] using congrFun h 0
  have h5 : w 5 = 0 := by simpa [eCoord] using congrFun h 2
  have hE : angE w = 0 := by rw [angE, h]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR : angR w = angX w * (angX w)ᴴ := by
    rw [angR, hE, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
  rw [corrOfVec_angChart_eq σ w (by rw [h3]; norm_num) (by rw [h5]; norm_num), hR]
  have := ((Matrix.posSemidef_self_mul_conjTranspose (angX w)).submatrix σ.symm).dotProduct_mulVec_nonneg a
  simpa using this

/-! ### The pairing `xᵀ (delta z) y` -/

/-- `z ↦ aᵀ (delta z) b` as a continuous linear functional. -/
noncomputable def pairLin (a b : Fin 4 → ℝ) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => a ⬝ᵥ (delta z *ᵥ b)
      map_add' := fun x y => by simp [delta_add, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c x => by simp [delta_smul, Matrix.smul_mulVec, dotProduct_smul] }

lemma hasDerivAt_pair {f : ℝ → Fin 6 → ℝ} {f' : Fin 6 → ℝ} {s : ℝ} (hf : HasDerivAt f f' s)
    (a b : Fin 4 → ℝ) :
    HasDerivAt (fun t => a ⬝ᵥ (delta (f t) *ᵥ b)) (a ⬝ᵥ (delta f' *ᵥ b)) s :=
  (pairLin a b).hasFDerivAt.comp_hasDerivAt s hf

lemma single_pair (M : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4) :
    Pi.single p (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single q 1) = M p q := by
  rw [Matrix.mulVec_single_one]
  simp [Matrix.col]

lemma pair_symm (z : Fin 6 → ℝ) (x y : Fin 4 → ℝ) :
    x ⬝ᵥ (delta z *ᵥ y) = y ⬝ᵥ (delta z *ᵥ x) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, delta]
  ring

lemma pair_polar (z : Fin 6 → ℝ) (x y : Fin 4 → ℝ) :
    (x + y) ⬝ᵥ (delta z *ᵥ (x + y)) =
      x ⬝ᵥ (delta z *ᵥ x) + 2 * (x ⬝ᵥ (delta z *ᵥ y)) + y ⬝ᵥ (delta z *ᵥ y) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, pair_symm z y x]
  ring

/-! ### Linear algebra of `eCoord` and `Fin.append` -/

lemma eCoord_add (u v : Fin 6 → ℝ) : eCoord (u + v) = eCoord u + eCoord v := by
  ext i; fin_cases i <;> simp [eCoord]

lemma eCoord_smul (c : ℝ) (u : Fin 6 → ℝ) : eCoord (c • u) = c • eCoord u := by
  ext i; fin_cases i <;> simp [eCoord]

lemma eCoord_apply (u : Fin 6 → ℝ) (i : Fin 3) : eCoord u i = u (Fin.natAdd 3 i) := by
  fin_cases i <;> rfl

lemma append_eq_vec (x : Fin 3 → ℝ) :
    (Fin.append x (0 : Fin 3 → ℝ) : Fin 6 → ℝ) = ![x 0, x 1, x 2, 0, 0, 0] := by
  ext k; fin_cases k <;> simp [Fin.append, Fin.addCases]

lemma eCoord_append (x : Fin 3 → ℝ) : eCoord (Fin.append x (0 : Fin 3 → ℝ)) = 0 := by
  rw [append_eq_vec]; ext i; fin_cases i <;> rfl

lemma append_zero_eq_sum (x : Fin 3 → ℝ) :
    (Fin.append x (0 : Fin 3 → ℝ) : Fin 6 → ℝ) =
      ∑ j, x j • Pi.single (Fin.castAdd 3 j) (1 : ℝ) := by
  rw [append_eq_vec, Fin.sum_univ_three]
  ext k
  fin_cases k <;> simp

/-- `x ↦ (x, 0)`. -/
noncomputable def iota : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := (Fin.append x (0 : Fin 3 → ℝ) : Fin 6 → ℝ)
  map_add' x y := by
    ext k; fin_cases k <;> simp [Fin.append, Fin.addCases]
  map_smul' c x := by
    ext k; fin_cases k <;> simp [Fin.append, Fin.addCases]

lemma iota_apply (x : Fin 3 → ℝ) : iota x = Fin.append x (0 : Fin 3 → ℝ) := rfl

lemma iota_injective : Function.Injective iota := by
  intro x y h
  ext i
  have := congrFun h (Fin.castAdd 3 i)
  simpa [iota_apply] using this

/-- A linear map whose values have `E`-part zero sends `(x, 0)` to `(A₂ x, 0)`. -/
lemma apply_append (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (hL : ∀ z, eCoord (L z) = 0)
    (x : Fin 3 → ℝ) :
    L (Fin.append x (0 : Fin 3 → ℝ)) = Fin.append (blockA2 L *ᵥ x) (0 : Fin 3 → ℝ) := by
  ext k
  refine Fin.addCases (m := 3) (n := 3) (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left, append_zero_eq_sum, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, blockA2,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · have := congrFun (hL (Fin.append x (0 : Fin 3 → ℝ))) i
    rw [eCoord_apply] at this
    rw [Fin.append_right, this]

/-! ### The classification of rank-two fixed points -/

lemma classify (N : Matrix (Fin 4) (Fin 4) ℝ) (hnat : NaturalDomain N) (hfix : pearson N = N)
    (hrank : N.rank = 2) :
    N ∈ FPC.Orb FPC.Q ∨ N ∈ FPC.Orb (FPC.W FPC.cStar) ∨
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 3 ∧ N ∈ FPC.Orb (GC4.curveC t) := by
  have hleg : GC4.IsLegalOrbit (fun _ : ℕ => N) := ⟨fun _ => hnat, fun _ => hfix.symm⟩
  obtain ⟨L, -, hL, hcases⟩ :=
    FixedPoints.GC4.convergence_rank_at_most_two (fun _ => N) hleg (fun _ => hrank.le)
  have hLN : L = N := tendsto_nhds_unique hL tendsto_const_nhds
  subst hLN
  rcases hcases with hS | hQ | hW | hA
  · exfalso
    have := ((FixedPoints.GC4.other_fixed_points_rank_at_most_two L).2.2 hS).2.2.1
    omega
  · exact Or.inl hQ
  · exact Or.inr (Or.inl hW)
  · exact Or.inr (Or.inr (Helpers.N4CurveCover.curve_cover L hA))

/-! ### The derivative of the chart -/

lemma line_hasDerivAt (w₀ d : Fin 6 → ℝ) : HasDerivAt (fun s : ℝ => w₀ + s • d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w₀

/-- The `ξ`-directions go into the tangent space of the rank-two stratum. -/
lemma tangent_mem (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
    (Dc : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (hDc : HasFDerivAt (angChart σ) Dc w₀)
    (he : eCoord w₀ = 0) (d : Fin 6 → ℝ) (hd : eCoord d = 0) (x y : Fin 4 → ℝ)
    (hx : corrOfVec (angChart σ w₀) *ᵥ x = 0) (hy : corrOfVec (angChart σ w₀) *ᵥ y = 0) :
    x ⬝ᵥ (delta (Dc d) *ᵥ y) = 0 := by
  have hf : HasDerivAt (fun s : ℝ => angChart σ (w₀ + s • d)) (Dc d) 0 :=
    hDc.comp_hasDerivAt_of_eq (0 : ℝ) (line_hasDerivAt w₀ d) (by simp)
  have hquad : ∀ a : Fin 4 → ℝ, corrOfVec (angChart σ w₀) *ᵥ a = 0 →
      a ⬝ᵥ (delta (Dc d) *ᵥ a) = 0 := by
    intro a ha
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hasDerivAt_pair hf a a)
    refine Filter.Eventually.of_forall fun s => ?_
    have hes : eCoord (w₀ + s • d) = 0 := by rw [eCoord_add, eCoord_smul, he, hd]; simp
    have h1 := chart_psd σ _ hes a
    have h0 : a ⬝ᵥ (corrOfVec (angChart σ w₀) *ᵥ a) = 0 := by rw [ha, dotProduct_zero]
    rw [corr_delta, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] at h1 h0
    show a ⬝ᵥ (delta (angChart σ (w₀ + (0 : ℝ) • d)) *ᵥ a) ≤
      a ⬝ᵥ (delta (angChart σ (w₀ + s • d)) *ᵥ a)
    rw [zero_smul, add_zero]
    linarith
  have hxy : corrOfVec (angChart σ w₀) *ᵥ (x + y) = 0 := by rw [Matrix.mulVec_add, hx, hy, add_zero]
  have := pair_polar (Dc d) x y
  rw [hquad _ hxy, hquad _ hx, hquad _ hy] at this
  linarith

/-- The derivative of the chart at a point with `E = 0` and `0 < θ₂ < π` is injective. -/
lemma dc_ker (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ) (Dc : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    (hDc : HasFDerivAt (angChart σ) Dc w₀) (h0 : 0 < w₀ 0) (hπ : w₀ 0 < Real.pi)
    (he : eCoord w₀ = 0) (d : Fin 6 → ℝ) (hd : Dc d = 0) : d = 0 := by
  have h3 : w₀ 3 = 0 := by simpa [eCoord] using congrFun he 0
  have h5 : w₀ 5 = 0 := by simpa [eCoord] using congrFun he 2
  have hf : HasDerivAt (fun s : ℝ => angChart σ (w₀ + s • d)) (Dc d) 0 :=
    hDc.comp_hasDerivAt_of_eq (0 : ℝ) (line_hasDerivAt w₀ d) (by simp)
  have hzero : ∀ i j : Fin 4, i ≠ j → HasDerivAt (fun s : ℝ => angR (w₀ + s • d) i j) 0 0 := by
    intro i j hij
    have := hasDerivAt_pair hf (Pi.single (σ i) 1) (Pi.single (σ j) 1)
    have hdz : delta (0 : Fin 6 → ℝ) = 0 := by
      ext p q; fin_cases p <;> fin_cases q <;> rfl
    simp only [single_pair, hd, delta_angChart σ _ i j hij, hdz, Matrix.zero_apply] at this
    exact this
  have hl : ∀ k, HasDerivAt (fun s : ℝ => (w₀ + s • d) k) (d k) 0 :=
    fun k => hasDerivAt_pi.1 (line_hasDerivAt w₀ d) k
  have hr3 : HasDerivAt (fun s : ℝ => √(1 - (w₀ + s • d) 3)) (-(d 3) / 2) 0 := by
    have := ((hl 3).const_sub 1).sqrt (by simp [h3])
    simpa [h3] using this
  have hr5 : HasDerivAt (fun s : ℝ => √(1 - (w₀ + s • d) 5)) (-(d 5) / 2) 0 := by
    have := ((hl 5).const_sub 1).sqrt (by simp [h5])
    simpa [h5] using this
  have hc : ∀ k, HasDerivAt (fun s : ℝ => Real.cos ((w₀ + s • d) k))
      (-Real.sin (w₀ k) * d k) 0 := fun k => by simpa using (hl k).cos
  have hs : ∀ k, HasDerivAt (fun s : ℝ => Real.sin ((w₀ + s • d) k))
      (Real.cos (w₀ k) * d k) 0 := fun k => by simpa using (hl k).sin
  have z01 := hzero 0 1 (by decide)
  have z02 := hzero 0 2 (by decide)
  have z03 := hzero 0 3 (by decide)
  have z12 := hzero 1 2 (by decide)
  have z13 := hzero 1 3 (by decide)
  have z23 := hzero 2 3 (by decide)
  simp only [angR_01] at z01
  simp only [angR_02] at z02
  simp only [angR_03] at z03
  simp only [angR_12] at z12
  simp only [angR_13] at z13
  simp only [angR_23] at z23
  have e01 := z01.unique (hc 0)
  have e02 := z02.unique (hr3.mul (hc 1))
  have e03 := z03.unique (hr5.mul (hc 2))
  have e12 := z12.unique (((hc 0).mul (hr3.mul (hc 1))).add ((hs 0).mul (hr3.mul (hs 1))))
  have e13 := z13.unique (((hc 0).mul (hr5.mul (hc 2))).add ((hs 0).mul (hr5.mul (hs 2))))
  have e23 := z23.unique ((((hr3.mul (hc 1)).mul (hr5.mul (hc 2))).add
    ((hr3.mul (hs 1)).mul (hr5.mul (hs 2)))).add (hl 4))
  simp only [zero_smul, add_zero, h3, h5, sub_zero, Real.sqrt_one] at e01 e02 e03 e12 e13 e23
  have hs0 : 0 < Real.sin (w₀ 0) := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hd0 : d 0 = 0 := by
    have : Real.sin (w₀ 0) * d 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hs0.ne'
  rw [hd0] at e12 e13
  have p1 := Real.cos_sq_add_sin_sq (w₀ 1)
  have p2 := Real.cos_sq_add_sin_sq (w₀ 2)
  have k1 : Real.sin (w₀ 0) * (-(d 3) / 2 * Real.sin (w₀ 1) + Real.cos (w₀ 1) * d 1) = 0 := by
    linear_combination (-1 : ℝ) * e12 + Real.cos (w₀ 0) * e02
  have k2 : Real.sin (w₀ 0) * (-(d 5) / 2 * Real.sin (w₀ 2) + Real.cos (w₀ 2) * d 2) = 0 := by
    linear_combination (-1 : ℝ) * e13 + Real.cos (w₀ 0) * e03
  have k1' := (mul_eq_zero.1 k1).resolve_left hs0.ne'
  have k2' := (mul_eq_zero.1 k2).resolve_left hs0.ne'
  have hd3 : d 3 = 0 := by
    linear_combination (2 * Real.cos (w₀ 1)) * e02 + (-2 * Real.sin (w₀ 1)) * k1' + (-(d 3)) * p1
  have hd1 : d 1 = 0 := by
    linear_combination (Real.sin (w₀ 1)) * e02 + (Real.cos (w₀ 1)) * k1' - (d 1) * p1
  have hd5 : d 5 = 0 := by
    linear_combination (2 * Real.cos (w₀ 2)) * e03 + (-2 * Real.sin (w₀ 2)) * k2' + (-(d 5)) * p2
  have hd2 : d 2 = 0 := by
    linear_combination (Real.sin (w₀ 2)) * e03 + (Real.cos (w₀ 2)) * k2' - (d 2) * p2
  rw [hd1, hd2, hd3, hd5] at e23
  have hd4 : d 4 = 0 := by linear_combination (-1 : ℝ) * e23
  ext k
  fin_cases k <;> simp [hd0, hd1, hd2, hd3, hd4, hd5]

lemma dc_injective (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
    (Dc : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (hDc : HasFDerivAt (angChart σ) Dc w₀)
    (h0 : 0 < w₀ 0) (hπ : w₀ 0 < Real.pi) (he : eCoord w₀ = 0) : Function.Injective Dc := by
  intro d₁ d₂ h
  have := dc_ker σ w₀ Dc hDc h0 hπ he (d₁ - d₂) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.1 this

/-! ### Determinants from characteristic polynomials -/

lemma det_ne_zero_of_charpoly {A : Matrix (Fin 3) (Fin 3) ℝ} {a b c : ℝ}
    (h : A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c)) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : A.det ≠ 0 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, h, Polynomial.coeff_zero_eq_eval_zero]
  simp [ha, hb, hc]

/-! ### The card -/

theorem solution :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      (∀ z : Fin 6 → ℝ, GC4.eCoord (L z) = 0) ∧
      (∀ x : Fin 3 → ℝ,
        L (Fin.append x (0 : Fin 3 → ℝ)) = Fin.append (GC4.blockA2 L *ᵥ x) (0 : Fin 3 → ℝ)) ∧
      IsUnit (GC4.blockA2 L).det ∧
      (GC4.corrOfVec v₀ ∈ FPC.Orb FPC.Q →
        (GC4.blockA2 L).charpoly =
          (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (3 / Real.sqrt 2))) ∧
      (GC4.corrOfVec v₀ ∈ FPC.Orb (FPC.W FPC.cStar) →
        ∃ η ℓ : ℝ, 0 < η ∧ η < 1 ∧ 1 < ℓ ∧
          (GC4.blockA2 L).charpoly =
            (Polynomial.X - Polynomial.C η) ^ 2 * (Polynomial.X - Polynomial.C ℓ)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → GC4.corrOfVec v₀ ∈ FPC.Orb (GC4.curveC t) →
        (GC4.blockA2 L).charpoly =
          (Polynomial.X - Polynomial.C 1) *
            (Polynomial.X - Polynomial.C (1 + 6 * t ^ 2)) *
            (Polynomial.X - Polynomial.C (2 - 6 * t ^ 2)) ∧
        4 / 3 ≤ 2 - 6 * t ^ 2) := by
  intro v₀ σ w₀ Dc L hnat hfix hrank h0 hπ he hchart hDc hcomp
  have hcls := classify _ hnat hfix hrank
  obtain ⟨-, -, -, K, hK, hKdim, hKmaps, hspec⟩ :=
    FixedPoints.GC4.spectra_on_rank_two_stratum (corrOfVec v₀) v₀ rfl hcls
  -- the derivative of the Pearson map at `v₀`
  have hv : v₀ ∈ coordDomain := legal_coord v₀ hnat
  have hdiff : DifferentiableAt ℝ coordMap v₀ :=
    (coordinate_map_differentiable v₀ hv).differentiableAt (coordinate_domain_open.mem_nhds hv)
  set D := fderiv ℝ coordMap v₀ with hDdef
  have hcomm : Dc.comp L = D.comp Dc := by
    apply hcomp.unique
    have hD : HasFDerivAt coordMap D (angChart σ w₀) := by
      rw [hchart]; exact hdiff.hasFDerivAt
    exact hD.comp w₀ hDc
  have hcommz : ∀ z, Dc (L z) = D (Dc z) := fun z => by
    have := congrArg (fun T : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) => T z) hcomm
    simpa using this
  have hinj : Function.Injective Dc := dc_injective σ w₀ Dc hDc h0 hπ he
  -- the `ξ`-directions go to `K`
  have hTK : ∀ x : Fin 3 → ℝ, (Dc.toLinearMap ∘ₗ iota) x ∈ K := by
    intro x
    rw [hK]
    intro a b ha hb
    have hsub : corrOfVec (Dc (iota x)) - 1 = delta (Dc (iota x)) := by
      rw [corr_delta]; abel
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [hsub]
    rw [← hchart] at ha hb
    exact tangent_mem σ w₀ Dc hDc he (iota x) (by rw [iota_apply, eCoord_append]) a b ha hb
  set T : (Fin 3 → ℝ) →ₗ[ℝ] K := (Dc.toLinearMap ∘ₗ iota).codRestrict K hTK with hTdef
  have hTinj : Function.Injective T := by
    intro x y h
    have h' : Dc (iota x) = Dc (iota y) := congrArg Subtype.val h
    exact iota_injective (hinj h')
  have hTsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hKdim, Module.finrank_fin_fun])).1 hTinj
  set Teq : (Fin 3 → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofBijective T ⟨hTinj, hTsurj⟩ with hTeqdef
  have hTeq : ∀ x, (Teq x : Fin 6 → ℝ) = Dc (Fin.append x (0 : Fin 3 → ℝ)) := fun x => by
    simp [hTeqdef, hTdef, iota_apply]
  -- the lower blocks vanish
  have hlow : ∀ z : Fin 6 → ℝ, eCoord (L z) = 0 := by
    intro z
    obtain ⟨x, hx⟩ := hTsurj ⟨Dc (L z), by rw [hcommz]; exact hKmaps (Dc z)⟩
    have h1 : Dc (Fin.append x (0 : Fin 3 → ℝ)) = Dc (L z) := congrArg Subtype.val hx
    rw [← hinj h1, eCoord_append]
  have happ := apply_append L hlow
  -- `D` restricted to `K` is conjugate to `A₂`
  have hres : ∀ z ∈ K, D.toLinearMap z ∈ K := fun z _ => hKmaps z
  have hconj : D.toLinearMap.restrict hres = Teq.conj (Matrix.toLin' (blockA2 L)) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Teq.surjective y
    apply Subtype.ext
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply,
      LinearMap.coe_restrict_apply, hTeq, hTeq]
    simp only [ContinuousLinearMap.coe_coe]
    rw [← hcommz, happ]
  have hcp : LinearMap.charpoly (D.toLinearMap.restrict hres) = (blockA2 L).charpoly := by
    rw [hconj, LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']
  obtain ⟨hA, hB, hC, -⟩ := hspec hres
  rw [hcp] at hA hB hC
  -- the three types
  have hCpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → corrOfVec v₀ ∈ FPC.Orb (GC4.curveC t) →
      (blockA2 L).charpoly =
        (Polynomial.X - Polynomial.C 1) *
          (Polynomial.X - Polynomial.C (1 + 6 * t ^ 2)) *
          (Polynomial.X - Polynomial.C (2 - 6 * t ^ 2)) ∧
      4 / 3 ≤ 2 - 6 * t ^ 2 := by
    intro t ht0 ht1 hN
    refine ⟨?_, by nlinarith⟩
    rw [hC t ht0 ht1 hN, Polynomial.C_add, Polynomial.C_sub]
    ring
  have hBpoly : corrOfVec v₀ ∈ FPC.Orb (FPC.W FPC.cStar) →
      ∃ η ℓ : ℝ, 0 < η ∧ η < 1 ∧ 1 < ℓ ∧
        (blockA2 L).charpoly =
          (Polynomial.X - Polynomial.C η) ^ 2 * (Polynomial.X - Polynomial.C ℓ) := by
    intro hN
    obtain ⟨hpoly, hη, hℓ⟩ := hB hN
    refine ⟨_, _, ?_, hη, hℓ, hpoly⟩
    apply Real.sqrt_pos.2
    apply div_pos
    · nlinarith [sq_nonneg (FPC.cStar - 1 / 11)]
    · nlinarith [sq_nonneg (FPC.cStar - 1 / 3)]
  refine ⟨hlow, happ, ?_, hA, hBpoly, hCpoly⟩
  -- invertibility of `A₂`
  rw [isUnit_iff_ne_zero]
  rcases hcls with hQ | hW | ⟨t, ht0, ht1, hN⟩
  · have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact det_ne_zero_of_charpoly (hA hQ) (by positivity) h2.ne' (by positivity)
  · obtain ⟨η, ℓ, hη0, -, hℓ, hpoly⟩ := hBpoly hW
    refine det_ne_zero_of_charpoly (a := η) (b := η) (c := ℓ) ?_ hη0.ne' hη0.ne' (by linarith)
    rw [hpoly]; ring
  · obtain ⟨hpoly, hle⟩ := hCpoly t ht0 ht1 hN
    exact det_ne_zero_of_charpoly hpoly one_ne_zero (by positivity) (by linarith)

end FixedPoints.Proofs.GC4.derivative_block_form_rank_two
