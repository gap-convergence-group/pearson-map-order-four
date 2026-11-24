import Mathlib

/-!
# The Lyapunov–Perron construction of a center-stable Lipschitz graph

Helper for the card `center_stable_lipschitz_graph` (manuscript, the paragraph after the cutoff
of the nonlinear terms). For a map `(v, y) ↦ (C v + f (v, y), A y + g (v, y))` with `‖C‖ < γ`,
`‖A⁻¹‖ < γ⁻¹`, `γ > 1` and `δ`-Lipschitz `f, g` vanishing at the origin, we build, for every
initial value `v̄`, the fixed point of the Lyapunov–Perron operator
`(T z)ᵛ_k = C^k v̄ + ∑_{j<k} C^{k-1-j} f(z_j)`, `(T z)ʸ_k = -∑_{m≥0} A^{-(m+1)} g(z_{k+m})`
in the weighted space `X_γ` (`sup_k γ^{-k} ‖z_k‖ < ∞`), and read off `ψ(v̄) = y_0(v̄)`.

Implementation notes.
* The weighted space is realised through the isometry `z ↦ (k ↦ γ^{-k} • z k)` onto the bounded
  sequences `ℕ →ᵇ V × Y` (a complete normed group); the operator is transported through it
  (`rawOp`, `op`).
* The `v`-part `C^k v̄ + ∑_{j<k} C^{k-1-j} f(z_j)` is written through its defining recursion
  (`vseq`), which is the same sequence (`vseq_eq_sum`).
* The `y`-part uses `B = A⁻¹` as a continuous linear map; the orbit relation enters only as
  `y_k = B (y_{k+1} - g(z_k))`.
-/

open scoped NNReal Topology BoundedContinuousFunction
open Filter

set_option linter.unusedSectionVars false

namespace FixedPoints.Helpers.LyapunovPerron

section PowBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pow_apply_norm_le (L : E →L[ℝ] E) (n : ℕ) (x : E) :
    ‖(L ^ n) x‖ ≤ ‖L‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖L ((L ^ n) x)‖ ≤ ‖L‖ * ‖(L ^ n) x‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖L‖ ^ n * ‖x‖) := by gcongr
      _ = ‖L‖ * ‖L‖ ^ n * ‖x‖ := by ring

end PowBound

section Sequences

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `v`-part of the Lyapunov–Perron operator, `C^k v₀ + ∑_{j<k} C^{k-1-j} f(z_j)`, written
through its recursion. -/
noncomputable def vseq (C : V →L[ℝ] V) (f : V × Y → V) (v₀ : V) (z : ℕ → V × Y) : ℕ → V
  | 0 => v₀
  | k + 1 => C (vseq C f v₀ z k) + f (z k)

/-- `vseq` is the manuscript's closed form. -/
theorem vseq_eq_sum (C : V →L[ℝ] V) (f : V × Y → V) (v₀ : V) (z : ℕ → V × Y) (k : ℕ) :
    vseq C f v₀ z k = (C ^ k) v₀ + ∑ j ∈ Finset.range k, (C ^ (k - 1 - j)) (f (z j)) := by
  induction k with
  | zero => simp [vseq]
  | succ k ih =>
    rw [vseq, ih, map_add, map_sum, Finset.sum_range_succ, pow_succ',
      mul_apply_eq_comp]
    have h : ∀ j ∈ Finset.range k, C ((C ^ (k - 1 - j)) (f (z j))) =
        (C ^ (k + 1 - 1 - j)) (f (z j)) := by
      intro j hj
      have hj' : j < k := Finset.mem_range.1 hj
      have : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [this, pow_succ', mul_apply_eq_comp]
    rw [Finset.sum_congr rfl h]
    simp [add_assoc]

/-- The `y`-part of the Lyapunov–Perron operator, `-∑_{m≥0} B^{m+1} g(z_{k+m})`. -/
noncomputable def ytail (B : Y →L[ℝ] Y) (g : V × Y → Y) (z : ℕ → V × Y) (k : ℕ) : Y :=
  -∑' m : ℕ, (B ^ (m + 1)) (g (z (k + m)))

theorem vseq_diff_le (C : V →L[ℝ] V) (f : V × Y → V) (δ : ℝ≥0) (hf : LipschitzWith δ f)
    {γ M : ℝ} (hγa : ‖C‖ < γ) (hM : 0 ≤ M) (v₀ v₁ : V) (z z' : ℕ → V × Y)
    (hzz : ∀ j, ‖z j - z' j‖ ≤ γ ^ j * M) (k : ℕ) :
    ‖vseq C f v₀ z k - vseq C f v₁ z' k‖ ≤ γ ^ k * (‖v₀ - v₁‖ + δ * M / (γ - ‖C‖)) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt (norm_nonneg C) hγa
  have hden : 0 < γ - ‖C‖ := sub_pos.2 hγa
  have hc0 : 0 ≤ (δ : ℝ) * M / (γ - ‖C‖) := div_nonneg (mul_nonneg δ.2 hM) hden.le
  induction k with
  | zero => simp [vseq]; linarith
  | succ k ih =>
    set c := (δ : ℝ) * M / (γ - ‖C‖) with hc
    have hcc : c * (γ - ‖C‖) = δ * M := div_mul_cancel₀ _ hden.ne'
    simp only [vseq]
    calc ‖C (vseq C f v₀ z k) + f (z k) - (C (vseq C f v₁ z' k) + f (z' k))‖
        = ‖C (vseq C f v₀ z k - vseq C f v₁ z' k) + (f (z k) - f (z' k))‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖C (vseq C f v₀ z k - vseq C f v₁ z' k)‖ + ‖f (z k) - f (z' k)‖ := norm_add_le _ _
      _ ≤ ‖C‖ * ‖vseq C f v₀ z k - vseq C f v₁ z' k‖ + δ * ‖z k - z' k‖ :=
          add_le_add (C.le_opNorm _) (hf.norm_sub_le _ _)
      _ ≤ ‖C‖ * (γ ^ k * (‖v₀ - v₁‖ + c)) + δ * (γ ^ k * M) := by
          gcongr
          · exact hzz k
      _ ≤ γ ^ (k + 1) * (‖v₀ - v₁‖ + c) := by
          have h1 : 0 ≤ γ ^ k * ((γ - ‖C‖) * ‖v₀ - v₁‖) :=
            mul_nonneg (pow_nonneg hγ0.le k) (mul_nonneg hden.le (norm_nonneg _))
          have h2 : γ ^ k * (c * (γ - ‖C‖)) = γ ^ k * (δ * M) := by rw [hcc]
          rw [pow_succ]
          nlinarith [h1, h2]

theorem vseq_zero (C : V →L[ℝ] V) (f : V × Y → V) (hf0 : f 0 = 0) (k : ℕ) :
    vseq C f 0 (0 : ℕ → V × Y) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [vseq, ih, hf0]

theorem vseq_orbit (C : V →L[ℝ] V) (f : V × Y → V) (z : ℕ → V × Y)
    (hfwd : ∀ k, (z (k + 1)).1 = C (z k).1 + f (z k)) (k : ℕ) :
    vseq C f (z 0).1 z k = (z k).1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [vseq, ih, hfwd]

theorem tail_term_le (B : Y →L[ℝ] Y) (g : V × Y → Y) (δ : ℝ≥0) (hg : LipschitzWith δ g)
    {γ M : ℝ} (z z' : ℕ → V × Y) (hzz : ∀ j, ‖z j - z' j‖ ≤ γ ^ j * M) (k m : ℕ) :
    ‖(B ^ (m + 1)) (g (z (k + m))) - (B ^ (m + 1)) (g (z' (k + m)))‖ ≤
      (‖B‖ * δ * γ ^ k * M) * (γ * ‖B‖) ^ m := by
  calc ‖(B ^ (m + 1)) (g (z (k + m))) - (B ^ (m + 1)) (g (z' (k + m)))‖
      = ‖(B ^ (m + 1)) (g (z (k + m)) - g (z' (k + m)))‖ := by rw [map_sub]
    _ ≤ ‖B‖ ^ (m + 1) * ‖g (z (k + m)) - g (z' (k + m))‖ := pow_apply_norm_le _ _ _
    _ ≤ ‖B‖ ^ (m + 1) * (δ * (γ ^ (k + m) * M)) := by
        gcongr
        exact (hg.norm_sub_le _ _).trans (by gcongr; exact hzz _)
    _ = (‖B‖ * δ * γ ^ k * M) * (γ * ‖B‖) ^ m := by ring

theorem ytail_summable [CompleteSpace Y] (B : Y →L[ℝ] Y) (g : V × Y → Y) (δ : ℝ≥0)
    (hg : LipschitzWith δ g) (hg0 : g 0 = 0) {γ M : ℝ} (hγ0 : 0 ≤ γ) (hbγ : γ * ‖B‖ < 1)
    (z : ℕ → V × Y) (hz : ∀ j, ‖z j‖ ≤ γ ^ j * M) (k : ℕ) :
    Summable (fun m : ℕ => (B ^ (m + 1)) (g (z (k + m)))) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hγ0 (norm_nonneg B)) hbγ).mul_left
      (‖B‖ * δ * γ ^ k * M)) (fun m => ?_)
  have := tail_term_le B g δ hg z 0 (fun j => by simpa using hz j) k m
  simpa [hg0] using this

theorem ytail_diff_le [CompleteSpace Y] (B : Y →L[ℝ] Y) (g : V × Y → Y) (δ : ℝ≥0)
    (hg : LipschitzWith δ g) (hg0 : g 0 = 0) {γ M M' : ℝ} (hγ0 : 0 ≤ γ) (hbγ : γ * ‖B‖ < 1)
    (z z' : ℕ → V × Y) (hz : ∀ j, ‖z j‖ ≤ γ ^ j * M') (hz' : ∀ j, ‖z' j‖ ≤ γ ^ j * M')
    (hzz : ∀ j, ‖z j - z' j‖ ≤ γ ^ j * M) (k : ℕ) :
    ‖ytail B g z k - ytail B g z' k‖ ≤ γ ^ k * (δ * (‖B‖ / (1 - γ * ‖B‖)) * M) := by
  have hs := ytail_summable B g δ hg hg0 hγ0 hbγ z hz k
  have hs' := ytail_summable B g δ hg hg0 hγ0 hbγ z' hz' k
  have hr0 : 0 ≤ γ * ‖B‖ := mul_nonneg hγ0 (norm_nonneg B)
  unfold ytail
  rw [neg_sub_neg, ← hs'.tsum_sub hs]
  have hsum := (hasSum_geometric_of_lt_one hr0 hbγ).mul_left (‖B‖ * δ * γ ^ k * M)
  refine (tsum_of_norm_bounded hsum (fun m => ?_)).trans (le_of_eq ?_)
  · rw [norm_sub_rev]
    exact tail_term_le B g δ hg z z' hzz k m
  · ring

theorem ytail_zero (B : Y →L[ℝ] Y) (g : V × Y → Y) (hg0 : g 0 = 0) (k : ℕ) :
    ytail B g (0 : ℕ → V × Y) k = 0 := by
  simp [ytail, hg0]

/-- For a bounded orbit, the tail series reproduces the `y`-coordinate. -/
theorem ytail_orbit [CompleteSpace Y] (B : Y →L[ℝ] Y) (g : V × Y → Y) (δ : ℝ≥0)
    (hg : LipschitzWith δ g) (hg0 : g 0 = 0) {γ R : ℝ} (hγ : 1 < γ) (hbγ : γ * ‖B‖ < 1)
    (z : ℕ → V × Y) (hR : ∀ k, ‖z k‖ ≤ R)
    (hback : ∀ k, (z k).2 = B ((z (k + 1)).2 - g (z k))) (k : ℕ) :
    ytail B g z k = (z k).2 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hb0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hb1 : ‖B‖ < 1 := by nlinarith
  -- telescoping
  have tele : ∀ N : ℕ, (z k).2 = (B ^ N) (z (k + N)).2 -
      ∑ m ∈ Finset.range N, (B ^ (m + 1)) (g (z (k + m))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h := hback (k + N)
      rw [Finset.sum_range_succ, ← add_assoc k N 1]
      calc (z k).2 = (B ^ N) (z (k + N)).2 -
            ∑ m ∈ Finset.range N, (B ^ (m + 1)) (g (z (k + m))) := ih
        _ = (B ^ N) (B ((z (k + N + 1)).2 - g (z (k + N)))) -
            ∑ m ∈ Finset.range N, (B ^ (m + 1)) (g (z (k + m))) := by rw [← h]
        _ = _ := by
          rw [pow_succ B N, map_sub]
          simp only [mul_apply_eq_comp, map_sub]
          abel
  have hz : ∀ j, ‖z j‖ ≤ γ ^ j * R := fun j =>
    (hR j).trans (le_mul_of_one_le_left hR0 (one_le_pow₀ hγ.le))
  have hs := ytail_summable B g δ hg hg0 (by linarith) hbγ z hz k
  have hlim1 : Tendsto (fun N : ℕ => (B ^ N) (z (k + N)).2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const R)
    exact (pow_apply_norm_le B N _).trans
      (by gcongr; exact (norm_snd_le _).trans (hR _))
  have hlim := hlim1.sub hs.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun _ : ℕ => (z k).2) atTop
      (𝓝 (0 - ∑' m : ℕ, (B ^ (m + 1)) (g (z (k + m))))) :=
    hlim.congr (fun N => (tele N).symm)
  have := tendsto_nhds_unique tendsto_const_nhds hconst
  rw [ytail, this, zero_sub]

end Sequences

section Operator

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The data and hypotheses of the Lyapunov–Perron construction; `B` plays the role of `A⁻¹`. -/
structure Data (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  C : V →L[ℝ] V
  B : Y →L[ℝ] Y
  γ : ℝ
  δ : ℝ≥0
  f : V × Y → V
  g : V × Y → Y
  one_lt : 1 < γ
  normC_lt : ‖C‖ < γ
  normB_lt : γ * ‖B‖ < 1
  hf : LipschitzWith δ f
  hg : LipschitzWith δ g
  f0 : f 0 = 0
  g0 : g 0 = 0
  q_lt : (δ : ℝ) * max (1 / (γ - ‖C‖)) (‖B‖ / (1 - γ * ‖B‖)) < 1

namespace Data

variable (d : Data V Y)

/-- The contraction constant `q = δ max(1/(γ - a), b/(1 - γ b))`. -/
noncomputable def q : ℝ := (d.δ : ℝ) * max (1 / (d.γ - ‖d.C‖)) (‖d.B‖ / (1 - d.γ * ‖d.B‖))

theorem γ_pos : 0 < d.γ := lt_trans one_pos d.one_lt

theorem q_nonneg : 0 ≤ d.q := by
  refine mul_nonneg d.δ.2 (le_max_of_le_left ?_)
  exact div_nonneg zero_le_one (sub_pos.2 d.normC_lt).le

/-- `z ↦ (k ↦ γ^k • w k)`: from the bounded representative back to the weighted sequence. -/
noncomputable def unscale (w : ℕ → V × Y) : ℕ → V × Y := fun j => d.γ ^ j • w j

/-- The Lyapunov–Perron operator, conjugated by the weights `γ^{-k}`. -/
noncomputable def rawOp (v₀ : V) (w : ℕ → V × Y) : ℕ → V × Y := fun k =>
  (d.γ ^ k)⁻¹ • (vseq d.C d.f v₀ (d.unscale w) k, ytail d.B d.g (d.unscale w) k)

theorem norm_unscale_le {w : ℕ → V × Y} {R : ℝ} (hw : ∀ j, ‖w j‖ ≤ R) (j : ℕ) :
    ‖d.unscale w j‖ ≤ d.γ ^ j * R := by
  rw [unscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg d.γ_pos.le j)]
  exact mul_le_mul_of_nonneg_left (hw j) (pow_nonneg d.γ_pos.le j)

theorem norm_unscale_sub_le {w w' : ℕ → V × Y} {M : ℝ} (hw : ∀ j, ‖w j - w' j‖ ≤ M) (j : ℕ) :
    ‖d.unscale w j - d.unscale w' j‖ ≤ d.γ ^ j * M := by
  rw [unscale, unscale, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg d.γ_pos.le j)]
  exact mul_le_mul_of_nonneg_left (hw j) (pow_nonneg d.γ_pos.le j)

variable [CompleteSpace Y]

/-- The master estimate: `‖(T_{v₀} w)_k - (T_{v₁} w')_k‖ ≤ ‖v₀ - v₁‖ + q M`. -/
theorem rawOp_diff_le (v₀ v₁ : V) {w w' : ℕ → V × Y} {R M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ R) (hw' : ∀ j, ‖w' j‖ ≤ R) (hww : ∀ j, ‖w j - w' j‖ ≤ M) (k : ℕ) :
    ‖d.rawOp v₀ w k - d.rawOp v₁ w' k‖ ≤ ‖v₀ - v₁‖ + d.q * M := by
  have hγk : 0 < d.γ ^ k := pow_pos d.γ_pos k
  have hden : 0 < d.γ - ‖d.C‖ := sub_pos.2 d.normC_lt
  have hv := vseq_diff_le d.C d.f d.δ d.hf d.normC_lt hM v₀ v₁ (d.unscale w) (d.unscale w')
    (d.norm_unscale_sub_le hww) k
  have hy := ytail_diff_le d.B d.g d.δ d.hg d.g0 d.γ_pos.le d.normB_lt (d.unscale w)
    (d.unscale w') (d.norm_unscale_le hw) (d.norm_unscale_le hw') (d.norm_unscale_sub_le hww) k
  have h1 : (d.δ : ℝ) * M / (d.γ - ‖d.C‖) ≤ d.q * M := by
    rw [q, mul_div_assoc, div_eq_mul_one_div M, mul_comm M, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) d.δ.2) hM
  have h2 : (d.δ : ℝ) * (‖d.B‖ / (1 - d.γ * ‖d.B‖)) * M ≤ d.q * M := by
    rw [q]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) d.δ.2) hM
  have hsub : d.rawOp v₀ w k - d.rawOp v₁ w' k = (d.γ ^ k)⁻¹ •
      (vseq d.C d.f v₀ (d.unscale w) k - vseq d.C d.f v₁ (d.unscale w') k,
        ytail d.B d.g (d.unscale w) k - ytail d.B d.g (d.unscale w') k) := by
    simp only [rawOp, ← smul_sub, Prod.mk_sub_mk]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hγk.le),
    inv_mul_le_iff₀ hγk, norm_prod_le_iff]
  constructor
  · exact hv.trans (mul_le_mul_of_nonneg_left (by linarith) hγk.le)
  · refine hy.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (v₀ - v₁)]) hγk.le)

theorem rawOp_zero : d.rawOp 0 0 = 0 := by
  funext k
  have : d.unscale (0 : ℕ → V × Y) = 0 := by funext j; simp [unscale]
  simp [rawOp, this, vseq_zero d.C d.f d.f0, ytail_zero d.B d.g d.g0]

theorem norm_rawOp_le (v₀ : V) (w : ℕ →ᵇ V × Y) (k : ℕ) :
    ‖d.rawOp v₀ w k‖ ≤ ‖v₀‖ + d.q * ‖w‖ := by
  have := d.rawOp_diff_le v₀ 0 (w := w) (w' := 0) (R := ‖w‖) (M := ‖w‖) (norm_nonneg _)
    (fun j => w.norm_coe_le_norm j) (fun j => by simp)
    (fun j => by simpa using w.norm_coe_le_norm j) k
  simpa [d.rawOp_zero] using this

/-- The operator `T_{v₀}` on the bounded representatives `ℕ →ᵇ V × Y`. -/
noncomputable def op (v₀ : V) (w : ℕ →ᵇ V × Y) : ℕ →ᵇ V × Y :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (d.rawOp v₀ w) (‖v₀‖ + d.q * ‖w‖)
    (d.norm_rawOp_le v₀ w)

theorem op_apply (v₀ : V) (w : ℕ →ᵇ V × Y) (k : ℕ) : d.op v₀ w k = d.rawOp v₀ w k := rfl

theorem dist_op_le (v₀ v₁ : V) (w w' : ℕ →ᵇ V × Y) :
    dist (d.op v₀ w) (d.op v₁ w') ≤ ‖v₀ - v₁‖ + d.q * dist w w' := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (add_nonneg (norm_nonneg _)
    (mul_nonneg d.q_nonneg (norm_nonneg _)))).2 (fun k => ?_)
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, op_apply, op_apply]
  refine d.rawOp_diff_le v₀ v₁ (R := max ‖w‖ ‖w'‖) (norm_nonneg _)
    (fun j => (w.norm_coe_le_norm j).trans (le_max_left _ _))
    (fun j => (w'.norm_coe_le_norm j).trans (le_max_right _ _)) (fun j => ?_) k
  simpa using (w - w').norm_coe_le_norm j

theorem contracting (v₀ : V) : ContractingWith (Real.toNNReal d.q) (d.op v₀) := by
  refine ⟨Real.toNNReal_lt_one.2 d.q_lt, LipschitzWith.of_dist_le_mul (fun w w' => ?_)⟩
  rw [Real.coe_toNNReal _ d.q_nonneg]
  simpa using d.dist_op_le v₀ v₀ w w'

variable [CompleteSpace V]

/-- The fixed sequence `z(v̄)` (bounded representative). -/
noncomputable def fp (v₀ : V) : ℕ →ᵇ V × Y :=
  ContractingWith.fixedPoint (d.op v₀) (d.contracting v₀)

/-- The graph map `ψ(v̄) = y_0(v̄)`. -/
noncomputable def psi (v₀ : V) : Y := (d.fp v₀ 0).2

theorem dist_fp_le (v₀ v₁ : V) : dist (d.fp v₀) (d.fp v₁) ≤ ‖v₀ - v₁‖ / (1 - d.q) := by
  have h := (d.contracting v₀).dist_fixedPoint_fixedPoint_of_dist_le' (d.op v₁)
    (ContractingWith.fixedPoint_isFixedPt (d.contracting v₀))
    (ContractingWith.fixedPoint_isFixedPt (d.contracting v₁))
    (C := ‖v₀ - v₁‖) (fun w => by simpa using d.dist_op_le v₀ v₁ w w)
  rwa [Real.coe_toNNReal _ d.q_nonneg] at h

theorem psi_lipschitz : LipschitzWith (Real.toNNReal (1 / (1 - d.q))) d.psi := by
  have hq1 : 0 < 1 - d.q := sub_pos.2 d.q_lt
  refine LipschitzWith.of_dist_le_mul (fun v₀ v₁ => ?_)
  rw [Real.coe_toNNReal _ (div_nonneg zero_le_one hq1.le), dist_eq_norm v₀ v₁]
  calc dist (d.psi v₀) (d.psi v₁) ≤ dist (d.fp v₀ 0) (d.fp v₁ 0) := by
        rw [Prod.dist_eq]; exact le_max_right _ _
    _ ≤ dist (d.fp v₀) (d.fp v₁) := BoundedContinuousFunction.dist_coe_le_dist 0
    _ ≤ ‖v₀ - v₁‖ / (1 - d.q) := d.dist_fp_le v₀ v₁
    _ = 1 / (1 - d.q) * ‖v₀ - v₁‖ := by ring

theorem psi_zero : d.psi 0 = 0 := by
  have hfix : Function.IsFixedPt (d.op 0) 0 := by
    ext k : 1
    rw [op_apply, BoundedContinuousFunction.coe_zero, d.rawOp_zero]
  have : (0 : ℕ →ᵇ V × Y) = d.fp 0 := (d.contracting 0).fixedPoint_unique hfix
  simp [psi, ← this]

/-- `y_0 = ψ(v_0)` for a bounded orbit. -/
theorem graph_zero (z : ℕ → V × Y) {R : ℝ} (hR : ∀ k, ‖z k‖ ≤ R)
    (hfwd : ∀ k, (z (k + 1)).1 = d.C (z k).1 + d.f (z k))
    (hback : ∀ k, (z k).2 = d.B ((z (k + 1)).2 - d.g (z k))) :
    (z 0).2 = d.psi (z 0).1 := by
  have hbd : ∀ k, ‖(d.γ ^ k)⁻¹ • z k‖ ≤ R := by
    intro k
    have hγk : 1 ≤ d.γ ^ k := one_le_pow₀ d.one_lt.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by linarith))]
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
    calc (d.γ ^ k)⁻¹ * ‖z k‖ ≤ 1 * R :=
          mul_le_mul (inv_le_one_of_one_le₀ hγk) (hR k) (norm_nonneg _) zero_le_one
      _ = R := one_mul R
  let w : ℕ →ᵇ V × Y :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => (d.γ ^ k)⁻¹ • z k) R hbd
  have hw : d.unscale w = z := by
    funext j
    simp only [unscale, w, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, smul_smul]
    rw [mul_inv_cancel₀ (pow_ne_zero _ d.γ_pos.ne'), one_smul]
  have hfix : Function.IsFixedPt (d.op (z 0).1) w := by
    ext k : 1
    rw [op_apply, rawOp, hw, vseq_orbit d.C d.f z hfwd,
      ytail_orbit d.B d.g d.δ d.hg d.g0 d.one_lt d.normB_lt z hR hback]
    rfl
  have : w = d.fp (z 0).1 := (d.contracting _).fixedPoint_unique hfix
  rw [psi, ← this]
  simp [w]

/-- Every bounded orbit lies on the graph of `ψ`. -/
theorem graph (z : ℕ → V × Y) {R : ℝ} (hR : ∀ k, ‖z k‖ ≤ R)
    (hfwd : ∀ k, (z (k + 1)).1 = d.C (z k).1 + d.f (z k))
    (hback : ∀ k, (z k).2 = d.B ((z (k + 1)).2 - d.g (z k))) (k : ℕ) :
    (z k).2 = d.psi (z k).1 := by
  have := d.graph_zero (fun j => z (j + k)) (fun j => hR _)
    (fun j => by rw [Nat.add_right_comm]; exact hfwd _)
    (fun j => by rw [Nat.add_right_comm]; exact hback _)
  simpa using this

end Data

end Operator

end FixedPoints.Helpers.LyapunovPerron
