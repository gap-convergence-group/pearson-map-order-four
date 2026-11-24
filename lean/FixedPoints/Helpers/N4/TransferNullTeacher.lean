import Mathlib
import FixedPoints.Defs
import FixedPoints.Cards.GC4.corrOfVec

/-!
# Pulling back null sets through submersion charts into the rank-three stratum

Helpers for the manuscript's route to `GC4.transfer_null_sets` (paragraph "Pulling back the local
null sets" of the proof of Theorem `generic`).

Let `g(v) = det R(v)`, so the rank-three stratum `𝒱₃` is, near each of its points, the level set
`g = 0` with `dg ≠ 0`. Let `Φ : ℝ⁶ → ℝ⁶` map a neighborhood of `a` into `g = 0`, with derivative of
rank at least five at `a`. Then the derivative of `Φ` at `a` maps onto the tangent space `ker dg` of
the stratum (a submersion into `𝒱₃`). Choose a coordinate `j` with `∂ⱼ g ≠ 0`: dropping the `j`th
coordinate is a chart of `𝒱₃` (implicit function theorem). Choose a coordinate `i` that is nonzero
on the kernel of `DΦ(a)`. The map `Θ(v) = (Φ(v) with its jth coordinate replaced by vᵢ)` is a local
coordinate change at `a`, and in these coordinates `Φ` is the projection that forgets the `j`th
coordinate. So the inverse image of a set `S` of zero five-dimensional measure is the image under
the (Lipschitz) inverse of `Θ` of a cylinder `(projection of S) × ℝ`, which is null by the product
formula for Lebesgue measure.
-/

open Set MeasureTheory Filter Module
open scoped Topology ENNReal NNReal

namespace FixedPoints.Helpers.N4TransferNullTeacher

/-- The coordinate projection `ℝ⁶ → ℝ⁵` that forgets the `j`th coordinate. -/
noncomputable def dropCoord (j : Fin 6) : (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.pi fun m => ContinuousLinearMap.proj (j.succAbove m)

lemma dropCoord_apply (j : Fin 6) (x : Fin 6 → ℝ) (m : Fin 5) :
    dropCoord j x m = x (j.succAbove m) := rfl

/-- The chart image of a set of zero five-dimensional Hausdorff measure is Lebesgue null in `ℝ⁵`
(the chart is Lipschitz, and on `ℝ⁵` the five-dimensional Hausdorff measure is Lebesgue measure). -/
lemma dropCoord_image_null (j : Fin 6) {S : Set (Fin 6 → ℝ)}
    (hS : Measure.hausdorffMeasure (5 : ℝ) S = 0) :
    volume (dropCoord j '' S) = 0 := by
  have h := (dropCoord j).lipschitzWith.hausdorffMeasure_image_le (d := (5 : ℝ)) (by norm_num) S
  rw [hS, mul_zero] at h
  have h0 : Measure.hausdorffMeasure ((Fintype.card (Fin 5) : ℕ) : ℝ) (dropCoord j '' S) = 0 := by
    simpa using le_antisymm h bot_le
  rwa [MeasureTheory.hausdorffMeasure_pi_real] at h0

/-- Fubini (product formula): the cylinder over a Lebesgue-null set of the five coordinates other
than `j` is Lebesgue null in `ℝ⁶`. -/
lemma cylinder_null (j : Fin 6) {D : Set (Fin 5 → ℝ)} (hD : volume D = 0) :
    volume {x : Fin 6 → ℝ | dropCoord j x ∈ D} = 0 := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) j
  have hset : {x : Fin 6 → ℝ | dropCoord j x ∈ D} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) j) ⁻¹' (univ ×ˢ D) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and]
    rfl
  rw [hset, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
  have hD' : (volume : Measure (Fin 5 → ℝ)) D = 0 := hD
  simp only [MeasureTheory.volume_pi] at hD' ⊢
  rw [hD', mul_zero]

/-- A Lipschitz map of `ℝ⁶` into itself maps Lebesgue-null sets to Lebesgue-null sets. -/
lemma lipschitzOn_image_null' {f : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {K : ℝ≥0} {s : Set (Fin 6 → ℝ)}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) : volume (f '' s) = 0 := by
  have hH : Measure.hausdorffMeasure ((Fintype.card (Fin 6) : ℕ) : ℝ) s = 0 := by
    rwa [MeasureTheory.hausdorffMeasure_pi_real]
  have h := hf.hausdorffMeasure_image_le (d := ((Fintype.card (Fin 6) : ℕ) : ℝ)) (by positivity)
  rw [hH, mul_zero] at h
  have h0 := le_antisymm h bot_le
  rwa [MeasureTheory.hausdorffMeasure_pi_real] at h0

/-- A nonzero linear functional on `ℝ⁶` is nonzero on some coordinate vector. -/
lemma exists_coord_ne_zero {ℓ : (Fin 6 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ j : Fin 6, ℓ (Pi.single j 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hℓ
  ext x
  rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hs : (Pi.single l (x l) : Fin 6 → ℝ) = x l • Pi.single l 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hs, map_smul, h l, smul_zero]

/-- The kernel of a linear map `ℝ⁶ → ℝ⁶` of rank at least five has a coordinate on which it is
injective. -/
lemma exists_coord_injective_on_ker {L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)}
    (hL : 5 ≤ finrank ℝ (LinearMap.range L.toLinearMap)) :
    ∃ i : Fin 6, ∀ x, L x = 0 → x i = 0 → x = 0 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [Module.finrank_fin_fun] at hsum
  have hker : finrank ℝ (LinearMap.ker L.toLinearMap) ≤ 1 := by omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hker
  by_cases hw0 : (w : Fin 6 → ℝ) = 0
  · refine ⟨0, fun x hx _ => ?_⟩
    obtain ⟨c, hc⟩ := hw ⟨x, hx⟩
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul, hw0, smul_zero] at this
    exact this.symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    refine ⟨i, fun x hx hxi => ?_⟩
    obtain ⟨c, hc⟩ := hw ⟨x, hx⟩
    have hcx := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at hcx
    have hci : c * (w : Fin 6 → ℝ) i = 0 := by
      rw [← hxi, ← hcx]; rfl
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hci with h | h
      · exact h
      · exact absurd h hi
    rw [← hcx, hc0, zero_smul]

/-- **Submersion chart.** Let `Φ : ℝ⁶ → ℝ⁶` have strict derivative `D` at `a`, with `rank D ≥ 5`,
and let `g : ℝ⁶ → ℝ` be differentiable at `Φ a` with `dg(Φ a) ≠ 0` and `g ∘ Φ = 0` near `a`.
Then there is a neighborhood `U` of `a` such that, for every `S ⊆ ℝ⁶` of zero five-dimensional
Hausdorff measure, the set of `v ∈ U` with `Φ v ∈ S` is Lebesgue null. -/
theorem submersion_chart_null {Φ : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {a : Fin 6 → ℝ}
    {D : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)} (hΦ : HasStrictFDerivAt Φ D a)
    (hrank : 5 ≤ finrank ℝ (LinearMap.range D.toLinearMap))
    {g : (Fin 6 → ℝ) → ℝ} (hg : DifferentiableAt ℝ g (Φ a)) (hg0 : fderiv ℝ g (Φ a) ≠ 0)
    (hgΦ : ∀ᶠ v in 𝓝 a, g (Φ v) = 0) :
    ∃ U ∈ 𝓝 a, ∀ S : Set (Fin 6 → ℝ), Measure.hausdorffMeasure (5 : ℝ) S = 0 →
      volume {v | v ∈ U ∧ Φ v ∈ S} = 0 := by
  classical
  set g' := fderiv ℝ g (Φ a) with hg'def
  -- The image of `Φ` lies in the level set `g = 0`, so `DΦ(a)` maps into `ker dg(Φ a)`.
  have htan : ∀ x, g' (D x) = 0 := by
    have hcomp : fderiv ℝ (g ∘ Φ) a = g'.comp D :=
      fderiv_comp a hg hΦ.differentiableAt ▸ by rw [hΦ.hasFDerivAt.fderiv]
    have hzero : fderiv ℝ (g ∘ Φ) a = 0 := by
      have hev : (g ∘ Φ) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := hgΦ.mono fun v hv => hv
      rw [hev.fderiv_eq]
      exact fderiv_const_apply 0
    intro x
    have := congrArg (fun T : (Fin 6 → ℝ) →L[ℝ] ℝ => T x) (hcomp.symm.trans hzero)
    simpa using this
  -- A coordinate `j` with `∂ⱼ g ≠ 0`: forgetting it is a chart of the stratum.
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hg0
  -- A coordinate `i` on which the kernel of `DΦ(a)` is injective.
  obtain ⟨i, hi⟩ := exists_coord_injective_on_ker hrank
  -- The coordinate change `Θ`: replace the `j`th coordinate of `Φ v` by `vᵢ`.
  let φ : Fin 6 → (Fin 6 → ℝ) → ℝ := fun l v => if l = j then v i else Φ v l
  let φ' : Fin 6 → ((Fin 6 → ℝ) →L[ℝ] ℝ) := fun l =>
    if l = j then ContinuousLinearMap.proj i else (ContinuousLinearMap.proj l).comp D
  let Θ : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun v l => φ l v
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi φ'
  have hL : ∀ x l, L x l = if l = j then x i else D x l := by
    intro x l
    by_cases hl : l = j <;> simp [L, φ', hl]
  have hΘ : HasStrictFDerivAt Θ L a := by
    apply hasStrictFDerivAt_pi.mpr
    intro l
    by_cases hl : l = j
    · simp only [φ, φ', hl, ite_true]
      exact hasStrictFDerivAt_apply i a
    · simp only [φ, φ', hl, ite_false]
      exact (hasStrictFDerivAt_pi'.mp hΦ) l
  -- `DΘ(a)` is injective: the submersion `DΦ(a)` onto `ker dg` plus the free coordinate `i`.
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ l, L x l = 0 := fun l => congrFun hx l
    have hxi : x i = 0 := by simpa [hL] using hx' j
    have hDl : ∀ l, l ≠ j → D x l = 0 := fun l hl => by simpa [hL, hl] using hx' l
    have hDx : D x = D x j • Pi.single j 1 := by
      ext l
      by_cases hl : l = j
      · subst hl; simp
      · simp [hDl l hl, hl]
    have hgD := htan x
    rw [hDx, map_smul, smul_eq_mul] at hgD
    have hDj : D x j = 0 := (mul_eq_zero.mp hgD).resolve_right hj
    have hD0 : D x = 0 := by rw [hDx, hDj, zero_smul]
    exact hi x hD0 hxi
  let Le : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hLe : (Le : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) = L := by
    ext x : 1
    rfl
  have hΘe : HasStrictFDerivAt Θ (Le : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) a := hLe ▸ hΘ
  -- The inverse coordinate change is Lipschitz near `Θ a`.
  obtain ⟨K, T, hT, hLip⟩ := hΘe.to_localInverse.exists_lipschitzOnWith
  let I := hΘe.toOpenPartialHomeomorph Θ
  have haI : a ∈ I.source := hΘe.mem_toOpenPartialHomeomorph_source
  refine ⟨I.source ∩ Θ ⁻¹' T,
    inter_mem (I.open_source.mem_nhds haI) (hΘe.continuousAt.preimage_mem_nhds hT), ?_⟩
  intro S hS
  -- In the coordinates `Θ`, `Φ` is the projection forgetting the `j`th coordinate: the inverse
  -- image of `S` is the inverse-chart image of a cylinder over the chart image of `S`.
  have hcyl := cylinder_null j (dropCoord_image_null j hS)
  have hnull := lipschitzOn_image_null' (hLip.mono inter_subset_right)
    (measure_mono_null inter_subset_left hcyl)
  apply measure_mono_null _ hnull
  rintro v ⟨⟨hvI, hvT⟩, hvS⟩
  refine ⟨Θ v, ⟨⟨Φ v, hvS, ?_⟩, hvT⟩, I.left_inv hvI⟩
  funext m
  simp only [dropCoord_apply, Θ, φ, Fin.succAbove_ne j m, ite_false]

/-! ### Facts about the coordinates `R(v)` -/

open Matrix in
/-- The coordinate matrix `R(v)` depends continuously on `v`. -/
lemma corrOfVec_continuous : Continuous GC4.corrOfVec := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  fin_cases r <;> fin_cases c <;> first | exact continuous_const | exact continuous_apply _

open Matrix in
/-- `R(v)` is symmetric. -/
lemma corrOfVec_isHermitian (v : Fin 6 → ℝ) : (GC4.corrOfVec v).IsHermitian := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [GC4.corrOfVec]

/-- `R(v)` determines `v`. -/
lemma corrOfVec_injective : Function.Injective GC4.corrOfVec := by
  intro v w h
  have e : ∀ r c : Fin 4, GC4.corrOfVec v r c = GC4.corrOfVec w r c := fun r c => by rw [h]
  funext m
  fin_cases m
  · simpa [GC4.corrOfVec] using e 0 1
  · simpa [GC4.corrOfVec] using e 0 2
  · simpa [GC4.corrOfVec] using e 0 3
  · simpa [GC4.corrOfVec] using e 1 2
  · simpa [GC4.corrOfVec] using e 1 3
  · simpa [GC4.corrOfVec] using e 2 3

open Matrix in
/-- The positive definite interior `𝓔₄°`, in coordinates, is open: positivity of the quadratic
form on the unit sphere persists under small perturbations (compactness of the sphere). -/
lemma isOpen_posDef_coords : IsOpen {v : Fin 6 → ℝ | (GC4.corrOfVec v).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have hc : Continuous fun p : (Fin 6 → ℝ) × (Fin 4 → ℝ) =>
      p.2 ⬝ᵥ (GC4.corrOfVec p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct
      ((corrOfVec_continuous.comp continuous_fst).matrix_mulVec continuous_snd)
  have he : ∀ᶠ w in 𝓝 v, ∀ x ∈ Metric.sphere (0 : Fin 4 → ℝ) 1,
      0 < x ⬝ᵥ (GC4.corrOfVec w *ᵥ x) := by
    refine (isCompact_sphere (0 : Fin 4 → ℝ) 1).eventually_forall_of_forall_eventually ?_
    intro x hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩
    have hpos : 0 < x ⬝ᵥ (GC4.corrOfVec v *ᵥ x) := by
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hv).2 hx0
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  filter_upwards [he] with w hw
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨corrOfVec_isHermitian w, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy := hw (‖x‖⁻¹ • x) (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx))
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hy
  have hk : 0 < ‖x‖⁻¹ * ‖x‖⁻¹ := mul_pos (inv_pos.mpr hn) (inv_pos.mpr hn)
  have : 0 < ‖x‖⁻¹ * ‖x‖⁻¹ * (x ⬝ᵥ (GC4.corrOfVec w *ᵥ x)) := by nlinarith
  simpa using (pos_of_mul_pos_right this hk.le)

open Matrix in
/-- A `4 × 4` matrix of rank at most three is singular. -/
lemma det_eq_zero_of_rank_le_three {A : Matrix (Fin 4) (Fin 4) ℝ} (h : A.rank ≤ 3) :
    A.det = 0 := by
  by_contra hd
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)
  have hr := Matrix.rank_of_isUnit A hu
  simp only [Fintype.card_fin] at hr
  omega

/-- Five-dimensional measure zero in the Euclidean metric gives five-dimensional measure zero in
the product metric of `Fin 6 → ℝ` (the identification is Lipschitz). -/
lemma hausdorff_five_of_euclidean {S : Set (Fin 6 → ℝ)}
    (hS : Measure.hausdorffMeasure (5 : ℝ) ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) = 0) :
    Measure.hausdorffMeasure (5 : ℝ) S = 0 := by
  have hSe : S = (EuclideanSpace.equiv (Fin 6) ℝ) ''
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) := by
    rw [Set.image_image]
    simp only [ContinuousLinearEquiv.apply_symm_apply, Set.image_id']
  have h := (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap.lipschitzWith
    |>.hausdorffMeasure_image_le (d := (5 : ℝ)) (by norm_num)
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S)
  rw [hS, mul_zero] at h
  rw [hSe]
  exact le_antisymm h bot_le

end FixedPoints.Helpers.N4TransferNullTeacher
