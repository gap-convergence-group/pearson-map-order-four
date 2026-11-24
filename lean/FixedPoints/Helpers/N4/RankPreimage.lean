import Mathlib

/-!
# Preimages of small sets under maps of rank at least `m`

Let `G` be continuously differentiable on an open subset of `ℝ^(m+1)` with values in `ℝ^(m+1)`, and let
`S ⊆ ℝ^(m+1)` have Hausdorff dimension less than `m`. Then the set of points where the derivative of `G`
has rank at least `m` and whose image lies in `S` has Lebesgue measure zero.
-/

open MeasureTheory Set

namespace FixedPoints.Helpers.RankPreimage
open scoped Topology ENNReal NNReal

/-- Select `m` independent output directions of a linear map of rank at least `m`. -/
lemma exists_surjective_projection {m : ℕ}
    (L : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))
    (hL : m ≤ Module.finrank ℝ (LinearMap.range L.toLinearMap)) :
    ∃ p : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ),
      Function.Surjective (p.comp L) := by
  classical
  obtain ⟨i, hi⟩ :=
    (finrank_le_iff_exists_linearMap (R := ℝ)
      (M := Fin m → ℝ) (M' := LinearMap.range L.toLinearMap)).mp (by simpa using hL)
  let j := (LinearMap.range L.toLinearMap).subtype.comp i
  have hj : Function.Injective j := Subtype.val_injective.comp hi
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨p.toContinuousLinearMap, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := (i y).property
  refine ⟨x, ?_⟩
  change p (L.toLinearMap x) = y
  rw [hx]
  exact LinearMap.congr_fun hp y

/-- Complete a surjective map of codimension one by a linear functional. -/
lemma exists_completing_functional {m : ℕ}
    (f : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ))
    (hf : Function.Surjective f) :
    ∃ q : (Fin (m + 1) → ℝ) →L[ℝ] ℝ,
    ∃ e : (Fin (m + 1) → ℝ) ≃L[ℝ] ((Fin m → ℝ) × ℝ),
      (e : (Fin (m + 1) → ℝ) →L[ℝ] ((Fin m → ℝ) × ℝ)) = f.prod q := by
  classical
  have hdim : Module.finrank ℝ f.ker = 1 := by
    have h := f.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf] at h
    simpa using h
  let k : f.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨W, hW⟩ := f.ker.exists_isCompl
  let r : (Fin (m + 1) → ℝ) →L[ℝ] f.ker :=
    (f.ker.projectionOnto W hW).toContinuousLinearMap
  let q := k.toContinuousLinearMap.comp r
  have hq : ∀ x : f.ker, q x = k x := by
    intro x
    change k (f.ker.projectionOnto W hW x) = k x
    rw [Submodule.projectionOnto_apply_left]
  have hinj : Function.Injective (f.prod q) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    have hfx : f (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.fst hxy
    have hqx : q (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.snd hxy
    have hmem : x - y ∈ f.ker := hfx
    have hk : k (⟨x - y, hmem⟩ : f.ker) = 0 := by
      rw [← hq]
      exact hqx
    have hz := k.injective (hk.trans k.map_zero.symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  have hsurj : Function.Surjective (f.prod q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).mp hinj
  refine ⟨q, ContinuousLinearEquiv.ofBijective (f.prod q)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj), rfl⟩

/-- Lipschitz maps between real spaces of equal dimension preserve Haar-null sets. -/
lemma lipschitzOn_image_null
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {g : E → F} {s : Set E} {K : ℝ≥0} (hg : LipschitzOnWith K g s)
    (hs : volume s = 0) : volume (g '' s) = 0 := by
  have hsH : Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) s = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ volume hs
  have himage : Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) (g '' s) = 0 := by
    apply le_antisymm _ bot_le
    have h := hg.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (by positivity)
    rw [hsH, mul_zero, hdim] at h
    exact h
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume _ himage

/-- The linear image of a set of dimension less than `m` is null in `ℝ^m`. -/
lemma projection_image_null {m : ℕ}
    (p : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ))
    {S : Set (Fin (m + 1) → ℝ)} (hS : dimH S < (m : ENNReal)) :
    volume (p '' S) = 0 := by
  have hdim : dimH (p '' S) < (m : ENNReal) :=
    (p.lipschitzWith.dimH_image_le S).trans_lt hS
  have h := hausdorffMeasure_of_dimH_lt (d := (m : ℝ≥0)) (by simpa using hdim)
  rw [← hausdorffMeasure_pi_real (ι := Fin m)]
  simpa only [Fintype.card_fin, NNReal.coe_natCast] using h
/-- Let `Ω ⊆ ℝ^(m+1)` be open, `G : ℝ^(m+1) → ℝ^(m+1)` continuously differentiable on `Ω`, and
`S ⊆ ℝ^(m+1)` with `dimH S < m`. Then the set of `v ∈ Ω` such that the derivative of `G` at `v` has
rank at least `m` and `G v ∈ S` has Lebesgue measure zero. -/
theorem volume_preimage_eq_zero_of_rank {m : ℕ} {Ω : Set (Fin (m + 1) → ℝ)} (hΩ : IsOpen Ω)
    {G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)} (hG : ContDiffOn ℝ 1 G Ω)
    {S : Set (Fin (m + 1) → ℝ)} (hS : dimH S < (m : ENNReal)) :
    volume {v | v ∈ Ω ∧
      m ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ G v).toLinearMap) ∧ G v ∈ S} = 0 := by
  classical
  apply measure_null_of_locally_null
  intro a ha
  obtain ⟨p, hp⟩ := exists_surjective_projection (fderiv ℝ G a) ha.2.1
  obtain ⟨q, e, he⟩ := exists_completing_functional (p.comp (fderiv ℝ G a)) hp
  let Ψ : (Fin (m + 1) → ℝ) → ((Fin m → ℝ) × ℝ) := fun x => (p (G x), q x)
  have hG' : HasStrictFDerivAt G (fderiv ℝ G a) a :=
    (hG.contDiffAt (hΩ.mem_nhds ha.1)).hasStrictFDerivAt one_ne_zero
  have hΨ : HasStrictFDerivAt Ψ
      (e : (Fin (m + 1) → ℝ) →L[ℝ] ((Fin m → ℝ) × ℝ)) a := by
    rw [he]
    exact ((p.hasStrictFDerivAt).comp a hG').prodMk q.hasStrictFDerivAt
  obtain ⟨K, T, hT, hLip⟩ := hΨ.to_localInverse.exists_lipschitzOnWith
  let I := hΨ.toOpenPartialHomeomorph Ψ
  let V := I.source ∩ Ψ ⁻¹' T
  have haI : a ∈ I.source := hΨ.mem_toOpenPartialHomeomorph_source
  have hV : V ∈ 𝓝 a :=
    Filter.inter_mem (I.open_source.mem_nhds haI)
      (hΨ.continuousAt.preimage_mem_nhds hT)
  refine ⟨_ ∩ V, Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds hV), ?_⟩
  have hprod : volume ((p '' S) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, projection_image_null p hS, zero_mul]
  let : Measure.IsAddHaarMeasure (volume : Measure ((Fin m → ℝ) × ℝ)) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
    infer_instance
  have hnull : volume (hΨ.localInverse Ψ e a '' (((p '' S) ×ˢ (univ : Set ℝ)) ∩ T)) = 0 :=
    lipschitzOn_image_null (by simp [Module.finrank_prod])
      (hLip.mono inter_subset_right) (measure_mono_null inter_subset_left hprod)
  apply measure_mono_null _ hnull
  rintro x ⟨hx, hxV⟩
  refine ⟨Ψ x, ⟨⟨⟨G x, hx.2.2, rfl⟩, mem_univ _⟩, hxV.2⟩, ?_⟩
  exact I.left_inv hxV.1

end FixedPoints.Helpers.RankPreimage
