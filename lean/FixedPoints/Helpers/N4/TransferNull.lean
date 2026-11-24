import Mathlib
import FixedPoints.Defs
import FixedPoints.GC4Coords
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Helpers.N4.AnalyticNull
import FixedPoints.Helpers.N4.Basic
import FixedPoints.Helpers.N4.Coord
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Rank0
import FixedPoints.Helpers.N4.RankPreimage
import FixedPoints.Helpers.N4.RankStart

/-!
# Transfer of null sets

If `S ⊆ ℝ⁶` has five-dimensional Hausdorff measure zero for the Euclidean metric, then for every
`k` the set of legal starting coordinates `v` whose `k`-th Pearson iterate has coordinates in `S`
is a Lebesgue null set. This is the version of `GC4.transfer_small_sets` with the hypothesis
"Hausdorff dimension less than five" weakened to "five-dimensional Hausdorff measure zero".
-/

open Set MeasureTheory FixedPoints FixedPoints.GC4

namespace FixedPoints.Helpers.N4TransferNull
section Helpers

open scoped Topology ENNReal NNReal
open FixedPoints.Helpers.N4 FixedPoints.Helpers.N4Iterate

/-- Metric bridge: a subset of `Fin 6 → ℝ` whose copy in Euclidean space has five-dimensional
Hausdorff measure zero also has five-dimensional Hausdorff measure zero for the supremum metric. -/
lemma hausdorffMeasure_eq_zero_of_euclidean {S : Set (Fin 6 → ℝ)}
    (hS : MeasureTheory.Measure.hausdorffMeasure (5 : ℝ)
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) = 0) :
    MeasureTheory.Measure.hausdorffMeasure (5 : ℝ) S = 0 := by
  have himage : S = (EuclideanSpace.equiv (Fin 6) ℝ) ''
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) := by
    rw [Set.image_image]
    simp only [ContinuousLinearEquiv.apply_symm_apply, Set.image_id']
  have h := ((EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap.lipschitzWith
    ).hausdorffMeasure_image_le (d := (5 : ℝ)) (by norm_num)
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S)
  rw [hS, mul_zero] at h
  rw [himage]
  exact le_antisymm h bot_le

/-- The linear image in `ℝ^m` of a set of `m`-dimensional Hausdorff measure zero is Lebesgue
null. -/
lemma projection_image_null_of_hausdorffMeasure_eq_zero {m : ℕ}
    (p : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ))
    {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) S = 0) :
    volume (p '' S) = 0 := by
  have h := p.lipschitzWith.hausdorffMeasure_image_le (d := (m : ℝ)) (Nat.cast_nonneg m) S
  rw [hS, mul_zero] at h
  have h0 : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (p '' S) = 0 :=
    le_antisymm h bot_le
  rw [← hausdorffMeasure_pi_real (ι := Fin m)]
  simpa only [Fintype.card_fin] using h0

/-- Let `Ω ⊆ ℝ^(m+1)` be open, `G : ℝ^(m+1) → ℝ^(m+1)` continuously differentiable on `Ω`, and
`S ⊆ ℝ^(m+1)` of `m`-dimensional Hausdorff measure zero. Then the set of `v ∈ Ω` such that the
derivative of `G` at `v` has rank at least `m` and `G v ∈ S` has Lebesgue measure zero. -/
theorem volume_preimage_eq_zero_of_rank_of_hausdorffMeasure_eq_zero {m : ℕ}
    {Ω : Set (Fin (m + 1) → ℝ)} (hΩ : IsOpen Ω)
    {G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)} (hG : ContDiffOn ℝ 1 G Ω)
    {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) S = 0) :
    volume {v | v ∈ Ω ∧
      m ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ G v).toLinearMap) ∧ G v ∈ S} = 0 := by
  classical
  apply measure_null_of_locally_null
  intro a ha
  obtain ⟨p, hp⟩ :=
    FixedPoints.Helpers.RankPreimage.exists_surjective_projection (fderiv ℝ G a) ha.2.1
  obtain ⟨q, e, he⟩ :=
    FixedPoints.Helpers.RankPreimage.exists_completing_functional (p.comp (fderiv ℝ G a)) hp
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
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      projection_image_null_of_hausdorffMeasure_eq_zero p hS, zero_mul]
  let : Measure.IsAddHaarMeasure (volume : Measure ((Fin m → ℝ) × ℝ)) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
    infer_instance
  have hnull : volume (hΨ.localInverse Ψ e a '' (((p '' S) ×ˢ (univ : Set ℝ)) ∩ T)) = 0 :=
    FixedPoints.Helpers.RankPreimage.lipschitzOn_image_null (by simp [Module.finrank_prod])
      (hLip.mono inter_subset_right) (measure_mono_null inter_subset_left hprod)
  apply measure_mono_null _ hnull
  rintro x ⟨hx, hxV⟩
  refine ⟨Ψ x, ⟨⟨⟨G x, hx.2.2, rfl⟩, mem_univ _⟩, hxV.2⟩, ?_⟩
  exact I.left_inv hxV.1

/-- The determinant of a matrix whose entries are analytic at `v` is analytic at `v`. -/
lemma determinant_analyticAt {n : ℕ}
    (A : (Fin 6 → ℝ) → Matrix (Fin n) (Fin n) ℝ) (v : Fin 6 → ℝ)
    (hA : ∀ i j, AnalyticAt ℝ (fun w => A w i j) v) :
    AnalyticAt ℝ (fun w => (A w).det) v := by
  have h : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun w => (A w).det) v := by
    simp only [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    apply contDiffAt_prod
    intro i _
    exact (hA (σ i) i).contDiffAt
  exact h.analyticAt

/-- The leading `5 × 5` minor of the derivative of the `k`-th iterate of the coordinate map. -/
noncomputable def leadingMinor (k : ℕ) (v : Fin 6 → ℝ) : ℝ :=
  ((LinearMap.toMatrix' (fderiv ℝ (coordMap^[k]) v).toLinearMap).submatrix
    (Fin.castSucc : Fin 5 → Fin 6) Fin.castSucc).det

/-- The leading minor is analytic on the positive definite coordinates. -/
lemma leadingMinor_analytic (k : ℕ) :
    AnalyticOnNhd ℝ (leadingMinor k) posDefSet := by
  intro v hv
  apply determinant_analyticAt
  intro i j
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply]
  have hf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fderiv ℝ (coordMap^[k])) v :=
    ((iterate_analytic k v hv).contDiffAt).fderiv_right le_top
  have he : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun w => fderiv ℝ (coordMap^[k]) w (Pi.single j.castSucc 1)) v :=
    hf.clm_apply contDiffAt_const
  exact ((contDiffAt_apply ℝ ℝ i.castSucc _).comp v he).analyticAt

/-- The zero set of the leading minor inside the positive definite coordinates is Lebesgue
null. -/
lemma leadingMinor_zero_null (k : ℕ) :
    volume {v | v ∈ posDefSet ∧ leadingMinor k v = 0} = 0 := by
  exact FixedPoints.Helpers.AnalyticNull.volume_zero_set_eq_zero
    posDefSet_open posDefSet_convex.isPreconnected (leadingMinor_analytic k)
    ⟨0, zero_mem_posDefSet, FixedPoints.Helpers.N4Rank.rank_facts.1 k⟩

end Helpers
/-- See the module docstring. -/
theorem transfer_null_sets (S : Set (Fin 6 → ℝ)) (k : ℕ)
    (hS : MeasureTheory.Measure.hausdorffMeasure (5 : ℝ)
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) = 0) :
    MeasureTheory.volume
      {v : Fin 6 → ℝ | NaturalDomain (GC4.corrOfVec v) ∧
        (∀ j : ℕ, j ≤ k → NaturalDomain (pearson^[j] (GC4.corrOfVec v))) ∧
        ∃ z ∈ S, pearson^[k] (GC4.corrOfVec v) = GC4.corrOfVec z} = 0 := by
  classical
  have hsup : MeasureTheory.Measure.hausdorffMeasure (5 : ℝ) S = 0 :=
    hausdorffMeasure_eq_zero_of_euclidean hS
  have hregular : volume {v : Fin 6 → ℝ | v ∈ FixedPoints.Helpers.N4.posDefSet ∧
      5 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (coordMap^[k]) v).toLinearMap) ∧
      coordMap^[k] v ∈ S} = 0 :=
    volume_preimage_eq_zero_of_rank_of_hausdorffMeasure_eq_zero (m := 5)
      FixedPoints.Helpers.N4Iterate.posDefSet_open
      (FixedPoints.Helpers.N4Iterate.iterate_analytic k).contDiffOn_of_completeSpace
      (by exact_mod_cast hsup)
  apply measure_mono_null _
    (measure_union_null FixedPoints.Helpers.N4RankStart.singular_start_null
      (measure_union_null (leadingMinor_zero_null k) hregular))
  rintro v ⟨hv, _, z, hz, heq⟩
  by_cases hp : v ∈ FixedPoints.Helpers.N4.posDefSet
  · by_cases hm : leadingMinor k v = 0
    · exact Or.inr (Or.inl ⟨hp, hm⟩)
    · refine Or.inr (Or.inr ⟨hp, ?_, ?_⟩)
      · exact FixedPoints.Helpers.N4Rank.rank_of_minor _ hm
      · have he : coordMap^[k] v = z :=
          FixedPoints.Helpers.N4Coord.corr_injective
            ((FixedPoints.Helpers.N4Iterate.coordMap_iterate_legal v hv k).2.trans heq)
        exact he ▸ hz
  · exact Or.inl (FixedPoints.Helpers.N4Iterate.det_zero_of_not_posDef v hv hp)

end FixedPoints.Helpers.N4TransferNull
