import Mathlib

/-!
# The zero set of a real analytic function has measure zero

A real analytic function on a connected open subset of `ℝⁿ` that is not identically zero there has a
zero set of Lebesgue measure zero. Mathlib has the one-variable fact (isolated zeros) and the identity
theorem in several variables, but not this statement.
-/

open MeasureTheory Set

namespace FixedPoints.Helpers.AnalyticNull
open Filter Topology

lemma measurable_zero_set {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContinuousOn f U) : MeasurableSet {x | x ∈ U ∧ f x = 0} := by
  have ho : IsOpen (U ∩ f ⁻¹' ({0}ᶜ)) :=
    hf.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  convert hU.measurableSet.diff ho.measurableSet using 1
  ext x
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff,
    mem_singleton_iff]
  tauto

lemma real_zero_set_null {U : Set ℝ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f U) (hne : ∃ x ∈ U, f x ≠ 0) :
    volume {x | x ∈ U ∧ f x = 0} = 0 := by
  have hn : ¬ EqOn f 0 U := by
    rintro hz
    obtain ⟨x, hx, hfx⟩ := hne
    exact hfx (hz hx)
  have hd := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hc).resolve_left hn
  have ha : ∀ᵐ x ∂volume.restrict U, f x ≠ 0 :=
    ae_restrict_le_codiscreteWithin hU.measurableSet hd
  have hb := (ae_restrict_iff' hU.measurableSet).mp ha
  simpa only [ae_iff, not_imp, not_not] using hb

lemma box_zero_set_null {n : ℕ}
    (ih : ∀ (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
      IsOpen U → IsPreconnected U → AnalyticOnNhd ℝ f U →
      (∃ x ∈ U, f x ≠ 0) → volume {x | x ∈ U ∧ f x = 0} = 0)
    {I : Set ℝ} {V : Set (Fin n → ℝ)} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hV : IsOpen V) (hVc : IsPreconnected V) {f : ℝ × (Fin n → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (I ×ˢ V)) (hne : ∃ p ∈ I ×ˢ V, f p ≠ 0) :
    volume {p | p ∈ I ×ˢ V ∧ f p = 0} = 0 := by
  obtain ⟨⟨t₀, y₀⟩, ⟨ht₀, hy₀⟩, hf₀⟩ := hne
  have hs : AnalyticOnNhd ℝ (fun y => f (t₀, y)) V := by
    intro y hy
    exact (hf (t₀, y) ⟨ht₀, hy⟩).comp (analyticAt_const.prod analyticAt_id)
  have hz := ih V (fun y => f (t₀, y)) hV hVc hs ⟨y₀, hy₀, hf₀⟩
  have ha : ∀ᵐ y ∂volume, ¬ (y ∈ V ∧ f (t₀, y) = 0) := by
    simpa only [ae_iff, not_not] using hz
  change (volume.prod volume) {p | p ∈ I ×ˢ V ∧ f p = 0} = 0
  rw [Measure.prod_apply_symm (measurable_zero_set (hI.prod hV) hf.continuousOn)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ha] with y hy
  by_cases hyV : y ∈ V
  · have hfy : AnalyticOnNhd ℝ (fun t => f (t, y)) I := by
      intro t ht
      exact (hf (t, y) ⟨ht, hyV⟩).comp
        (f := fun t : ℝ => (t, y)) (analyticAt_id.prod analyticAt_const)
    have hn : f (t₀, y) ≠ 0 := fun h => hy ⟨hyV, h⟩
    simpa [hyV] using real_zero_set_null hI hIc hfy ⟨t₀, ht₀, hn⟩
  · simp [hyV]

lemma product_zero_set_null {n : ℕ}
    (ih : ∀ (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
      IsOpen U → IsPreconnected U → AnalyticOnNhd ℝ f U →
      (∃ x ∈ U, f x ≠ 0) → volume {x | x ∈ U ∧ f x = 0} = 0)
    {U : Set (ℝ × (Fin n → ℝ))} (hU : IsOpen U) (hc : IsPreconnected U)
    {f : ℝ × (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U)
    (hne : ∃ p ∈ U, f p ≠ 0) : volume {p | p ∈ U ∧ f p = 0} = 0 := by
  apply measure_null_of_locally_null
  intro p hp
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU p hp.1
  let I := Metric.ball p.1 r
  let V := Metric.ball p.2 r
  have hI : IsOpen I := Metric.isOpen_ball
  have hV : IsOpen V := Metric.isOpen_ball
  have hbox : I ×ˢ V ⊆ U := by
    simpa only [I, V, ball_prod_same, Prod.mk.eta] using hsub
  have hpn : I ×ˢ V ∈ 𝓝 p :=
    (hI.prod hV).mem_nhds ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  have hn : ∃ q ∈ I ×ˢ V, f q ≠ 0 := by
    by_contra h
    push Not at h
    have he : f =ᶠ[𝓝 p] 0 := by
      filter_upwards [hpn] with q hq
      exact h q hq
    have hz := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hp.1 he
    obtain ⟨q, hq, hfq⟩ := hne
    exact hfq (hz hq)
  refine ⟨{q | q ∈ I ×ˢ V ∧ f q = 0}, ?_, ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hpn, self_mem_nhdsWithin] with q hq hqz
    exact ⟨hq, hqz.2⟩
  · exact box_zero_set_null ih hI (convex_ball _ _).isPreconnected
      hV (convex_ball _ _).isPreconnected (hf.mono hbox) hn

lemma split_inverse_analytic {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    AnalyticAt ℝ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p := by
  apply AnalyticAt.pi
  refine (Fin.forall_iff_succAbove (0 : Fin (n + 1))).mpr ⟨?_, ?_⟩
  · simpa using (analyticAt_fst : AnalyticAt ℝ (fun p : ℝ × (Fin n → ℝ) => p.1) p)
  · intro j
    have h := ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt p.2).comp
      (f := fun p : ℝ × (Fin n → ℝ) => p.2) analyticAt_snd
    simpa [Function.comp_def, ContinuousLinearMap.proj_apply] using h

lemma split_continuous {n : ℕ} :
    Continuous (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) := by
  change Continuous (fun x : Fin (n + 1) → ℝ =>
    (x 0, fun j => x ((0 : Fin (n + 1)).succAbove j)))
  fun_prop
/-- Let `Ω ⊆ ℝⁿ` be open and connected, and let `g` be real analytic on `Ω` and not identically zero
on `Ω`. Then the zero set of `g` in `Ω` has Lebesgue measure zero. -/
theorem volume_zero_set_eq_zero {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {g : (Fin n → ℝ) → ℝ} (hg : AnalyticOnNhd ℝ g Ω)
    (hne : ∃ x ∈ Ω, g x ≠ 0) :
    volume {x | x ∈ Ω ∧ g x = 0} = 0 := by
  induction n with
  | zero =>
      obtain ⟨x, hx, hne⟩ := hne
      have hz : {y | y ∈ Ω ∧ g y = 0} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have he : y = x := Subsingleton.elim _ _
        exact hne (he ▸ hy.2)
      rw [hz, measure_empty]
  | succ n ih =>
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
      have hea : ∀ p, AnalyticAt ℝ e.symm p := split_inverse_analytic
      have hec : Continuous e := split_continuous
      have heic : Continuous e.symm :=
        continuous_iff_continuousAt.mpr fun p => (hea p).continuousAt
      have hU : IsOpen (e.symm ⁻¹' Ω) := hΩ.preimage heic
      have hUc : IsPreconnected (e.symm ⁻¹' Ω) := by
        rw [← e.image_eq_preimage_symm]
        exact hconn.image e hec.continuousOn
      have hfa : AnalyticOnNhd ℝ (g ∘ e.symm) (e.symm ⁻¹' Ω) := by
        intro p hp
        exact (hg (e.symm p) hp).comp (hea p)
      have hfn : ∃ p ∈ e.symm ⁻¹' Ω, (g ∘ e.symm) p ≠ 0 := by
        obtain ⟨x, hx, hnx⟩ := hne
        exact ⟨e x, by simpa using hx, by simpa using hnx⟩
      have hz := product_zero_set_null
        (fun U f hU hc hf hn => ih hU hc hf hn) hU hUc hfa hfn
      have hmp : MeasurePreserving e.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm e
      have hmeasure := hmp.measure_preimage_emb e.symm.measurableEmbedding
        {x | x ∈ Ω ∧ g x = 0}
      change volume (e.symm ⁻¹' {x | x ∈ Ω ∧ g x = 0}) = _ at hmeasure
      rw [← hmeasure]
      exact hz

end FixedPoints.Helpers.AnalyticNull
