import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.normalCoordInv
import FixedPoints.Cards.GC4.angular_coordinates_rank_two
import FixedPoints.Helpers.N4.RetainedGraphAngular

/-! Proof of card `retained_orbits_lipschitz_graph_angular` (01a2067e-72da).

The dynamics (L4093–L4188: adapted norms, cutoff, Lyapunov–Perron graph) is the helper
`Helpers.N4RetainedGraphAngular.retained_graph_of_normal_form`, applied to the normal form. It gives
a radius `ρ ≤ r`, with the normal-form map sending `ball ρ` into `ball r`, and the graph `ψ`.
The neighbourhood is `W = angChart(normalParam(ball ρ))`, written as an open set through the local
homeomorphism of the card `angular_coordinates_rank_two` and an affine inverse of `normalParam`.
On `W` the normal-form coordinates of a retained orbit stay in `ball ρ` (injectivity on `ball r`),
so they form an orbit of the normal-form map there and lie on `y = ψ(v)`. -/

open Matrix
open scoped ContDiff

namespace FixedPoints.Proofs.GC4.retained_orbits_lipschitz_graph_angular

/-- An affine right inverse of `normalParam w₀ L Q`: `e = (w - w₀)` on the last three angular
parameters, `x̂ = (w - w₀)_ξ + A₂⁻¹ B₀ e`, and `(s, y) = Q x̂`. -/
private noncomputable def normalParamInv (w₀ : Fin 6 → ℝ) (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    {u : ℕ} (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ)) (w : Fin 6 → ℝ) :
    ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) :=
  (((Q ((fun i => (w - w₀) (Fin.castAdd 3 i)) +
      (GC4.blockA2 L)⁻¹ *ᵥ (GC4.blockB0 L *ᵥ fun i => (w - w₀) (Fin.natAdd 3 i)))).1,
    fun i => (w - w₀) (Fin.natAdd 3 i)),
    (Q ((fun i => (w - w₀) (Fin.castAdd 3 i)) +
      (GC4.blockA2 L)⁻¹ *ᵥ (GC4.blockB0 L *ᵥ fun i => (w - w₀) (Fin.natAdd 3 i)))).2)

private lemma normalParam_normalParamInv (w₀ : Fin 6 → ℝ) (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    {u : ℕ} (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ)) (w : Fin 6 → ℝ) :
    GC4.normalParam w₀ L Q (normalParamInv w₀ L Q w) = w := by
  simp only [GC4.normalParam, normalParamInv, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
    add_sub_cancel_right]
  have happ : (Fin.append (fun i : Fin 3 => (w - w₀) (Fin.castAdd 3 i))
      (fun i : Fin 3 => (w - w₀) (Fin.natAdd 3 i)) : Fin 6 → ℝ) = w - w₀ :=
    by funext i; fin_cases i <;> rfl
  rw [happ]
  exact add_sub_cancel w₀ w

private lemma normalParamInv_self (w₀ : Fin 6 → ℝ) (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    {u : ℕ} (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ)) :
    normalParamInv w₀ L Q w₀ = 0 := by
  simp only [normalParamInv, sub_self, Pi.zero_apply]
  simp only [show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero, add_zero,
    map_zero, Prod.fst_zero, Prod.snd_zero]
  rfl

private lemma continuous_normalParamInv (w₀ : Fin 6 → ℝ) (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    {u : ℕ} (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ)) :
    Continuous (normalParamInv w₀ L Q) := by
  unfold normalParamInv
  fun_prop

theorem solution :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
      (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
      (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
      (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
      (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
      (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ)) (r : ℝ),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      GC4.IsNormalForm σ w₀ L u Q C A f g r →
      ∃ W : Set (Fin 6 → ℝ),
        IsOpen W ∧ v₀ ∈ W ∧ W ⊆ GC4.coordDomain ∧
        W ⊆ GC4.normalCoordInv σ w₀ L Q '' Metric.ball 0 r ∧
        ∃ ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ),
          (∃ K : NNReal, LipschitzWith K ψ) ∧ ψ 0 = 0 ∧
          GC4.RetainsOnGraph σ w₀ L Q r W ψ := by
  intro v₀ σ w₀ Dc L u Q C A f g r hND _ hrank h0 hpi he hchart _ _ hNF
  obtain ⟨-, -, -, hρC, hρA, hr, hfC, hgC, hf0, hg0, hf', hg', hinj, hball⟩ := hNF
  -- The dynamics: adapted norms, cutoff and the Lyapunov–Perron graph.
  obtain ⟨ρ, hρ, hρr, hTball, ψ, hψL, hψ0, hgraph⟩ :=
    Helpers.N4RetainedGraphAngular.retained_graph_of_normal_form C A f g r hρC hρA hr
      (hfC.of_le (by simp)) (hgC.of_le (by simp)) hf0 hg0 hf' hg'
  -- The angular chart is a local homeomorphism at `w₀`.
  obtain ⟨e, hw₀e, -, heq, -⟩ :=
    (FixedPoints.GC4.angular_coordinates_rank_two v₀ hND.1 hrank).2 σ w₀ h0 hpi he hchart
  set N := normalParamInv w₀ L Q with hNdef
  set W : Set (Fin 6 → ℝ) :=
    e.target ∩ e.symm ⁻¹' (e.source ∩ N ⁻¹' Metric.ball 0 ρ) with hWdef
  have key : ∀ v ∈ W, ∃ p ∈ Metric.ball 0 ρ, GC4.normalCoordInv σ w₀ L Q p = v := by
    intro v hv
    refine ⟨N (e.symm v), hv.2.2, ?_⟩
    change GC4.angChart σ (GC4.normalParam w₀ L Q (N (e.symm v))) = v
    rw [hNdef, normalParam_normalParamInv, ← heq hv.2.1, e.right_inv hv.1]
  have hv₀ : e w₀ = v₀ := by rw [heq hw₀e, hchart]
  refine ⟨W, ?_, ?_, ?_, ?_, ψ, hψL, hψ0, ?_⟩
  · exact e.isOpen_inter_preimage_symm
      (e.open_source.inter (Metric.isOpen_ball.preimage (continuous_normalParamInv w₀ L Q)))
  · rw [← hv₀]
    refine ⟨e.map_source hw₀e, ?_⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    rw [e.left_inv hw₀e, hNdef, normalParamInv_self]
    exact ⟨hw₀e, Metric.mem_ball_self hρ⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := key v hv
    exact (hball p (Metric.ball_subset_ball hρr hp)).2.1
  · intro v hv
    obtain ⟨p, hp, hpv⟩ := key v hv
    exact ⟨p, Metric.ball_subset_ball hρr hp, hpv⟩
  · unfold GC4.RetainsOnGraph
    intro p _ horb z hz
    have hzρ : ∀ k, z k ∈ Metric.ball 0 ρ := by
      intro k
      obtain ⟨q, hq, hqv⟩ := key _ (horb k)
      have := hinj (hz k).1 (Metric.ball_subset_ball hρr hq) ((hz k).2.trans hqv.symm)
      rw [this]
      exact hq
    have hrec : ∀ k, z (k + 1) = (C (z k).1 + f (z k), A (z k).2 + g (z k)) := by
      intro k
      refine hinj (hz (k + 1)).1 (hTball _ (hzρ k)) ?_
      rw [(hz (k + 1)).2, Function.iterate_succ_apply', ← (hz k).2]
      exact (hball (z k) (hz k).1).2.2
    exact hgraph z hzρ hrec

end FixedPoints.Proofs.GC4.retained_orbits_lipschitz_graph_angular
