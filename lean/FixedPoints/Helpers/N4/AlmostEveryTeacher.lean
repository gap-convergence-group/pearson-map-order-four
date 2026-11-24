import Mathlib
import FixedPoints.Defs
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.stratumV3
import FixedPoints.Cards.GC4.retainedRankThree
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.countable_cover_retaining_nbhds
import FixedPoints.Cards.GC4.lipschitz_image_hausdorff_null
import FixedPoints.Cards.GC4.transfer_null_sets
import FixedPoints.Cards.GC4.rank_three_each_iteration_interior
import FixedPoints.Cards.GC4.boundary_null
import FixedPoints.Cards.GC4.global_convergence_order_four
import FixedPoints.Cards.GC4.angular_coordinates_psd_rank
import FixedPoints.Helpers.N4.TransferNullTeacher

/-!
# Almost every orbit converges to a sign matrix (the manuscript's route)

Helper for the teacher-route proof of card `GC4.almost_every_orbit_sign_matrix`; manuscript
`global_convergence_n4`, proof of Theorem `generic`, L3934–L4298 (Steps 6–10).

* `retained_null_rankThree` (L3950–L3975, L4214): at `P`, `Q`, `T` the retaining neighbourhood of
  card 2fa9 makes the retained determinant-zero points a Lipschitz graph over the `5 - u ≤ 2`
  contracting coordinates, so they are the Lipschitz image of a subset of `ℝ^{5-u}`, and card
  72dc (`lipschitz_image_hausdorff_null`) gives zero five-dimensional Hausdorff measure.
* `retained_null_rankTwo` (L4190–L4217): at a rank-two fixed point the rank-three part of the
  retained set is covered by the locally Lipschitz parametrization with `(3 - u) + 2 < 5`
  parameters of card 72db. The conclusion of card 72db enters as the hypothesis `FewParams`
  (only the two conjuncts used here), so that this file does not depend on that card.
* `euclid_hausdorff_five_null`: the sup-metric and Euclidean five-dimensional Hausdorff null sets
  agree (bi-Lipschitz identification), as card fcea (`transfer_null_sets`) needs.
* `almost_every_sign_matrix` (L4219–L4297): the countable cover of card 72dd, the transfer of card
  fcea, rank three at every iteration (card `rank_three_each_iteration_interior`), the boundary
  (card `boundary_null`) and global convergence (card `global_convergence_order_four`).
-/

open Set MeasureTheory Filter Matrix
open scoped Topology NNReal ENNReal

namespace FixedPoints.Helpers.N4AlmostEveryTeacher

open FixedPoints FixedPoints.GC4

/-! ### Coordinates -/

/-- The six off-diagonal entries of a `4 × 4` matrix. -/
def offVec (R : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![R 0 1, R 0 2, R 0 3, R 1 2, R 1 3, R 2 3]

lemma offVec_corrOfVec (v : Fin 6 → ℝ) : offVec (corrOfVec v) = v := by
  ext i
  fin_cases i <;> rfl

lemma offVec_continuous : Continuous offVec := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [offVec] <;> fun_prop

lemma corrOfVec_offVec (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : NaturalDomain M) :
    corrOfVec (offVec M) = M := by
  have hs : ∀ i j, M j i = M i j := fun i j => by
    have := hM.1.isHermitian.apply i j
    simpa using this
  have hd := hM.2.1
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hd _).symm
    | rfl
    | exact (hs _ _).symm

lemma coordMap_eq (v : Fin 6 → ℝ) : coordMap v = offVec (pearson (corrOfVec v)) := rfl

lemma orbit_iterate (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (k j : ℕ) : pearson^[j] (R k) = R (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, hR.2]

lemma coordMap_iterate_orbit (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (m k : ℕ) : coordMap^[k] (offVec (R m)) = offVec (R (m + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, coordMap_eq, corrOfVec_offVec _ (hR.1 _),
      ← Nat.add_assoc, hR.2]

/-! ### Positive measure of the legal starts -/

lemma legal_volume_pos :
    0 < volume {v : Fin 6 → ℝ | NaturalDomain (corrOfVec v)} := by
  let U : Set (Fin 6 → ℝ) := {v | (corrOfVec v).PosDef} ∩ {v | v 0 < 1}
  have hU : IsOpen U :=
    N4TransferNullTeacher.isOpen_posDef_coords.inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  have h0 : (0 : Fin 6 → ℝ) ∈ U := by
    refine ⟨?_, by simp⟩
    have : corrOfVec 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [corrOfVec]
    simp only [Set.mem_ofPred_eq, this]
    exact Matrix.PosDef.one
  refine lt_of_lt_of_le (hU.measure_pos volume ⟨0, h0⟩) (measure_mono ?_)
  rintro v ⟨hpd, hv0⟩
  refine ⟨hpd.posSemidef, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [corrOfVec, onesMat] at this
    have hv0' : v 0 < 1 := hv0
    linarith

/-! ### The retained sets near `P`, `Q`, `T` -/

lemma det_zero_of_mem_retained {W : Set (Fin 6 → ℝ)} {p : Fin 6 → ℝ}
    (hp : p ∈ retainedRankThree W) : (corrOfVec p).det = 0 :=
  N4TransferNullTeacher.det_eq_zero_of_rank_le_three hp.2.1.2.le

lemma locallyLipschitzOn_of_lipschitzOnWith {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {K : ℝ≥0} {f : α → β} {s : Set α} (h : LipschitzOnWith K f s) :
    LocallyLipschitzOn s f :=
  fun _ _ => ⟨K, s, self_mem_nhdsWithin, h⟩

/-- Card 2fa9's neighbourhood: the retained rank-three points form a Lipschitz graph over the
`5 - u ≤ 2` contracting coordinates (L3975), hence a Lipschitz image of a subset of `ℝ^{5-u}`,
which has zero five-dimensional Hausdorff measure (card 72dc, L4214). -/
theorem retained_null_rankThree {v₀ : Fin 6 → ℝ} {W : Set (Fin 6 → ℝ)}
    (h : RankThreeRetainingNbhd v₀ W) :
    Measure.hausdorffMeasure (5 : ℝ) (retainedRankThree W) = 0 := by
  classical
  obtain ⟨u, B, lam, I, J, K, hcase, -, -, -, -, -, -, hJ, -, hLip⟩ := h
  have hu : 3 ≤ u := by
    rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hd : J.card < 5 := by omega
  set N := retainedRankThree W with hNdef
  let e := J.equivFin
  let π : (Fin 6 → ℝ) → (Fin J.card → ℝ) := fun p i => B p (e.symm i)
  have hπ : ∀ p, ∀ j (hj : j ∈ J), π p (e ⟨j, hj⟩) = B p j := by
    intro p j hj
    simp [π]
  -- The graph inequality, in the sup metrics.
  have hsum : ∀ p q, ∑ j ∈ J, |B p j - B q j| ≤ J.card * dist (π p) (π q) := by
    intro p q
    calc ∑ j ∈ J, |B p j - B q j| ≤ ∑ _j ∈ J, dist (π p) (π q) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← hπ p j hj, ← hπ q j hj, ← Real.dist_eq]
          exact dist_le_pi_dist (π p) (π q) _
      _ = J.card * dist (π p) (π q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have key : ∀ p ∈ N, ∀ q ∈ N, dist p q ≤ (max K 0 * J.card) * dist (π p) (π q) := by
    intro p hp q hq
    have hc : 0 ≤ (max K 0 * J.card) * dist (π p) (π q) := by positivity
    refine (dist_pi_le_iff hc).2 fun i => ?_
    have h1 := hLip p hp.1 q hq.1 (det_zero_of_mem_retained hp) (det_zero_of_mem_retained hq)
      hp.2.2 hq.2.2 i
    have hs0 : 0 ≤ ∑ j ∈ J, |B p j - B q j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.dist_eq]
    calc |p i - q i| ≤ K * ∑ j ∈ J, |B p j - B q j| := h1
      _ ≤ max K 0 * ∑ j ∈ J, |B p j - B q j| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ max K 0 * (J.card * dist (π p) (π q)) :=
          mul_le_mul_of_nonneg_left (hsum p q) (le_max_right _ _)
      _ = (max K 0 * J.card) * dist (π p) (π q) := by ring
  have hinj : InjOn π N := by
    intro p hp q hq hpq
    have := key p hp q hq
    rw [hpq, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  let Γ := Function.invFunOn π N
  have himg : Γ '' (π '' N) = N := hinj.leftInvOn_invFunOn.image_image
  have hΓ : LipschitzOnWith (Real.toNNReal (max K 0 * J.card)) Γ (π '' N) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    dsimp only [Γ]
    rw [hinj.leftInvOn_invFunOn hp, hinj.leftInvOn_invFunOn hq,
      Real.coe_toNNReal _ (by positivity)]
    exact key p hp q hq
  rw [← himg]
  exact GC4.lipschitz_image_hausdorff_null J.card hd _ Γ
    (locallyLipschitzOn_of_lipschitzOnWith hΓ)

/-! ### The retained sets near the rank-two fixed points -/

/-- The two conjuncts of card 72db (`retained_rank_three_part_few_parameters`) used here: the
parametrization of the rank-three part of the retained graph is locally Lipschitz, and it covers
the retained rank-three points (L4190–L4212). The hypotheses are those of card 72db. -/
def FewParams : Prop :=
  ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
    (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
    (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
    (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
    (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
    (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ)) (r : ℝ)
    (W : Set (Fin 6 → ℝ)) (ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ)),
    NaturalDomain (corrOfVec v₀) → pearson (corrOfVec v₀) = corrOfVec v₀ →
    (corrOfVec v₀).rank = 2 →
    0 < w₀ 0 → w₀ 0 < Real.pi → eCoord w₀ = 0 → angChart σ w₀ = v₀ →
    HasFDerivAt (angChart σ) Dc w₀ →
    HasFDerivAt (fun w => coordMap (angChart σ w)) (Dc.comp L) w₀ →
    IsNormalForm σ w₀ L u Q C A f g r →
    IsOpen W → v₀ ∈ W → W ⊆ coordDomain →
    W ⊆ normalCoordInv σ w₀ L Q '' Metric.ball 0 r →
    (∃ K : NNReal, LipschitzWith K ψ) → ψ 0 = 0 →
    RetainsOnGraph σ w₀ L Q r W ψ →
    LocallyLipschitzOn (rankThreeParamDom ψ r) (rankThreeParam σ w₀ L Q ψ) ∧
    retainedRankThree W ⊆ rankThreeParam σ w₀ L Q ψ '' rankThreeParamDom ψ r

/-- A locally Lipschitz map precomposed with an isometric equivalence. -/
lemma locallyLipschitzOn_comp_isometryEquiv {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] (E : α ≃ᵢ β) {f : β → γ} {s : Set β}
    (hf : LocallyLipschitzOn s f) : LocallyLipschitzOn (E ⁻¹' s) (f ∘ E) := by
  intro x hx
  obtain ⟨K, t, ht, hft⟩ := hf hx
  refine ⟨K * 1, E ⁻¹' t, ?_,
    hft.comp E.isometry.lipschitzWith.lipschitzOnWith (mapsTo_preimage _ _)⟩
  exact (E.continuous.continuousWithinAt.tendsto_nhdsWithin
    (mapsTo_preimage _ _)) ht

/-- A rank-two retaining neighbourhood is centred at a rank-two matrix: `E = 0` there. -/
lemma rank_two_of_chart {σ : Equiv.Perm (Fin 4)} {w₀ v₀ : Fin 6 → ℝ}
    (h0 : 0 < w₀ 0) (hπ : w₀ 0 < Real.pi) (he : eCoord w₀ = 0) (hc : angChart σ w₀ = v₀) :
    (corrOfVec v₀).rank = 2 := by
  have h3 : w₀ 3 = 0 := by simpa [eCoord] using congrFun he 0
  have h5 : w₀ 5 = 0 := by simpa [eCoord] using congrFun he 2
  have hdom : w₀ ∈ angDomain := ⟨h0, hπ, by rw [h3]; norm_num, by rw [h5]; norm_num⟩
  have hE : angE w₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [angE, symTwo, he]
  have := (GC4.angular_coordinates_psd_rank σ w₀ hdom).2.1
  rw [hE, Matrix.rank_zero, add_zero, hc] at this
  exact this

/-- Card 72db's neighbourhood: the retained rank-three points lie in the image of a locally
Lipschitz map on a subset of `ℝ^{(3-u)+2}` with `(3 - u) + 2 < 5` (L4190–L4214); card 72dc
gives zero five-dimensional Hausdorff measure. -/
theorem retained_null_rankTwo (h72db : FewParams) {v₀ : Fin 6 → ℝ} {W : Set (Fin 6 → ℝ)}
    (hN : NaturalDomain (corrOfVec v₀)) (hfix : pearson (corrOfVec v₀) = corrOfVec v₀)
    (h : RankTwoRetainingNbhd v₀ W) :
    Measure.hausdorffMeasure (5 : ℝ) (retainedRankThree W) = 0 := by
  obtain ⟨σ, w₀, Dc, L, u, Q, C, A, f, g, r, ψ, h0, hπ, he, hc, hDc, hDL, hNF, hWo, hv₀, hWsub,
    hWball, hψ, hψ0, hret⟩ := h
  have hrank := rank_two_of_chart h0 hπ he hc
  obtain ⟨hloc, hsub⟩ := h72db v₀ σ w₀ Dc L u Q C A f g r W ψ hN hfix hrank h0 hπ he hc hDc
    hDL hNF hWo hv₀ hWsub hWball hψ hψ0 hret
  have hu : 1 ≤ u := hNF.1
  have hd : (3 - u) + 2 < 5 := by omega
  let E := (Fin.appendIsometry (α := ℝ) (3 - u) 2).symm
  have hE : rankThreeParam σ w₀ L Q ψ '' rankThreeParamDom ψ r =
      (rankThreeParam σ w₀ L Q ψ ∘ E) '' (E ⁻¹' rankThreeParamDom ψ r) := by
    rw [image_comp, E.surjective.image_preimage]
  have hnull := GC4.lipschitz_image_hausdorff_null ((3 - u) + 2) hd
    (E ⁻¹' rankThreeParamDom ψ r) (rankThreeParam σ w₀ L Q ψ ∘ E)
    (locallyLipschitzOn_comp_isometryEquiv E hloc)
  rw [← hE] at hnull
  exact le_antisymm ((measure_mono hsub).trans hnull.le) bot_le

/-! ### Sup metric and Euclidean metric -/

lemma euclid_hausdorff_five_null {S : Set (Fin 6 → ℝ)}
    (hS : Measure.hausdorffMeasure (5 : ℝ) S = 0) :
    Measure.hausdorffMeasure (5 : ℝ) ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) = 0 := by
  have h := (EuclideanSpace.equiv (Fin 6) ℝ).symm.toContinuousLinearMap.lipschitzWith
    |>.hausdorffMeasure_image_le (d := (5 : ℝ)) (by norm_num) S
  rw [hS, mul_zero] at h
  exact le_antisymm h bot_le

/-! ### Assembly -/

/-- The retained rank-three set of the `j`th neighbourhood of card 72dd has zero
five-dimensional Hausdorff measure, in the Euclidean metric (L4219–L4221). -/
lemma cover_retained_null (h72db : FewParams) (W : ℕ → Set (Fin 6 → ℝ))
    (hW : ∀ j, ∃ v₀ ∈ W j,
      NaturalDomain (corrOfVec v₀) ∧ pearson (corrOfVec v₀) = corrOfVec v₀ ∧
      corrOfVec v₀ ∉ SignFixed ∧
      (RankThreeRetainingNbhd v₀ (W j) ∨ RankTwoRetainingNbhd v₀ (W j))) (j : ℕ) :
    Measure.hausdorffMeasure (5 : ℝ)
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' retainedRankThree (W j)) = 0 := by
  obtain ⟨v₀, -, hN, hfix, -, h3 | h2⟩ := hW j
  · exact euclid_hausdorff_five_null (retained_null_rankThree h3)
  · exact euclid_hausdorff_five_null (retained_null_rankTwo h72db hN hfix h2)

/-- Proof of Theorem `generic`, conclusion (L4287–L4297), given the conclusion of card 72db. -/
theorem almost_every_sign_matrix (h72db : FewParams) :
    (0 < MeasureTheory.volume
        {v : Fin 6 → ℝ | NaturalDomain (GC4.corrOfVec v)}) ∧
      MeasureTheory.volume
        {v : Fin 6 → ℝ |
          NaturalDomain (GC4.corrOfVec v) ∧
          ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
            GC4.IsLegalOrbit R → R 0 = GC4.corrOfVec v →
            ¬ (∃ S : Matrix (Fin 4) (Fin 4) ℝ,
              S ∈ GC4.SignFixed ∧ Filter.Tendsto R Filter.atTop (nhds S))} = 0 := by
  classical
  refine ⟨legal_volume_pos, ?_⟩
  obtain ⟨W, hWo, hcover, hWj⟩ := GC4.countable_cover_retaining_nbhds ()
  -- The transferred retained sets (L4277–L4285).
  let T : ℕ → ℕ → Set (Fin 6 → ℝ) := fun j k =>
    {v | NaturalDomain (corrOfVec v) ∧
      (∀ i : ℕ, i ≤ k → NaturalDomain (pearson^[i] (corrOfVec v))) ∧
      ∃ z ∈ retainedRankThree (W j), pearson^[k] (corrOfVec v) = corrOfVec z}
  have hT : volume (⋃ j, ⋃ k, T j k) = 0 :=
    measure_iUnion_null fun j => measure_iUnion_null fun k =>
      GC4.transfer_null_sets _ k (cover_retained_null h72db W hWj j)
  -- Rank three at every iteration (L4264–L4275); the boundary (L4295).
  have hU : volume (⋃ k : ℕ,
      {v : Fin 6 → ℝ | (corrOfVec v).PosDef ∧
        (pearson^[k + 1] (corrOfVec v)).rank ≠ 3}) = 0 :=
    measure_iUnion_null fun k => GC4.rank_three_each_iteration_interior (k + 1) (by omega)
  refine measure_mono_null ?_
    (measure_union_null (GC4.boundary_null ()) (measure_union_null hU hT))
  rintro v ⟨hnd, hbad⟩
  by_cases hpd : (corrOfVec v).PosDef
  swap
  · exact Or.inl ⟨⟨hnd.1, hnd.2.1⟩, hpd⟩
  right
  by_cases hr : ∃ k : ℕ, (pearson^[k + 1] (corrOfVec v)).rank ≠ 3
  · obtain ⟨k, hk⟩ := hr
    exact Or.inl (mem_iUnion.2 ⟨k, hpd, hk⟩)
  simp only [not_exists, not_not] at hr
  right
  -- Global convergence and the limit (L4289–L4293).
  obtain ⟨R, L, hR0, hR, hL, hfix, hlim⟩ := GC4.global_convergence_order_four (corrOfVec v) hnd
  have hnot : L ∉ SignFixed := fun hs => hbad R hR hR0 ⟨L, hs, hlim⟩
  obtain ⟨j, vL, hvL, hLeq⟩ := hcover L hL hfix hnot
  -- The tail enters the `j`th neighbourhood.
  have hz : Tendsto (fun k => offVec (R k)) atTop (𝓝 vL) := by
    have := offVec_continuous.continuousAt.tendsto.comp hlim
    rwa [hLeq, offVec_corrOfVec] at this
  obtain ⟨K, hK⟩ := (hz.eventually ((hWo j).1.mem_nhds hvL)).exists_forall_of_atTop
  have hiter : ∀ i, pearson^[i] (corrOfVec v) = R i := fun i => by
    rw [← hR0, orbit_iterate R hR, Nat.zero_add]
  refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨K + 1, hnd, fun i _ => hiter i ▸ hR.1 i,
    offVec (R (K + 1)), ⟨hK _ (by omega), ⟨?_, ?_⟩, fun m => ?_⟩, ?_⟩⟩
  · rw [corrOfVec_offVec _ (hR.1 _)]
    exact (hR.1 _).1
  · rw [corrOfVec_offVec _ (hR.1 _), ← hiter]
    exact hr K
  · rw [coordMap_iterate_orbit R hR]
    exact hK _ (by omega)
  · rw [hiter, corrOfVec_offVec _ (hR.1 _)]

end FixedPoints.Helpers.N4AlmostEveryTeacher
