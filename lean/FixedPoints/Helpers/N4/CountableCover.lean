import FixedPoints.Defs
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.normalCoordInv
import FixedPoints.Cards.GC4.retained_rank_three_lipschitz_graph
import FixedPoints.Cards.GC4.angular_coordinates_rank_two
import FixedPoints.Cards.GC4.normal_form_rank_two
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Helpers.N4.Spectra

/-! Helper for card `countable_cover_retaining_nbhds` (01a2067e-72dd).

Manuscript `global_convergence_n4`, L4219–L4221: the non-sign fixed points are covered by
countably many small neighbourhoods of the kinds given at `P`, `Q`, `T` (card 2fa9) and at the
rank-two fixed points (card 72da).

The conclusion of card 72da (`retained_orbits_lipschitz_graph_angular`) enters as the hypothesis
`Retained72da`, a verbatim copy of its statement, so that this file does not depend on that card's
proof.

* `corrOfVec_injective`, `offVec_corr`: the six off-diagonal coordinates.
* `nbhd_rank_three` (L3975): at `Orb V`, `Orb U` and `T`, card 2fa9 gives a retaining
  neighbourhood.
* `chart_right_inverse`, `nbhd_rank_two` (L4033, L4093–L4188): at a rank-two fixed point, the chart
  of card 72d2 is a local diffeomorphism, so `Dc` has a right inverse `Dinv` and
  `L = Dinv ∘ D ∘ Dc` satisfies `Dc ∘ L = D ∘ Dc`; cards 72d6 and 72da then give the neighbourhood.
* `local_nbhd`: the classification of the fixed points (rank three: `Orb V`, `Orb U`, `T`; rank
  two: `A`, `Orb Q`, `Orb W(c*)`; the sign-fixed matrices are excluded).
* `countable_cover`: Lindelöf (`TopologicalSpace.isOpen_iUnion_countable`) and a surjection from
  `ℕ` onto the countable index set, which is nonempty because `T` is a non-sign fixed point.
-/

open Matrix Topology
open scoped ContDiff

namespace FixedPoints.Helpers.N4CountableCover

open FixedPoints FixedPoints.GC4

/-- The statement of card 72da (`retained_orbits_lipschitz_graph_angular`), verbatim. -/
def Retained72da : Prop :=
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
        GC4.RetainsOnGraph σ w₀ L Q r W ψ

/-! ### Coordinates -/

lemma corrOfVec_injective : Function.Injective corrOfVec := by
  intro a b h
  have e : ∀ i j : Fin 4, corrOfVec a i j = corrOfVec b i j := fun i j => by rw [h]
  ext k
  fin_cases k
  · exact e 0 1
  · exact e 0 2
  · exact e 0 3
  · exact e 1 2
  · exact e 1 3
  · exact e 2 3

lemma offVec_corr (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : NaturalDomain M) :
    corrOfVec (Helpers.N4Spectra.offVec M) = M := by
  have hH := hM.1.isHermitian
  have hS : M.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH
  exact Helpers.N4Spectra.corr_offVec M hS hM.2.1

/-- The non-sign fixed points, in the six off-diagonal coordinates. -/
def NonSignFixed (v : Fin 6 → ℝ) : Prop :=
  NaturalDomain (corrOfVec v) ∧ pearson (corrOfVec v) = corrOfVec v ∧ corrOfVec v ∉ SignFixed

/-- The neighbourhood property at `v`: a retaining neighbourhood of one of the two kinds. -/
def GoodNbhd (v : Fin 6 → ℝ) (W : Set (Fin 6 → ℝ)) : Prop :=
  RankThreeRetainingNbhd v W ∨ RankTwoRetainingNbhd v W

lemma GoodNbhd.isOpen {v : Fin 6 → ℝ} {W : Set (Fin 6 → ℝ)} (h : GoodNbhd v W) : IsOpen W := by
  rcases h with ⟨_, _, _, _, _, _, _, hW, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -,
    -, -, -, hW, -⟩
  · exact hW
  · exact hW

lemma GoodNbhd.subset {v : Fin 6 → ℝ} {W : Set (Fin 6 → ℝ)} (h : GoodNbhd v W) :
    W ⊆ coordDomain := by
  rcases h with ⟨_, _, _, _, _, _, _, -, hW, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -,
    -, -, -, -, -, hW, -⟩
  · exact hW
  · exact hW

lemma GoodNbhd.mem {v : Fin 6 → ℝ} {W : Set (Fin 6 → ℝ)} (h : GoodNbhd v W) : v ∈ W := by
  rcases h with ⟨_, _, _, _, _, _, _, -, -, hW, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -,
    -, -, -, -, -, hW, -⟩
  · exact hW
  · exact hW

/-! ### Rank three: `P`, `Q`, `T` (card 2fa9) -/

lemma nbhd_rank_three (v : Fin 6 → ℝ) (u : ℕ)
    (h : (corrOfVec v ∈ FPC.Orb FPC.V ∧ u = 3) ∨ (corrOfVec v ∈ FPC.Orb FPC.U ∧ u = 4) ∨
      (corrOfVec v = FPC.T ∧ u = 5)) :
    ∃ W, RankThreeRetainingNbhd v W := by
  obtain ⟨W, v₀, B, lam, I, J, K, hW, hsub, hv₀, hN, hB, hI, hIl, hJ, hJl, hlip⟩ :=
    FixedPoints.GC4.retained_rank_three_lipschitz_graph (corrOfVec v) u h
  have hv : v₀ = v := corrOfVec_injective hN.symm
  subst hv
  exact ⟨W, u, B, lam, I, J, K, h, hW, hsub, hv₀, hB, hI, hIl, hJ, hJl, hlip⟩

/-! ### Rank two (cards 72d2, 72d6, 72da) -/

/-- The derivative of the chart has a right inverse: the chart is a local diffeomorphism. -/
lemma chart_right_inverse (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
    (e : OpenPartialHomeomorph (Fin 6 → ℝ) (Fin 6 → ℝ)) (hw₀ : w₀ ∈ e.source)
    (hEq : Set.EqOn e (angChart σ) e.source)
    (han : AnalyticOnNhd ℝ (angChart σ) e.source) (hans : AnalyticOnNhd ℝ e.symm e.target) :
    ∃ Dinv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ),
      (fderiv ℝ (angChart σ) w₀).comp Dinv = ContinuousLinearMap.id ℝ (Fin 6 → ℝ) := by
  set v := angChart σ w₀ with hv
  have hev : e w₀ = v := hEq hw₀
  have hvt : v ∈ e.target := hev ▸ e.map_source hw₀
  have hsv : e.symm v = w₀ := by rw [← hev]; exact e.left_inv hw₀
  have hDc : HasFDerivAt (angChart σ) (fderiv ℝ (angChart σ) w₀) (e.symm v) := by
    rw [hsv]; exact (han w₀ hw₀).differentiableAt.hasFDerivAt
  have hDinv : HasFDerivAt e.symm (fderiv ℝ e.symm v) v :=
    (hans v hvt).differentiableAt.hasFDerivAt
  refine ⟨fderiv ℝ e.symm v, ?_⟩
  have hcomp := hDc.comp v hDinv
  have hev' : (angChart σ ∘ e.symm) =ᶠ[𝓝 v] id := by
    filter_upwards [e.open_target.mem_nhds hvt] with y hy
    simp only [Function.comp_apply, id_eq]
    rw [← hEq (e.map_target hy), e.right_inv hy]
  exact (hcomp.congr_of_eventuallyEq hev'.symm).unique (hasFDerivAt_id v)

lemma nbhd_rank_two (h72da : Retained72da) (v : Fin 6 → ℝ) (hN : NaturalDomain (corrOfVec v))
    (hf : pearson (corrOfVec v) = corrOfVec v) (hr : (corrOfVec v).rank = 2) :
    ∃ W, RankTwoRetainingNbhd v W := by
  obtain ⟨⟨σ, w₀, h0, hπ, he, hchart⟩, hcharts⟩ :=
    FixedPoints.GC4.angular_coordinates_rank_two v hN.1 hr
  obtain ⟨e, hw₀, -, hEq, han, hans, -⟩ := hcharts σ w₀ h0 hπ he hchart
  set Dc := fderiv ℝ (angChart σ) w₀ with hDcdef
  have hDc : HasFDerivAt (angChart σ) Dc w₀ := (han w₀ hw₀).differentiableAt.hasFDerivAt
  obtain ⟨Dinv, hinv⟩ := chart_right_inverse σ w₀ e hw₀ hEq han hans
  have hv : v ∈ coordDomain := Helpers.N4Spectra.legal_coord v hN
  have hdiff : DifferentiableAt ℝ coordMap v :=
    (Helpers.N4Spectra.coordinate_map_differentiable v hv).differentiableAt
      (Helpers.N4Spectra.coordinate_domain_open.mem_nhds hv)
  set D := fderiv ℝ coordMap v with hDdef
  set L := Dinv.comp (D.comp Dc) with hLdef
  have hcomp : HasFDerivAt (fun w => coordMap (angChart σ w)) (Dc.comp L) w₀ := by
    have hD : HasFDerivAt coordMap D (angChart σ w₀) := by
      rw [hchart]; exact hdiff.hasFDerivAt
    have h1 := hD.comp w₀ hDc
    have hL : Dc.comp L = D.comp Dc := by
      rw [hLdef, ← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp]
    rw [hL]
    exact h1
  obtain ⟨u, Q, C, A, f, g, r, hnf⟩ :=
    FixedPoints.GC4.normal_form_rank_two v σ w₀ Dc L hN hf hr h0 hπ he hchart hDc hcomp
  obtain ⟨W, hWo, hvW, hWsub, hWimg, ψ, hψ, hψ0, hret⟩ :=
    h72da v σ w₀ Dc L u Q C A f g r hN hf hr h0 hπ he hchart hDc hcomp hnf
  exact ⟨W, σ, w₀, Dc, L, u, Q, C, A, f, g, r, ψ, h0, hπ, he, hchart, hDc, hcomp, hnf, hWo, hvW,
    hWsub, hWimg, hψ, hψ0, hret⟩

/-! ### The classification -/

lemma mem_fixedPointSet (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : NaturalDomain N) (hfix : pearson N = N) : N ∈ FixedPointSet 4 := by
  refine ⟨hN, ?_⟩
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) N hN
  ext i j
  have hij : (N * H 4 * N) i j / (rowLen N i * rowLen N j) = N i j :=
    (Helpers.N4Spectra.pearson_entry N i j).symm.trans (congrArg (fun M => M i j) hfix)
  have hmul := (div_eq_iff (mul_ne_zero (hd i).ne' (hd j).ne')).mp hij
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    (N * H 4 * N) i j = N i j * (rowLen N i * rowLen N j) := hmul
    _ = rowLen N i * N i j * rowLen N j := by ring

lemma local_nbhd (h72da : Retained72da) (v : Fin 6 → ℝ) (hv : NonSignFixed v) :
    ∃ W, GoodNbhd v W := by
  obtain ⟨hN, hf, hs⟩ := hv
  have hmem := mem_fixedPointSet _ hN hf
  have hclass := (FPC.complete_four_dimensional_fixed_point_classification
    (by norm_num) Helpers.N4Spectra.b_root_exists SignFixed rfl).1
  rw [hclass] at hmem
  have rank_two : (corrOfVec v).rank = 2 → ∃ W, GoodNbhd v W := fun hr => by
    obtain ⟨W, hW⟩ := nbhd_rank_two h72da v hN hf hr
    exact ⟨W, Or.inr hW⟩
  rcases hmem with (((((hA | hS) | hQ) | hW) | hT) | hU) | hV
  · exact rank_two ((FixedPoints.GC4.other_fixed_points_rank_at_most_two _).1 hA).2.2
  · exact (hs hS).elim
  · exact rank_two ((FixedPoints.GC4.other_fixed_points_rank_at_most_two _).2.1
      (Or.inl hQ)).2.2.1
  · exact rank_two ((FixedPoints.GC4.other_fixed_points_rank_at_most_two _).2.1
      (Or.inr hW)).2.2.1
  · obtain ⟨W, hW⟩ := nbhd_rank_three v 5 (Or.inr (Or.inr ⟨hT, rfl⟩))
    exact ⟨W, Or.inl hW⟩
  · obtain ⟨W, hW⟩ := nbhd_rank_three v 4 (Or.inr (Or.inl ⟨hU, rfl⟩))
    exact ⟨W, Or.inl hW⟩
  · obtain ⟨W, hW⟩ := nbhd_rank_three v 3 (Or.inl ⟨hV, rfl⟩)
    exact ⟨W, Or.inl hW⟩

/-- `T` is a non-sign fixed point. -/
lemma nonSignFixed_T : NonSignFixed (Helpers.N4Spectra.offVec FPC.T) := by
  obtain ⟨-, hfp, -, hrank, -⟩ := FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)
  change FPC.T ∈ FixedPointSet 4 at hfp
  change FPC.T.rank = 3 at hrank
  rw [NonSignFixed, offVec_corr _ hfp.1]
  refine ⟨hfp.1, Helpers.N4Spectra.fixed_pearson _ hfp, fun hS => ?_⟩
  have := ((FixedPoints.GC4.other_fixed_points_rank_at_most_two _).2.2 hS).2.2.1
  omega

/-! ### The countable cover -/

theorem countable_cover (h72da : Retained72da) :
    ∃ W : ℕ → Set (Fin 6 → ℝ),
      (∀ j, IsOpen (W j) ∧ W j ⊆ GC4.coordDomain) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        NaturalDomain M → pearson M = M → M ∉ GC4.SignFixed →
        ∃ j, ∃ v ∈ W j, M = GC4.corrOfVec v) ∧
      ∀ j, ∃ v₀ ∈ W j,
        NaturalDomain (GC4.corrOfVec v₀) ∧ pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ ∧
        GC4.corrOfVec v₀ ∉ GC4.SignFixed ∧
        (GC4.RankThreeRetainingNbhd v₀ (W j) ∨ GC4.RankTwoRetainingNbhd v₀ (W j)) := by
  have hloc : ∀ x : {v // NonSignFixed v}, ∃ W, GoodNbhd x.1 W :=
    fun x => local_nbhd h72da x.1 x.2
  choose s hs using hloc
  obtain ⟨T, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable s (fun x => (hs x).isOpen)
  have hcov : ∀ x : {v // NonSignFixed v}, ∃ i ∈ T, x.1 ∈ s i := by
    intro x
    have : x.1 ∈ ⋃ i ∈ T, s i := by rw [hTU]; exact Set.mem_iUnion.2 ⟨x, (hs x).mem⟩
    simpa only [Set.mem_iUnion, exists_prop] using this
  have hTne : T.Nonempty := by
    obtain ⟨i, hi, -⟩ := hcov ⟨_, nonSignFixed_T⟩
    exact ⟨i, hi⟩
  obtain ⟨φ, hφ⟩ := hTc.exists_eq_range hTne
  refine ⟨fun j => s (φ j), fun j => ⟨(hs _).isOpen, (hs _).subset⟩, ?_, ?_⟩
  · intro M hN hf hsg
    have hM := offVec_corr M hN
    have hx : NonSignFixed (Helpers.N4Spectra.offVec M) := by
      rw [NonSignFixed, hM]; exact ⟨hN, hf, hsg⟩
    obtain ⟨i, hi, hmem⟩ := hcov ⟨_, hx⟩
    rw [hφ] at hi
    obtain ⟨j, rfl⟩ := hi
    exact ⟨j, _, hmem, hM.symm⟩
  · intro j
    obtain ⟨hN, hf, hsg⟩ := (φ j).2
    exact ⟨(φ j).1, (hs _).mem, hN, hf, hsg, hs _⟩

end FixedPoints.Helpers.N4CountableCover
