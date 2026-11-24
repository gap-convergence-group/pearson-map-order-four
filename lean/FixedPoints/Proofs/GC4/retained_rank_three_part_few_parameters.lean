import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.normalCoordInv
import FixedPoints.Cards.GC4.retainedRankThree
import FixedPoints.Cards.GC4.stratumV3
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.angular_coordinates_psd_rank
import FixedPoints.Cards.GC4.derivative_block_form_rank_two
import FixedPoints.Helpers.N4.Angular
import FixedPoints.Helpers.N4.SplitCount

/-! Proof of card `retained_rank_three_part_few_parameters` (01a2067e-72db).

Manuscript `global_convergence_n4`, L4190–L4216.

* `E ⪰ 0`, `rank E = 1` iff `E = z zᵀ` with `z ≠ 0` (L4190–L4200): `symTwo (eOfZ z)` is
  `vecMulVec z z` (`symTwo_eOfZ`), positive semidefinite of rank one when `z ≠ 0`
  (`psd_rank_one_of_ne_zero`); conversely a positive semidefinite symmetric `2 × 2` matrix of rank
  one has `a, c ≥ 0`, `ac = b²` and is nonzero, and `z = (√a, b/√a)` or `(0, √c)`
  (`exists_z_of_psd_rank_one`). This gives the set equality, part (1) (L4198–L4209).
* The parametrization is locally Lipschitz (L4210): `(s, z) ↦ normalParam ((s, e(z)), ψ(s, e(z)))`
  is locally Lipschitz (`e` is polynomial, `ψ` Lipschitz, `normalParam` affine:
  `lipschitz_normalParam`), and `angChart σ` is `C^ω` on `angDomain`
  (`N4Angular.contDiffAt_angChart`), where the ball of the normal form lands.
* `(3 - u) + 2 < 5` since `u ≥ 1` (L4210–L4214).
* Retained rank-three points (L4185–L4190, L4214): a point of `W` whose orbit stays in `W` has
  normal-form coordinates along its orbit (`W ⊆ normalCoordInv '' ball`); `RetainsOnGraph` puts
  the first on `y = ψ(v)`. Its matrix has rank three, so by card `angular_coordinates_psd_rank`
  `E = angE (normalParam p) = symTwo p.1.2` (since `eCoord w₀ = 0`) is positive semidefinite of
  rank one: it lies in the set of part (1).
* Square endpoint (L4214, L4216): card `derivative_block_form_rank_two` at `t = 0` gives
  `charpoly A₂ = (X - 1)² (X - 2)`; with the splitting of the normal form,
  `N4SplitCount.u_eq_one_of_charpoly` gives `u = 1`. A countable cover of the parameter domain by
  sets on which the parametrization is Lipschitz (`countable_lipschitz_cover`, second
  countability), transported to `Fin 4 → ℝ` by a linear equivalence, gives the countable union.
-/

open Matrix
open scoped ContDiff Topology

namespace FixedPoints.Proofs.GC4.retained_rank_three_part_few_parameters

open FixedPoints FixedPoints.GC4

/-! ### `E = z zᵀ` -/

lemma symTwo_eOfZ (z : Fin 2 → ℝ) : symTwo (eOfZ z) = vecMulVec z z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symTwo, eOfZ, vecMulVec] <;> ring

lemma psd_rank_one_of_ne_zero (z : Fin 2 → ℝ) (hz : z ≠ 0) :
    (symTwo (eOfZ z)).PosSemidef ∧ (symTwo (eOfZ z)).rank = 1 := by
  rw [symTwo_eOfZ]
  refine ⟨by simpa using posSemidef_vecMulVec_self_star z, ?_⟩
  have hle := rank_vecMulVec_le z z
  have hne : (vecMulVec z z).rank ≠ 0 := by
    intro h0
    have h := FixedPoints.Helpers.N4Angular.eq_zero_of_rank_eq_zero _ h0
    apply hz
    funext i
    have := congrFun (congrFun h i) i
    simpa [vecMulVec] using this
  omega

lemma exists_z_of_psd_rank_one (e : Fin 3 → ℝ) (hp : (symTwo e).PosSemidef)
    (hr : (symTwo e).rank = 1) : ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ eOfZ z = e := by
  have ha : 0 ≤ e 0 := by simpa [symTwo] using hp.diag_nonneg (i := 0)
  have hc : 0 ≤ e 2 := by simpa [symTwo] using hp.diag_nonneg (i := 1)
  have hdet : e 0 * e 2 - e 1 * e 1 = 0 := by
    have hnu : ¬ IsUnit (symTwo e).det := by
      intro hu
      have := rank_of_isUnit (symTwo e) ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
      rw [hr] at this
      simp at this
    rw [isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hnu
    simpa [symTwo] using hnu
  have hne : symTwo e ≠ 0 := by
    intro h
    rw [h, rank_zero] at hr
    exact absurd hr (by norm_num)
  rcases ha.lt_or_eq with ha' | ha'
  · have hs := Real.sq_sqrt ha
    have hspos := Real.sqrt_pos.mpr ha'
    refine ⟨![Real.sqrt (e 0), e 1 / Real.sqrt (e 0)], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
      linarith
    · funext i
      fin_cases i
      · simp [eOfZ, hs]
      · simp [eOfZ]
        field_simp
      · change (e 1 / Real.sqrt (e 0)) ^ 2 = e 2
        rw [div_pow, hs]
        field_simp
        nlinarith
  · have hb : e 1 = 0 := by
      have : e 1 * e 1 = 0 := by rw [← ha'] at hdet; linarith
      exact mul_self_eq_zero.mp this
    have hc' : 0 < e 2 := by
      rcases hc.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne
        ext i j
        fin_cases i <;> fin_cases j <;> simp [symTwo, hb, ← ha', ← h]
    have hs := Real.sq_sqrt hc
    have hspos := Real.sqrt_pos.mpr hc'
    refine ⟨![0, Real.sqrt (e 2)], ?_, ?_⟩
    · intro h
      have := congrFun h 1
      simp at this
      linarith
    · funext i
      fin_cases i <;> simp [eOfZ, hs, hb, ← ha']

lemma psd_rank_one_iff (e : Fin 3 → ℝ) :
    ((symTwo e).PosSemidef ∧ (symTwo e).rank = 1) ↔ ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ eOfZ z = e := by
  constructor
  · rintro ⟨hp, hr⟩
    exact exists_z_of_psd_rank_one e hp hr
  · rintro ⟨z, hz, rfl⟩
    exact psd_rank_one_of_ne_zero z hz

/-! ### The transverse coordinate of `normalParam` -/

lemma eCoord_normalParam (w₀ : Fin 6 → ℝ) (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) {u : ℕ}
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
    (p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :
    eCoord (normalParam w₀ L Q p) = eCoord w₀ + p.1.2 := by
  have h : ∀ j : Fin 3, normalParam w₀ L Q p (Fin.natAdd 3 j) = w₀ (Fin.natAdd 3 j) + p.1.2 j := by
    intro j
    change w₀ _ + Fin.append _ _ (Fin.natAdd 3 j) = _
    rw [Fin.append_right]
  funext i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2

/-! ### Lipschitz pieces -/

lemma lipschitz_finAppend {m n : ℕ} :
    LipschitzWith 1 (fun p : (Fin m → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) := by
  refine LipschitzWith.of_edist_le fun p q => ?_
  refine edist_pi_le_iff.2 fun i => ?_
  rw [Prod.edist_eq]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (edist_le_pi_edist p.1 q.1 j).trans (le_max_left _ _)
  · simp only [Fin.append_right]
    exact (edist_le_pi_edist p.2 q.2 j).trans (le_max_right _ _)

lemma lipschitz_normalParam (w₀ : Fin 6 → ℝ) (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) {u : ℕ}
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ)) :
    ∃ K, LipschitzWith K (normalParam w₀ L Q) := by
  set N : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin ((blockA2 L)⁻¹ * blockB0 L)) with hN
  have hfst : LipschitzWith 1 (fun p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) =>
      (p.1.1, p.2)) := by
    have := (LipschitzWith.prod_fst.comp LipschitzWith.prod_fst).prodMk
      (LipschitzWith.prod_snd (α := (Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) (β := Fin u → ℝ))
    simpa using this
  have he : LipschitzWith 1 (fun p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) =>
      p.1.2) := by
    have h := (LipschitzWith.prod_snd.comp LipschitzWith.prod_fst : LipschitzWith (1 * 1)
      (Prod.snd ∘ Prod.fst : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → Fin 3 → ℝ))
    rw [mul_one] at h
    exact h
  have h1 := (Q.symm : (Fin (3 - u) → ℝ) × (Fin u → ℝ) →L[ℝ] (Fin 3 → ℝ)).lipschitzWith.comp hfst
  have h2 := N.lipschitzWith.comp he
  have h3 := lipschitz_finAppend.comp ((h1.sub h2).prodMk he)
  have h4 := (LipschitzWith.const w₀).add h3
  have hfun : normalParam w₀ L Q = fun p => w₀ + Fin.append
      (Q.symm (p.1.1, p.2) - N p.1.2) p.1.2 := by
    funext p
    simp only [normalParam, hN, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]
  rw [hfun]
  exact ⟨_, h4⟩

lemma contDiff_eOfZ : ContDiff ℝ 1 eOfZ := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 0 ^ 2)
    fun_prop
  · change ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 0 * z 1)
    fun_prop
  · change ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 1 ^ 2)
    fun_prop

/-! ### A countable cover by Lipschitz pieces -/

lemma countable_lipschitz_cover {α β : Type*} [PseudoMetricSpace α] [SecondCountableTopology α]
    [PseudoEMetricSpace β] {s : Set α} {F : α → β} (h : LocallyLipschitzOn s F) :
    ∃ (T : ℕ → Set α) (K : ℕ → NNReal), (∀ n, LipschitzOnWith (K n) F (T n)) ∧
      s ⊆ ⋃ n, T n := by
  classical
  by_cases hs : s.Nonempty
  · have h' : ∀ x ∈ s, ∃ K : NNReal, ∃ t ∈ 𝓝[s] x, LipschitzOnWith K F t := fun x hx => h hx
    choose! Kf Tf hTf hLf using h'
    obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hTf
    have htne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hs
      obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hcov hx)
      exact ⟨y, hy⟩
    obtain ⟨e, he⟩ := htc.exists_eq_range htne
    refine ⟨fun n => Tf (e n), fun n => Kf (e n), fun n => hLf _ (hts (he ▸ ⟨n, rfl⟩)), ?_⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
    rw [he] at hy
    obtain ⟨n, rfl⟩ := hy
    exact Set.mem_iUnion.2 ⟨n, hxy⟩
  · refine ⟨fun _ => ∅, fun _ => 0, fun _ => lipschitzOnWith_empty _ _, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hs]
    exact Set.empty_subset _

/-! ### The card -/

theorem solution :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
      (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
      (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
      (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ)) (r : ℝ)
      (W : Set (Fin 6 → ℝ)) (ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ)),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      GC4.IsNormalForm σ w₀ L u Q C A f g r →
      IsOpen W → v₀ ∈ W → W ⊆ GC4.coordDomain →
      W ⊆ GC4.normalCoordInv σ w₀ L Q '' Metric.ball 0 r →
      (∃ K : NNReal, LipschitzWith K ψ) → ψ 0 = 0 →
      GC4.RetainsOnGraph σ w₀ L Q r W ψ →
      {x : Fin 6 → ℝ | ∃ p ∈ Metric.ball (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) r,
          x = GC4.normalCoordInv σ w₀ L Q p ∧ p.2 = ψ p.1 ∧
          (GC4.symTwo p.1.2).PosSemidef ∧ (GC4.symTwo p.1.2).rank = 1} = GC4.rankThreeParam σ w₀ L Q ψ '' GC4.rankThreeParamDom ψ r ∧
      LocallyLipschitzOn (GC4.rankThreeParamDom ψ r) (GC4.rankThreeParam σ w₀ L Q ψ) ∧
      (3 - u) + 2 < 5 ∧
      GC4.retainedRankThree W ⊆ GC4.rankThreeParam σ w₀ L Q ψ '' GC4.rankThreeParamDom ψ r ∧
      (GC4.corrOfVec v₀ ∈ FPC.Orb (GC4.curveC 0) →
        (GC4.blockA2 L).charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C 2) ∧
        u = 1 ∧
        ∃ (S : ℕ → Set (Fin 4 → ℝ)) (Γ' : ℕ → (Fin 4 → ℝ) → (Fin 6 → ℝ)) (K : ℕ → NNReal),
          (∀ n, LipschitzOnWith (K n) (Γ' n) (S n)) ∧ GC4.retainedRankThree W ⊆ ⋃ n, Γ' n '' S n) := by
  intro v₀ σ w₀ Dc L u Q C A f g r W ψ hnat hfix hrank h0 hπ he hchart hDc hcomp hNF hWo hv₀
    hWdom hWsub hψL hψ0 hret
  obtain ⟨hu1, -, ⟨Cs, hQ, hC⟩, hρC, hρA, -, -, -, -, -, -, -, -, hball⟩ := hNF
  obtain ⟨Kψ, hψ⟩ := hψL
  -- the point of the normal form attached to the parameters `(s, z)`
  set P : (Fin (3 - u) → ℝ) × (Fin 2 → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) :=
    fun q => ((q.1, eOfZ q.2), ψ (q.1, eOfZ q.2)) with hPdef
  have hparam : ∀ q, rankThreeParam σ w₀ L Q ψ q = normalCoordInv σ w₀ L Q (P q) := fun q => rfl
  have hE : ∀ p, angE (normalParam w₀ L Q p) = symTwo p.1.2 := by
    intro p
    rw [angE, eCoord_normalParam, he, zero_add]
  -- (1) the set equality
  have hset : {x : Fin 6 → ℝ | ∃ p ∈ Metric.ball
      (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) r,
        x = normalCoordInv σ w₀ L Q p ∧ p.2 = ψ p.1 ∧
        (symTwo p.1.2).PosSemidef ∧ (symTwo p.1.2).rank = 1} =
      rankThreeParam σ w₀ L Q ψ '' rankThreeParamDom ψ r := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl, hp2, hpsd, hrk⟩
      obtain ⟨z, hz, hez⟩ := exists_z_of_psd_rank_one _ hpsd hrk
      have hPp : P (p.1.1, z) = p := by
        rw [hPdef]
        simp only [hez]
        rw [← hp2]
      refine ⟨(p.1.1, z), ⟨hz, ?_⟩, ?_⟩
      · change P (p.1.1, z) ∈ _
        rw [hPp]; exact hp
      · rw [hparam, hPp]
    · rintro ⟨q, ⟨hq2, hqb⟩, rfl⟩
      exact ⟨P q, hqb, rfl, rfl, psd_rank_one_of_ne_zero q.2 hq2⟩
  -- (2) local Lipschitz continuity
  have hG : LocallyLipschitz (fun q => normalParam w₀ L Q (P q)) := by
    obtain ⟨Kn, hn⟩ := lipschitz_normalParam w₀ L Q
    have hE1 : LocallyLipschitz (fun q : (Fin (3 - u) → ℝ) × (Fin 2 → ℝ) => (q.1, eOfZ q.2)) :=
      LipschitzWith.prod_fst.locallyLipschitz.prodMk
        (contDiff_eOfZ.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz)
    have hP : LocallyLipschitz P := hE1.prodMk (hψ.locallyLipschitz.comp hE1)
    exact hn.locallyLipschitz.comp hP
  have hloc : LocallyLipschitzOn (rankThreeParamDom ψ r) (rankThreeParam σ w₀ L Q ψ) := by
    intro q hq
    have hw : normalParam w₀ L Q (P q) ∈ angDomain := (hball _ hq.2).1
    obtain ⟨Ka, U, hU, hLa⟩ :=
      ((FixedPoints.Helpers.N4Angular.contDiffAt_angChart σ _ hw.2.2.1 hw.2.2.2).of_le
        le_top).exists_lipschitzOnWith
    obtain ⟨Kg, V, hV, hLg⟩ := hG q
    refine ⟨Ka * Kg, V ∩ (fun q => normalParam w₀ L Q (P q)) ⁻¹' U,
      mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hV (hG.continuous.continuousAt hU)), ?_⟩
    exact hLa.comp (hLg.mono Set.inter_subset_left)
      ((Set.mapsTo_preimage _ _).mono_left Set.inter_subset_right)
  -- (4) retained rank-three points
  have hret3 : retainedRankThree W ⊆ rankThreeParam σ w₀ L Q ψ '' rankThreeParamDom ψ r := by
    rintro x ⟨hxW, ⟨hxpsd, hxrk⟩, hall⟩
    have hz : ∀ k : ℕ, ∃ p ∈ Metric.ball
        (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) r,
        normalCoordInv σ w₀ L Q p = coordMap^[k] x := fun k => hWsub (hall k)
    choose z hzb hzx using hz
    have hgraph := hret x hxW hall z (fun k => ⟨hzb k, hzx k⟩) 0
    have hx0 : normalCoordInv σ w₀ L Q (z 0) = x := by
      simpa using hzx 0
    have hw : normalParam w₀ L Q (z 0) ∈ angDomain := (hball _ (hzb 0)).1
    have h72d3 := (FixedPoints.GC4.angular_coordinates_psd_rank σ _ hw).2.2.2
    have hcx : angChart σ (normalParam w₀ L Q (z 0)) = x := hx0
    rw [hcx, hE] at h72d3
    obtain ⟨hpsd, hrk⟩ := h72d3.1 ⟨hxpsd, hxrk⟩
    rw [← hset]
    exact ⟨z 0, hzb 0, hx0.symm, hgraph, hpsd, hrk⟩
  refine ⟨hset, hloc, by omega, hret3, ?_⟩
  -- (5) the square endpoint
  intro hsq
  have hchar : (blockA2 L).charpoly =
      (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C 2) := by
    have := ((FixedPoints.GC4.derivative_block_form_rank_two v₀ σ w₀ Dc L hnat hfix hrank h0 hπ
      he hchart hDc hcomp).2.2.2.2.2 0 le_rfl (by norm_num) hsq).1
    have h1 : (1 + 6 * (0 : ℝ) ^ 2) = 1 := by norm_num
    have h2 : (2 - 6 * (0 : ℝ) ^ 2) = 2 := by norm_num
    rw [this, h1, h2]
    ring
  have hu : u = 1 :=
    FixedPoints.Helpers.N4SplitCount.u_eq_one_of_charpoly _ hchar u Q Cs A C hQ hC hρC hρA
  refine ⟨hchar, hu, ?_⟩
  obtain ⟨T, K, hTL, hcov⟩ := countable_lipschitz_cover hloc
  have hfin : Module.finrank ℝ (Fin 4 → ℝ) =
      Module.finrank ℝ ((Fin (3 - u) → ℝ) × (Fin 2 → ℝ)) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  set e : (Fin 4 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin 2 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq hfin with hedef
  refine ⟨fun n => e ⁻¹' T n, fun _ => rankThreeParam σ w₀ L Q ψ ∘ e,
    fun n => K n * ‖(e : (Fin 4 → ℝ) →L[ℝ] (Fin (3 - u) → ℝ) × (Fin 2 → ℝ))‖₊,
    fun n => (hTL n).comp
      (e : (Fin 4 → ℝ) →L[ℝ] (Fin (3 - u) → ℝ) × (Fin 2 → ℝ)).lipschitzWith.lipschitzOnWith
      (Set.mapsTo_preimage _ _), ?_⟩
  intro x hx
  obtain ⟨q, hq, rfl⟩ := hret3 hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hcov hq)
  refine Set.mem_iUnion.2 ⟨n, e.symm q, ?_, ?_⟩
  · change e (e.symm q) ∈ T n
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hn
  · simp

end FixedPoints.Proofs.GC4.retained_rank_three_part_few_parameters
