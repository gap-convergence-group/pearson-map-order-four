import Mathlib

/-!
# Brouwer degree on a box: homotopy invariance of the signed root count

For `f : ℝᵏ → ℝᵏ` and a box `[lo, hi]`, `signedCount f lo hi y` is `∑ sign det Df(x)` over the
roots `x ∈ [lo, hi]` of `f x = y`.

* `exists_radius_integral_eq_signedCount`: at a regular value with no root on the faces of the box,
  the Heinz integral `∫_{[lo,hi]} φ (f x) · det Df(x) dx` equals the signed count for every continuous
  `φ` of integral `1` supported in a small ball around `y`.
* `integral_homotopy_eq`: for a `C²` homotopy `H` and a `C¹` function `φ` vanishing at `H τ x` on the
  faces of the box, the Heinz integral at `τ = 1` equals the one at `τ = 0` (the pulled-back form
  `H*(φ dz₁ ∧ … ∧ dz_k)` is closed by `extDeriv_pullback`; integrate its exterior derivative over
  `[0,1] × [lo,hi]` with the divergence theorem on a box).
* `signedCount_homotopy`: **homotopy invariance of the signed count**.
* `odd_ncard_of_signedCount_eq_one`: a signed count `1` over regular roots forces an odd number of roots.
* `finite_and_ncard_eq_of_mem_connectedComponentIn`: for a proper `C¹` map, fibres over regular values
  are finite and their cardinality is constant on connected components of the regular values.

Reference: E. Heinz, *An elementary analytic theory of the degree of mapping in n-dimensional space*,
J. Math. Mech. 8 (1959), 231–247.
-/

open Set MeasureTheory

namespace Leanist.Degree

variable {k : ℕ}

/-- The open box `∏ (lo i, hi i)`. -/
def openBox (lo hi : Fin k → ℝ) : Set (Fin k → ℝ) := univ.pi fun i => Ioo (lo i) (hi i)

/-- The Jacobian determinant `det Df(x)`. -/
noncomputable def jac (f : (Fin k → ℝ) → (Fin k → ℝ)) (x : Fin k → ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ f x : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))

/-- The signed count `∑_{x ∈ [lo,hi], f x = y} sign det Df(x)`; meaningful when the root set is
finite (a `finsum` over an infinite set is `0`). -/
noncomputable def signedCount (f : (Fin k → ℝ) → (Fin k → ℝ)) (lo hi y : Fin k → ℝ) : ℤ :=
  ∑ᶠ x ∈ Icc lo hi ∩ f ⁻¹' {y}, ((SignType.sign (jac f x) : SignType) : ℤ)

open scoped Topology

/-- The coordinatewise open box is open. -/
lemma isOpen_openBox (lo hi : Fin k → ℝ) : IsOpen (openBox lo hi) := by
  exact isOpen_set_pi (toFinite _) (fun _ _ => isOpen_Ioo)

/-- Every point of the open box lies in the closed box. -/
lemma openBox_subset_Icc (lo hi : Fin k → ℝ) : openBox lo hi ⊆ Icc lo hi := by
  intro x hx
  rw [openBox, mem_univ_pi] at hx
  exact ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

/-- A finite collection of neighborhoods contains a common metric ball. -/
lemma exists_ball_subset_finite_intersection {E ι : Type*} [PseudoMetricSpace E]
    [Finite ι] {y : E} {U : ι → Set E}
    (hU : ∀ i, IsOpen (U i)) (hy : ∀ i, y ∈ U i) :
    ∃ ε > 0, ∀ i, Metric.ball y ε ⊆ U i := by
  have hnhds : (⋂ i, U i) ∈ nhds y :=
    Filter.iInter_mem.mpr (fun i => (hU i).mem_nhds (hy i))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  exact ⟨ε, hε, fun i x hx => mem_iInter.mp (hsub hx) i⟩

/-- Remove a region where the integrand vanishes, then integrate disjoint pieces. -/
lemma integral_eq_sum_of_disjoint_cover {E ι : Type*} [MeasurableSpace E]
    [Fintype ι] {μ : Measure E} {K : Set E} {W : ι → Set E} {g : E → ℝ}
    (hW : ∀ i, MeasurableSet (W i)) (hsub : ∀ i, W i ⊆ K)
    (hdisj : Pairwise (fun i j => Disjoint (W i) (W j))) (hg : IntegrableOn g K μ)
    (hzero : ∀ x ∈ K, x ∉ ⋃ i, W i → g x = 0) :
    ∫ x in K, g x ∂μ = ∑ i, ∫ x in W i, g x ∂μ := by
  have hU : MeasurableSet (⋃ i, W i) := MeasurableSet.iUnion hW
  have hUK : (⋃ i, W i) ⊆ K := iUnion_subset hsub
  have hz : ∫ x in K \ ⋃ i, W i, g x ∂μ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hzero x hx.1 hx.2)
  have heq : ∫ x in K, g x ∂μ = ∫ x in ⋃ i, W i, g x ∂μ := by
    have hdiff := setIntegral_sdiff hU hg hUK
    rw [hz] at hdiff
    exact (sub_eq_zero.mp hdiff.symm)
  rw [heq]
  exact integral_iUnion_fintype hW hdisj (fun i => hg.mono_set (hsub i))

/-- Express the finite root count as a real sum over the root subtype. -/
lemma signedCount_eq_sum_roots (lo hi y : Fin k → ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ))
    [Fintype ↥(Icc lo hi ∩ f ⁻¹' {y})] :
    (signedCount f lo hi y : ℝ) =
      ∑ x : ↥(Icc lo hi ∩ f ⁻¹' {y}), (SignType.sign (jac f x) : ℝ) := by
  unfold signedCount
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp only [Int.cast_sum, SignType.intCast_cast]


/-- The Jacobian of a continuously differentiable map is continuous on its open domain. -/
lemma continuousOn_jac {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {V : Set (Fin k → ℝ)} (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V) :
    ContinuousOn (jac f) V := by
  exact ContinuousLinearMap.continuous_det.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen hV le_rfl)

/-- A regular point has an injective open neighborhood with open image and constant Jacobian sign. -/
lemma exists_regular_jacobian_neighborhood {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {V U : Set (Fin k → ℝ)} {x : Fin k → ℝ}
    (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V) (hx : x ∈ V)
    (hreg : jac f x ≠ 0) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ W : Set (Fin k → ℝ), x ∈ W ∧ IsOpen W ∧ W ⊆ U ∩ V ∧
      InjOn f W ∧ IsOpen (f '' W) ∧
      ∀ z ∈ W, jac f z = (SignType.sign (jac f x) : ℝ) * |jac f z| := by
  have hdet : (fderiv ℝ f x).det ≠ 0 := hreg
  let A := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hdet
  have hfx : ContDiffAt ℝ 1 f x := hf.contDiffAt (hV.mem_nhds hx)
  have hder : HasFDerivAt f (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) x := by
    dsimp only [A]
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hfx.differentiableAt_one.hasFDerivAt
  let e := hfx.toOpenPartialHomeomorph f hder one_ne_zero
  have hxe : x ∈ e.source := hfx.mem_toOpenPartialHomeomorph_source hder one_ne_zero
  have hcont : ContinuousAt (jac f) x :=
    ((continuousOn_jac hV hf) x hx).continuousAt (hV.mem_nhds hx)
  have hsign : ContinuousAt (fun z => SignType.sign (jac f z)) x :=
    (continuousAt_sign_of_ne_zero hreg).comp hcont
  have hs : ∀ᶠ z in 𝓝 x, SignType.sign (jac f z) = SignType.sign (jac f x) :=
    hsign.eventually ((isOpen_discrete {SignType.sign (jac f x)}).mem_nhds (mem_singleton _))
  obtain ⟨S, hS, hSo, hxS⟩ := mem_nhds_iff.mp hs
  let W := e.source ∩ (U ∩ V) ∩ S
  have hWo : IsOpen W := (e.open_source.inter (hU.inter hV)).inter hSo
  have hWe : W ⊆ e.source := fun z hz => hz.1.1
  refine ⟨W, ⟨⟨hxe, hxU, hx⟩, hxS⟩, hWo, (fun z hz => hz.1.2), ?_, ?_, ?_⟩
  · exact e.injOn.mono hWe
  · exact e.isOpen_image_of_subset_source hWo hWe
  · intro z hz
    rw [← hS hz.2]
    exact (sign_mul_abs (jac f z)).symm

/-- A compact fiber whose points have injective neighborhoods is finite. -/
theorem finite_compact_fiber_of_local_injective
    {E F : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace F] [T1Space F]
    {K : Set E} {f : E → F} {y : F}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (hloc : ∀ x ∈ K ∩ f ⁻¹' {y},
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ InjOn f U) :
    (K ∩ f ⁻¹' {y}).Finite := by
  have hclosed : IsClosed (K ∩ f ⁻¹' {y}) :=
    hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  apply (hK.of_isClosed_subset hclosed inter_subset_left).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U, hUopen, hxU, hUinj⟩ := hloc x hx
  refine ⟨U, hUopen, ?_⟩
  ext z
  constructor
  · intro hz
    have hzx : z = x := hUinj hz.1 hxU (hz.2.2.trans hx.2.symm)
    simpa only [mem_singleton_iff] using hzx
  · intro hz
    rw [mem_singleton_iff] at hz
    subst z
    exact ⟨hxU, hx⟩

/-- Shrink prescribed neighborhoods of finitely many points to pairwise disjoint open sets. -/
theorem finite_separated_open_neighborhoods
    {E : Type*} [TopologicalSpace E] [T2Space E]
    {S : Set E} (hS : S.Finite) {V : E → Set E}
    (hVopen : ∀ x ∈ S, IsOpen (V x)) (hVmem : ∀ x ∈ S, x ∈ V x) :
    ∃ U : E → Set E,
      (∀ x ∈ S, IsOpen (U x) ∧ x ∈ U x ∧ U x ⊆ V x) ∧
      S.PairwiseDisjoint U := by
  obtain ⟨W, hW, hWdisj⟩ := hS.t2_separation
  refine ⟨fun x => W x ∩ V x, ?_, ?_⟩
  · intro x hx
    exact ⟨(hW x).2.inter (hVopen x hx), ⟨(hW x).1, hVmem x hx⟩,
      inter_subset_right⟩
  · intro x hx z hz hxz
    exact (hWdisj hx hz hxz).mono inter_subset_left inter_subset_left

/-- An open neighborhood of a compact fiber contains all nearby fibers inside the compact set. -/
theorem compact_fiber_neighborhood_contains_small_preimages
    {E F : Type*} [TopologicalSpace E] [MetricSpace F]
    {K O : Set E} {f : E → F} {y : F}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hO : IsOpen O)
    (hcover : K ∩ f ⁻¹' {y} ⊆ O) :
    ∃ ε > 0, ∀ x ∈ K, dist (f x) y < ε → x ∈ O := by
  have hrem : IsCompact (K ∩ Oᶜ) := hK.inter_right hO.isClosed_compl
  have himg : IsClosed (f '' (K ∩ Oᶜ)) :=
    (hrem.image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  have hy : y ∈ (f '' (K ∩ Oᶜ))ᶜ := by
    rintro ⟨x, hx, hxy⟩
    exact hx.2 (hcover ⟨hx.1, hxy⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp himg.isOpen_compl y hy
  refine ⟨ε, hε, ?_⟩
  intro x hx hdist
  by_contra hxO
  exact hball hdist ⟨x, ⟨hx, hxO⟩, rfl⟩


/-- Change variables on an injective set with constant Jacobian sign and a supported test function. -/
theorem local_signed_integral
    (f : (Fin k → ℝ) → (Fin k → ℝ)) (W : Set (Fin k → ℝ))
    (hW : MeasurableSet W) (hf : ∀ x ∈ W, DifferentiableAt ℝ f x)
    (hinj : InjOn f W) (s : ℝ) (hs : ∀ x ∈ W, jac f x = s * |jac f x|)
    (y : Fin k → ℝ) (ε : ℝ) (hcover : Metric.ball y ε ⊆ f '' W)
    (φ : (Fin k → ℝ) → ℝ) (hφ : ∀ z, φ z ≠ 0 → dist z y < ε)
    (hint : ∫ z, φ z = 1) :
    ∫ x in W, φ (f x) * jac f x = s := by
  have hchange : ∫ z in f '' W, φ z = ∫ x in W, |jac f x| * φ (f x) := by
    simpa only [jac, smul_eq_mul] using
      integral_image_eq_integral_abs_det_fderiv_smul volume hW
        (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt) hinj φ
  have hwhole : ∫ z in f '' W, φ z = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hint]
    intro z hz
    by_contra hn
    exact hz (hcover (hφ z hn))
  calc
    (∫ x in W, φ (f x) * jac f x) =
        ∫ x in W, s * (|jac f x| * φ (f x)) := by
      apply setIntegral_congr_fun hW
      intro x hx
      dsimp only
      calc
        φ (f x) * jac f x = φ (f x) * (s * |jac f x|) :=
          congrArg (fun a => φ (f x) * a) (hs x hx)
        _ = s * (|jac f x| * φ (f x)) := by ring
    _ = s * ∫ x in W, |jac f x| * φ (f x) := integral_const_mul _ _
    _ = s := by rw [← hchange, hwhole, mul_one]

/-- A continuous test function gives an integrable signed Jacobian on any compact subdomain. -/
theorem signed_integrand_integrableOn_compact
    (f : (Fin k → ℝ) → (Fin k → ℝ)) (V K : Set (Fin k → ℝ))
    (hV : IsOpen V) (hKV : K ⊆ V) (hK : IsCompact K) (hf : ContDiffOn ℝ 1 f V)
    (φ : (Fin k → ℝ) → ℝ) (hφ : Continuous φ) :
    IntegrableOn (fun x => φ (f x) * jac f x) K := by
  exact ((hφ.comp_continuousOn hf.continuousOn).mul (continuousOn_jac hV hf)).mono hKV
    |>.integrableOn_compact hK


theorem exists_radius_integral_eq_signedCount (lo hi : Fin k → ℝ)
    (f : (Fin k → ℝ) → (Fin k → ℝ)) (V : Set (Fin k → ℝ)) (hV : IsOpen V)
    (hboxV : Icc lo hi ⊆ V) (hf : ContDiffOn ℝ 1 f V) (y : Fin k → ℝ)
    (hint : ∀ x ∈ Icc lo hi, f x = y → x ∈ openBox lo hi)
    (hreg : ∀ x ∈ Icc lo hi, f x = y → jac f x ≠ 0) :
    (Icc lo hi ∩ f ⁻¹' {y}).Finite ∧
      ∃ ε > 0, ∀ φ : (Fin k → ℝ) → ℝ, Continuous φ → (∀ z, φ z ≠ 0 → dist z y < ε) →
        ∫ z, φ z = 1 → ∫ x in Icc lo hi, φ (f x) * jac f x = signedCount f lo hi y := by
  classical
  let R : Set (Fin k → ℝ) := Icc lo hi ∩ f ⁻¹' {y}
  have hfinite : R.Finite := by
    apply finite_compact_fiber_of_local_injective isCompact_Icc
      (hf.continuousOn.mono hboxV)
    intro x hx
    obtain ⟨W, hxW, hWo, _, hWi, _, _⟩ :=
      exists_regular_jacobian_neighborhood hV hf (hboxV hx.1) (hreg x hx.1 hx.2)
        isOpen_univ (mem_univ x)
    exact ⟨W, hWo, hxW, hWi⟩
  refine ⟨hfinite, ?_⟩
  let : Fintype R := hfinite.fintype
  obtain ⟨U, hU, hUdisj⟩ := finite_separated_open_neighborhoods hfinite
    (V := fun _ => openBox lo hi) (fun _ _ => isOpen_openBox lo hi)
    (fun x hx => hint x hx.1 hx.2)
  have hcharts : ∀ x : R,
      ∃ W : Set (Fin k → ℝ), (x : Fin k → ℝ) ∈ W ∧ IsOpen W ∧
        W ⊆ U x ∩ V ∧ InjOn f W ∧ IsOpen (f '' W) ∧
        ∀ z ∈ W, jac f z = (SignType.sign (jac f x) : ℝ) * |jac f z| := by
    intro x
    exact exists_regular_jacobian_neighborhood hV hf (hboxV x.property.1)
      (hreg x x.property.1 x.property.2) (hU x x.property).1
      (hU x x.property).2.1
  choose W hWmem hWopen hWsub hWinj hWimage hWsign using hcharts
  have hWbox : ∀ i, W i ⊆ Icc lo hi := by
    intro i z hz
    exact openBox_subset_Icc lo hi ((hU i i.property).2.2 (hWsub i hz).1)
  have hWdisj : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j hij
    exact (hUdisj i.property j.property (fun h => hij (Subtype.ext h))).mono
      (fun z hz => (hWsub i hz).1) (fun z hz => (hWsub j hz).1)
  have hyimage : ∀ i, y ∈ f '' W i := by
    intro i
    exact ⟨i, hWmem i, i.property.2⟩
  obtain ⟨ρ, hρ, hρsub⟩ := exists_ball_subset_finite_intersection hWimage hyimage
  have hO : IsOpen (⋃ i, W i) := isOpen_iUnion hWopen
  have hcover : Icc lo hi ∩ f ⁻¹' {y} ⊆ ⋃ i, W i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hWmem ⟨x, hx⟩⟩
  obtain ⟨δ, hδ, hδsub⟩ := compact_fiber_neighborhood_contains_small_preimages
    isCompact_Icc (hf.continuousOn.mono hboxV) hO hcover
  refine ⟨min ρ δ, lt_min hρ hδ, ?_⟩
  intro φ hφcont hφsupport hφint
  have hg : IntegrableOn (fun x => φ (f x) * jac f x) (Icc lo hi) :=
    signed_integrand_integrableOn_compact f V (Icc lo hi) hV hboxV isCompact_Icc
      hf φ hφcont
  have hzero : ∀ x ∈ Icc lo hi, x ∉ ⋃ i, W i → φ (f x) * jac f x = 0 := by
    intro x hx hout
    have hφzero : φ (f x) = 0 := by
      by_contra hn
      exact hout (hδsub x hx (lt_of_lt_of_le (hφsupport (f x) hn) (min_le_right _ _)))
    rw [hφzero, zero_mul]
  calc
    (∫ x in Icc lo hi, φ (f x) * jac f x) =
        ∑ i : R, ∫ x in W i, φ (f x) * jac f x :=
      integral_eq_sum_of_disjoint_cover (fun i => (hWopen i).measurableSet)
        hWbox hWdisj hg hzero
    _ = ∑ i : R, (SignType.sign (jac f i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      apply local_signed_integral f (W i) (hWopen i).measurableSet
        (fun x hx => (hf.contDiffAt (hV.mem_nhds (hWsub i hx).2)).differentiableAt_one)
        (hWinj i) _ (hWsign i) y (min ρ δ)
        (Subset.trans (Metric.ball_subset_ball (min_le_left ρ δ)) (hρsub i)) φ hφsupport hφint
    _ = signedCount f lo hi y := (signedCount_eq_sum_roots lo hi y f).symm



/-- The standard volume form, with its continuity bundled. -/
noncomputable def standardVolumeForm (n : ℕ) :
    (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { (Pi.basisFun ℝ (Fin n)).det with
    cont := by
      change Continuous (fun v : Fin n → (Fin n → ℝ) => (Pi.basisFun ℝ (Fin n)).det v)
      simp only [Pi.basisFun_det_apply]
      exact continuous_id.matrix_det }

/-- An alternating form of degree greater than the dimension vanishes. -/
lemma alternatingForm_above_dimension (n : ℕ)
    (ω : (Fin n → ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) : ω = 0 := by
  ext v
  apply ω.toAlternatingMap.map_linearDependent
  intro hv
  have h : n + 1 ≤ n := by simpa using hv.fintype_card_le_finrank
  omega

/-- The pullback of a scalar multiple of the standard volume form. -/
noncomputable def volumePullback {n m : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) (z : Fin m → ℝ) :
    (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  (φ (f z) • standardVolumeForm n).compContinuousLinearMap (fderiv ℝ f z)

lemma volumePullback_differentiableAt {n m : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    {z : Fin m → ℝ} (hf : ContDiffAt ℝ 2 f z) (hφ : ContDiff ℝ 1 φ) :
    DifferentiableAt ℝ (volumePullback f φ) z := by
  have hd : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((hφ.differentiable (by norm_num) (f z)).comp z hd |>.smul_const
    (standardVolumeForm n)).continuousAlternatingMapCompContinuousLinearMap hdf

lemma extDeriv_volumePullback {n m : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    {z : Fin m → ℝ} (hf : ContDiffAt ℝ 2 f z) (hφ : ContDiff ℝ 1 φ) :
    extDeriv (volumePullback f φ) z = 0 := by
  have hb : DifferentiableAt ℝ (fun y => φ y • standardVolumeForm n) (f z) :=
    (hφ.differentiable (by norm_num) (f z)).smul_const _
  change extDeriv (fun z => (φ (f z) • standardVolumeForm n).compContinuousLinearMap
    (fderiv ℝ f z)) z = 0
  rw [extDeriv_pullback hb hf (by norm_num [minSmoothness]),
    alternatingForm_above_dimension n (extDeriv (fun y => φ y • standardVolumeForm n) (f z))]
  ext v
  rfl

/-- The total oriented flux of a closed differentiable form through a box is zero. -/
lemma closedForm_box_flux {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : a ≤ b)
    (ω : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ∀ z ∈ Icc a b, DifferentiableAt ℝ ω z)
    (hclosed : ∀ z ∈ Icc a b, extDeriv ω z = 0) :
    (∑ i : Fin (n + 1),
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (-1 : ℝ) ^ i.val * ω (i.insertNth (b i) x) (i.removeNth (fun j : Fin (n + 1) => (Pi.single j 1 : Fin (n + 1) → ℝ)))) -
       ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (-1 : ℝ) ^ i.val * ω (i.insertNth (a i) x) (i.removeNth (fun j : Fin (n + 1) => (Pi.single j 1 : Fin (n + 1) → ℝ))))) = 0 := by
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun j => Pi.single j 1
  let F (i : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :=
    (-1 : ℝ) ^ i.val • ω z (i.removeNth e)
  let D (i : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :=
    (-1 : ℝ) ^ i.val • fderiv ℝ (fun z => ω z (i.removeNth e)) z
  have heval (z) (hz : z ∈ Icc a b) (i : Fin (n + 1)) :
      DifferentiableAt ℝ (fun z => ω z (i.removeNth e)) z :=
    (hω z hz).continuousAlternatingMap_apply (fun _ => differentiableAt_const _)
  have hD (z) (hz : z ∈ Icc a b) : ∑ i, D i z (e i) = 0 := by
    have h := extDeriv_apply (hω z hz) e
    rw [hclosed z hz] at h
    simpa [D] using h.symm
  have hi : IntegrableOn (fun z => ∑ i, D i z (e i)) (Icc a b) := by
    exact (integrableOn_zero (μ := volume) (s := Icc a b)).congr_fun
      (fun z hz => (hD z hz).symm) measurableSet_Icc
  have hd := integral_divergence_of_hasFDerivAt_off_countable' a b hab F D ∅
    Set.countable_empty
    (fun i z hz => ((heval z hz i).const_smul ((-1 : ℝ) ^ i.val)).continuousAt.continuousWithinAt)
    (fun z hz i => ((heval z ⟨fun j => (hz.1 j (mem_univ j)).1.le,
      fun j => (hz.1 j (mem_univ j)).2.le⟩ i).hasFDerivAt.const_smul ((-1 : ℝ) ^ i.val))) hi
  have hz : (∫ z in Icc a b, ∑ i, D i z (e i)) = 0 := by
    calc
      _ = ∫ _ in Icc a b, (0 : ℝ) := setIntegral_congr_fun measurableSet_Icc hD
      _ = 0 := by simp
  rw [hz] at hd
  exact hd.symm

/-- Membership in a box split into its time and spatial coordinates. -/
lemma mem_timeSpace_box (a b : ℝ) (lo hi : Fin k → ℝ) (z : Fin (k + 1) → ℝ) :
    z ∈ Icc (Fin.cons a lo) (Fin.cons b hi) ↔
      z 0 ∈ Icc a b ∧ Fin.tail z ∈ Icc lo hi := by
  simp only [mem_Icc, Fin.cons_le, Fin.le_cons]
  tauto

/-- Inserting a coordinate in its allowed interval gives a point in the full box. -/
lemma insertNth_mem_box {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    {c : ℝ} (hc : c ∈ Icc (a i) (b i)) {x : Fin n → ℝ}
    (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth c x ∈ Icc a b := by
  exact ⟨Fin.le_insertNth_iff.mpr ⟨hc.1, hx.1⟩,
    Fin.insertNth_le_iff.mpr ⟨hc.2, hx.2⟩⟩

/-- On a time face, the pullback volume form is the spatial Jacobian integrand. -/
lemma volumePullback_timeFace (H : ℝ → (Fin k → ℝ) → (Fin k → ℝ))
    (φ : (Fin k → ℝ) → ℝ) (τ : ℝ) (x : Fin k → ℝ)
    (hH : DifferentiableAt ℝ (fun z : Fin (k + 1) → ℝ => H (z 0) (Fin.tail z))
      (Fin.cons τ x)) :
    volumePullback (fun z : Fin (k + 1) → ℝ => H (z 0) (Fin.tail z)) φ (Fin.cons τ x)
      ((0 : Fin (k + 1)).removeNth
        (fun j : Fin (k + 1) => (Pi.single j 1 : Fin (k + 1) → ℝ))) =
      φ (H τ x) * jac (H τ) x := by
  let L : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    (0 : (Fin k → ℝ) →L[ℝ] ℝ).finCons (ContinuousLinearMap.id ℝ (Fin k → ℝ))
  have hc : HasFDerivAt (fun y : Fin k → ℝ => Fin.cons τ y) L x :=
    (hasFDerivAt_const τ x).finCons (hasFDerivAt_id x)
  have hd : fderiv ℝ (H τ) x =
      (fderiv ℝ (fun z : Fin (k + 1) → ℝ => H (z 0) (Fin.tail z)) (Fin.cons τ x)).comp L := by
    simpa only [Function.comp_def, Fin.cons_zero, Fin.tail_cons] using (hH.hasFDerivAt.comp x hc).fderiv
  have hL (i : Fin k) : L (Pi.single i 1) = Pi.single i.succ 1 := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [L, ContinuousLinearMap.finCons, Pi.single_apply]
  have hv : (fun i : Fin k =>
      fderiv ℝ (fun z : Fin (k + 1) → ℝ => H (z 0) (Fin.tail z)) (Fin.cons τ x)
        (Pi.single i.succ 1)) =
      (fderiv ℝ (H τ) x : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) ∘ Pi.basisFun ℝ (Fin k) := by
    funext i
    simp only [Function.comp_apply, Pi.basisFun_apply]
    change _ = fderiv ℝ (H τ) x (Pi.single i 1)
    rw [hd, ContinuousLinearMap.comp_apply, hL]
  change φ (H τ x) * (Pi.basisFun ℝ (Fin k)).det
    (fun i => fderiv ℝ (fun z : Fin (k + 1) → ℝ => H (z 0) (Fin.tail z)) (Fin.cons τ x)
      (Pi.single i.succ 1)) = _
  rw [hv, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rfl

theorem integral_homotopy_eq (lo hi : Fin k → ℝ) (hlh : ∀ i, lo i < hi i)
    (H : ℝ → (Fin k → ℝ) → (Fin k → ℝ)) (U : Set (ℝ × (Fin k → ℝ))) (hU : IsOpen U)
    (hsub : Icc (0 : ℝ) 1 ×ˢ Icc lo hi ⊆ U)
    (hH : ContDiffOn ℝ 2 (fun z : ℝ × (Fin k → ℝ) => H z.1 z.2) U)
    (φ : (Fin k → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hside : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc lo hi, x ∉ openBox lo hi → φ (H τ x) = 0) :
    ∫ x in Icc lo hi, φ (H 1 x) * jac (H 1) x = ∫ x in Icc lo hi, φ (H 0 x) * jac (H 0) x := by
  let a : Fin (k + 1) → ℝ := Fin.cons 0 lo
  let b : Fin (k + 1) → ℝ := Fin.cons 1 hi
  let Φ : (Fin (k + 1) → ℝ) → (Fin k → ℝ) := fun z => H (z 0) (Fin.tail z)
  let ω := volumePullback Φ φ
  have hab : a ≤ b := Fin.cons_le_cons.mpr ⟨by norm_num, fun i => (hlh i).le⟩
  have hcoords : ContDiff ℝ 2 (fun z : Fin (k + 1) → ℝ => (z 0, Fin.tail z)) := by
    apply ContDiff.prodMk
    · exact contDiff_apply ℝ ℝ 0
    · apply contDiff_pi.mpr
      intro i
      exact contDiff_apply ℝ ℝ i.succ
  have hreg (z) (hz : z ∈ Icc a b) : ContDiffAt ℝ 2 Φ z := by
    have hm := (mem_timeSpace_box 0 1 lo hi z).mp hz
    exact (hH.contDiffAt (hU.mem_nhds (hsub hm))).comp z hcoords.contDiffAt
  have hflux := closedForm_box_flux a b hab ω
    (fun z hz => volumePullback_differentiableAt (hreg z hz) hφ)
    (fun z hz => extDeriv_volumePullback (hreg z hz) hφ)
  have hvanish (j : Fin k) (c : ℝ) (hc : c = lo j ∨ c = hi j)
      (x : Fin k → ℝ) (hx : x ∈ Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove)) :
      ω (j.succ.insertNth c x) = 0 := by
    have hci : c ∈ Icc (a j.succ) (b j.succ) := by
      rcases hc with rfl | rfl <;> simp [a, b, (hlh j).le]
    have hz := insertNth_mem_box a b j.succ hci hx
    have hm := (mem_timeSpace_box 0 1 lo hi _).mp hz
    have hbd : Fin.tail (j.succ.insertNth c x : Fin (k + 1) → ℝ) ∉ openBox lo hi := by
      intro hopen
      have hj := hopen j (mem_univ j)
      have hval : Fin.tail (j.succ.insertNth c x : Fin (k + 1) → ℝ) j = c := by
        simp [Fin.tail]
      change lo j < Fin.tail (j.succ.insertNth c x : Fin (k + 1) → ℝ) j ∧
        Fin.tail (j.succ.insertNth c x : Fin (k + 1) → ℝ) j < hi j at hj
      rw [hval] at hj
      rcases hc with rfl | rfl
      · exact (lt_irrefl _ hj.1)
      · exact (lt_irrefl _ hj.2)
    have hzero := hside _ hm.1 _ hm.2 hbd
    simp only [ω, volumePullback, Φ, hzero, zero_smul]
    ext v
    rfl
  have hsideFlux (j : Fin k) :
      ((∫ x in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        (-1 : ℝ) ^ j.succ.val * ω (j.succ.insertNth (b j.succ) x)
          (j.succ.removeNth (fun i : Fin (k + 1) => (Pi.single i 1 : Fin (k + 1) → ℝ)))) -
       ∫ x in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        (-1 : ℝ) ^ j.succ.val * ω (j.succ.insertNth (a j.succ) x)
          (j.succ.removeNth (fun i : Fin (k + 1) => (Pi.single i 1 : Fin (k + 1) → ℝ)))) = 0 := by
    have hu : (∫ x in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        (-1 : ℝ) ^ j.succ.val * ω (j.succ.insertNth (b j.succ) x)
          (j.succ.removeNth (fun i : Fin (k + 1) => (Pi.single i 1 : Fin (k + 1) → ℝ)))) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [hvanish j (b j.succ) (Or.inr rfl) x hx]
      simp
    have hl : (∫ x in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        (-1 : ℝ) ^ j.succ.val * ω (j.succ.insertNth (a j.succ) x)
          (j.succ.removeNth (fun i : Fin (k + 1) => (Pi.single i 1 : Fin (k + 1) → ℝ)))) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [hvanish j (a j.succ) (Or.inl rfl) x hx]
      simp
    rw [hu, hl, sub_self]
  rw [Fin.sum_univ_succ] at hflux
  simp only [hsideFlux, Finset.sum_const_zero, add_zero] at hflux
  have hface (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      (∫ x in Icc lo hi, ω (Fin.cons τ x)
        ((0 : Fin (k + 1)).removeNth
          (fun i : Fin (k + 1) => (Pi.single i 1 : Fin (k + 1) → ℝ)))) =
        ∫ x in Icc lo hi, φ (H τ x) * jac (H τ) x := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    apply volumePullback_timeFace
    apply (hreg _ ?_).differentiableAt (by norm_num)
    exact (mem_timeSpace_box 0 1 lo hi _).mpr (by simpa using And.intro hτ hx)
  have hupper := hface 1 (by norm_num)
  have hlower := hface 0 (by norm_num)
  simp only [a, b, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.insertNth_zero'] at hflux
  change (∫ x in Icc lo hi, ω (Fin.cons 1 x) _) -
    (∫ x in Icc lo hi, ω (Fin.cons 0 x) _) = 0 at hflux
  rw [hupper, hlower] at hflux
  exact sub_eq_zero.mp hflux



/-- A smooth test function of integral one supported in a prescribed positive-radius ball. -/
lemma exists_contDiff_integral_one_support_ball (y : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (Fin k → ℝ) → ℝ, ContDiff ℝ 1 φ ∧
      (∀ z, φ z ≠ 0 → dist z y < ε) ∧ ∫ z, φ z = 1 := by
  let b : ContDiffBump y :=
    { rIn := ε / 2
      rOut := ε
      rIn_pos := half_pos hε
      rIn_lt_rOut := half_lt_self hε }
  refine ⟨b.normed volume, b.contDiff_normed, ?_, b.integral_normed⟩
  intro z hz
  have hzsupport : z ∈ Function.support (b.normed volume) := hz
  rw [b.support_normed_eq] at hzsupport
  exact hzsupport

/-- Restrict joint smoothness to a spatial slice of the domain. -/
lemma contDiffOn_time_slice
    (H : ℝ → (Fin k → ℝ) → (Fin k → ℝ)) (U : Set (ℝ × (Fin k → ℝ)))
    {n : ℕ∞} (hH : ContDiffOn ℝ n (fun z : ℝ × (Fin k → ℝ) => H z.1 z.2) U)
    (τ : ℝ) : ContDiffOn ℝ n (H τ) ((fun x => (τ, x)) ⁻¹' U) := by
  exact hH.comp (contDiff_prodMk_right τ).contDiffOn (fun _ hx => hx)

/-- The integer sign of a nonzero real number is one modulo two. -/
lemma int_sign_mod_two_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (SignType.sign r : ℤ) % 2 = 1 := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rw [sign_neg hneg]
    norm_num
  · rw [sign_pos hpos]
    norm_num


/-- **Homotopy invariance of the signed count.** -/
theorem signedCount_homotopy (lo hi : Fin k → ℝ) (hlh : ∀ i, lo i < hi i)
    (H : ℝ → (Fin k → ℝ) → (Fin k → ℝ)) (U : Set (ℝ × (Fin k → ℝ))) (hU : IsOpen U)
    (hsub : Icc (0 : ℝ) 1 ×ˢ Icc lo hi ⊆ U)
    (hH : ContDiffOn ℝ 2 (fun z : ℝ × (Fin k → ℝ) => H z.1 z.2) U)
    (y : Fin k → ℝ)
    (hint : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc lo hi, H τ x = y → x ∈ openBox lo hi)
    (hreg0 : ∀ x ∈ Icc lo hi, H 0 x = y → jac (H 0) x ≠ 0)
    (hreg1 : ∀ x ∈ Icc lo hi, H 1 x = y → jac (H 1) x ≠ 0) :
    (Icc lo hi ∩ H 0 ⁻¹' {y}).Finite ∧ (Icc lo hi ∩ H 1 ⁻¹' {y}).Finite ∧
      signedCount (H 0) lo hi y = signedCount (H 1) lo hi y := by
  have hτ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hτ1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hslice (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1)
      (hreg : ∀ x ∈ Icc lo hi, H τ x = y → jac (H τ) x ≠ 0) :
      (Icc lo hi ∩ H τ ⁻¹' {y}).Finite ∧
        ∃ ε > 0, ∀ φ : (Fin k → ℝ) → ℝ, Continuous φ →
          (∀ z, φ z ≠ 0 → dist z y < ε) → ∫ z, φ z = 1 →
          ∫ x in Icc lo hi, φ (H τ x) * jac (H τ) x = signedCount (H τ) lo hi y := by
    exact exists_radius_integral_eq_signedCount lo hi (H τ)
      ((fun x => (τ, x)) ⁻¹' U)
      (hU.preimage (continuous_const.prodMk continuous_id))
      (fun x hx => hsub ⟨hτ, hx⟩)
      ((contDiffOn_time_slice H U hH τ).of_le (by norm_num)) y (hint τ hτ) hreg
  obtain ⟨hfin0, ε₀, hε₀, hI0⟩ := hslice 0 hτ0 hreg0
  obtain ⟨hfin1, ε₁, hε₁, hI1⟩ := hslice 1 hτ1 hreg1
  obtain ⟨δ, hδ, hnear⟩ := compact_fiber_neighborhood_contains_small_preimages
    (isCompact_Icc.prod isCompact_Icc) (hH.continuousOn.mono hsub)
    (isOpen_univ.prod (isOpen_openBox lo hi))
    (fun z hz => ⟨mem_univ z.1, hint z.1 hz.1.1 z.2 hz.1.2 hz.2⟩)
  obtain ⟨φ, hφ, hφsupport, hφint⟩ :=
    exists_contDiff_integral_one_support_ball y (lt_min (lt_min hε₀ hε₁) hδ)
  have hsupport0 : ∀ z, φ z ≠ 0 → dist z y < ε₀ := fun z hz =>
    (hφsupport z hz).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsupport1 : ∀ z, φ z ≠ 0 → dist z y < ε₁ := fun z hz =>
    (hφsupport z hz).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hside : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc lo hi,
      x ∉ openBox lo hi → φ (H τ x) = 0 := by
    intro τ hτ x hx hboundary
    by_contra hn
    exact hboundary (hnear (τ, x) ⟨hτ, hx⟩
      ((hφsupport (H τ x) hn).trans_le (min_le_right _ _))).2
  refine ⟨hfin0, hfin1, ?_⟩
  apply Int.cast_injective (α := ℝ)
  calc
    (signedCount (H 0) lo hi y : ℝ) =
        ∫ x in Icc lo hi, φ (H 0 x) * jac (H 0) x :=
      (hI0 φ hφ.continuous hsupport0 hφint).symm
    _ = ∫ x in Icc lo hi, φ (H 1 x) * jac (H 1) x :=
      (integral_homotopy_eq lo hi hlh H U hU hsub hH φ hφ hside).symm
    _ = signedCount (H 1) lo hi y := hI1 φ hφ.continuous hsupport1 hφint

/-- A finite signed count equal to `1` with every root regular forces an odd number of roots. -/
theorem odd_ncard_of_signedCount_eq_one (f : (Fin k → ℝ) → (Fin k → ℝ)) (lo hi y : Fin k → ℝ)
    (hfin : (Icc lo hi ∩ f ⁻¹' {y}).Finite)
    (hreg : ∀ x ∈ Icc lo hi, f x = y → jac f x ≠ 0)
    (h1 : signedCount f lo hi y = 1) :
    Odd (Icc lo hi ∩ f ⁻¹' {y}).ncard := by
  classical
  have hsum : (∑ x ∈ hfin.toFinset, (SignType.sign (jac f x) : ℤ)) = 1 := by
    simpa only [signedCount, finsum_mem_eq_finite_toFinset_sum _ hfin] using h1
  have hsign : ∀ x ∈ hfin.toFinset, (SignType.sign (jac f x) : ℤ) % 2 = 1 := by
    intro x hx
    have hxroot := hfin.mem_toFinset.mp hx
    exact int_sign_mod_two_of_ne_zero (hreg x hxroot.1 hxroot.2)
  have hmod : (hfin.toFinset.card : ℤ) % 2 = 1 := by
    calc
      (hfin.toFinset.card : ℤ) % 2 = (∑ x ∈ hfin.toFinset, (1 : ℤ)) % 2 := by simp
      _ = (∑ x ∈ hfin.toFinset, (SignType.sign (jac f x) : ℤ) % 2) % 2 := by
        rw [Finset.sum_congr rfl (fun x hx => (hsign x hx).symm)]
      _ = (∑ x ∈ hfin.toFinset, (SignType.sign (jac f x) : ℤ)) % 2 :=
        (Finset.sum_int_mod _ _ _).symm
      _ = 1 := by rw [hsum]; norm_num
  rw [Set.ncard_eq_toFinset_card _ hfin, Nat.odd_iff]
  omega


/-! ### Fibre counts over regular values -/

/-- Compact inverse images in the ambient space give a proper map between the subspaces. -/
lemma proper_restrict_of_compact_preimages
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [FirstCountableTopology Y]
    {f : X → Y} {s : Set X} {T : Set Y}
    (hf : ContinuousOn f s) (hmaps : MapsTo f s T)
    (hproper : ∀ Q ⊆ T, IsCompact Q → IsCompact (s ∩ f ⁻¹' Q)) :
    IsProperMap (hmaps.restrict f s T) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf.mapsToRestrict hmaps, ?_⟩
  intro Q hQ
  rw [Subtype.isCompact_iff]
  have hQ' : IsCompact ((Subtype.val : T → Y) '' Q) :=
    hQ.image continuous_subtype_val
  have hQT : (Subtype.val : T → Y) '' Q ⊆ T := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  convert hproper _ hQT hQ' using 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, ⟨hmaps.restrict f s T z, hz, rfl⟩⟩
  · rintro ⟨hx, z, hz, hzx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change hmaps.restrict f s T ⟨x, hx⟩ ∈ Q
    have he : hmaps.restrict f s T ⟨x, hx⟩ = z := Subtype.ext hzx.symm
    rwa [he]

/-- Forgetting the domain subtype identifies restricted fibers with ambient fibers. -/
lemma image_fiber_restrict {X Y : Type*} {f : X → Y} {s : Set X} {T : Set Y}
    (hmaps : MapsTo f s T) (y : T) :
    (Subtype.val : s → X) '' ((hmaps.restrict f s T) ⁻¹' {y}) =
      s ∩ f ⁻¹' {y.val} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, congrArg Subtype.val hz⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy, rfl⟩

/-- The cardinality of the fiber is continuous at every evenly covered point. -/
lemma continuousAt_ncard_fiber_of_evenlyCovered
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {y : Y} (h : IsEvenlyCovered f y (f ⁻¹' {y})) :
    ContinuousAt (fun z => (f ⁻¹' {z}).ncard) y := by
  obtain ⟨hdisc, U, hyU, hU, hfU, H, hH⟩ := h
  apply Filter.EventuallyEq.continuousAt (y := (f ⁻¹' {y}).ncard)
  filter_upwards [hU.mem_nhds hyU] with z hz
  have hz' : IsEvenlyCovered f z (f ⁻¹' {y}) :=
    ⟨hdisc, U, hz, hU, hfU, H, hH⟩
  exact (Set.ncard_congr' hz'.fiberHomeomorph.toEquiv).symm

/-- A proper map with local inverse charts over a set has finite fibers there. -/
lemma finite_fiber_of_proper_local_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {R : Set Y} (hp : IsProperMap f)
    (hl : IsLocalHomeomorphOn f (f ⁻¹' R)) {y : Y} (hy : y ∈ R) :
    (f ⁻¹' {y}).Finite := by
  apply (hp.isCompact_preimage isCompact_singleton).finite
  apply IsDiscrete.of_openPartialHomeomorph f subset_rfl
  intro x hx
  have hxy : f x = y := hx
  obtain ⟨e, he, hfe⟩ := hl x (by change f x ∈ R; rw [hxy]; exact hy)
  exact ⟨e, he, hfe.symm⟩

/-- The inverse function theorem gives local charts at points with nonzero Jacobian. -/
lemma isLocalHomeomorphOn_of_jac_ne_zero {m : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {s : Set (Fin m → ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) :
    IsLocalHomeomorphOn f {x | x ∈ s ∧ jac f x ≠ 0} := by
  intro x hx
  have hfx : ContDiffAt ℝ 1 f x := hf.contDiffAt (hs.mem_nhds hx.1)
  have hdet : (fderiv ℝ f x).det ≠ 0 := hx.2
  let e := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hdet
  have hder : HasFDerivAt f (e : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x := by
    dsimp only [e]
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hfx.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hfx.toOpenPartialHomeomorph f hder one_ne_zero,
    hfx.mem_toOpenPartialHomeomorph_source hder one_ne_zero, rfl⟩

/-- Restricting both sides to open sets preserves local inverse charts. -/
lemma isLocalHomeomorphOn_restrict
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s A : Set X} {T : Set Y}
    (hs : IsOpen s) (hT : IsOpen T) (hf : ContinuousOn f s)
    (hmaps : MapsTo f s T) (hl : IsLocalHomeomorphOn f A) :
    IsLocalHomeomorphOn (hmaps.restrict f s T) (Subtype.val ⁻¹' A) := by
  have hi : IsLocalHomeomorph (Subtype.val : s → X) :=
    hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hc : IsLocalHomeomorphOn (f ∘ (Subtype.val : s → X)) (Subtype.val ⁻¹' A) :=
    hl.comp hi.isLocalHomeomorphOn (fun _ hx => hx)
  change IsLocalHomeomorphOn ((Subtype.val : T → Y) ∘ hmaps.restrict f s T)
    (Subtype.val ⁻¹' A) at hc
  exact hc.of_comp_left hT.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    (fun _ _ => (hf.mapsToRestrict hmaps).continuousAt)


theorem finite_and_ncard_eq_of_mem_connectedComponentIn {m : ℕ}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (s T : Set (Fin m → ℝ)) (hs : IsOpen s) (hT : IsOpen T)
    (hf : ContDiffOn ℝ 1 f s) (hmaps : MapsTo f s T)
    (hproper : ∀ Q ⊆ T, IsCompact Q → IsCompact (s ∩ f ⁻¹' Q))
    {y y' : Fin m → ℝ} (hy : y ∈ T \ f '' {x | x ∈ s ∧ jac f x = 0})
    (hy' : y' ∈ connectedComponentIn (T \ f '' {x | x ∈ s ∧ jac f x = 0}) y) :
    (s ∩ f ⁻¹' {y}).Finite ∧ (s ∩ f ⁻¹' {y}).ncard = (s ∩ f ⁻¹' {y'}).ncard := by
  classical
  let R := T \ f '' {x | x ∈ s ∧ jac f x = 0}
  let g : s → T := hmaps.restrict f s T
  let R' : Set T := Subtype.val ⁻¹' R
  have hp : IsProperMap g :=
    proper_restrict_of_compact_preimages hf.continuousOn hmaps hproper
  have hl : IsLocalHomeomorphOn g (g ⁻¹' R') := by
    apply (isLocalHomeomorphOn_restrict hs hT hf.continuousOn hmaps
      (isLocalHomeomorphOn_of_jac_ne_zero hs hf)).mono
    intro x hx
    refine ⟨x.property, ?_⟩
    intro hzero
    exact hx.2 ⟨x, ⟨x.property, hzero⟩, rfl⟩
  have hfin : ∀ z ∈ R', (g ⁻¹' {z}).Finite := fun z hz =>
    finite_fiber_of_proper_local_homeomorph hp hl hz
  have hcover : IsCoveringMapOn g R' :=
    hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfin hl
  have hcount : ContinuousOn (fun z => (g ⁻¹' {z}).ncard) R' :=
    continuousOn_of_forall_continuousAt fun z hz =>
      continuousAt_ncard_fiber_of_evenlyCovered (hcover z hz)
  have hcard (z : T) : (g ⁻¹' {z}).ncard = (s ∩ f ⁻¹' {z.val}).ncard := by
    rw [← image_fiber_restrict hmaps z]
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  refine ⟨?_, ?_⟩
  · rw [← image_fiber_restrict hmaps ⟨y, hy.1⟩]
    exact (hfin ⟨y, hy.1⟩ hy).image Subtype.val
  · let C := connectedComponentIn R y
    have hCR : C ⊆ R := connectedComponentIn_subset R y
    let j : C → T := fun z => ⟨z.val, (hCR z.property).1⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hjR : ∀ z, j z ∈ R' := fun z => hCR z.property
    have hcc : Continuous (fun z : C => (g ⁻¹' {j z}).ncard) :=
      hcount.comp_continuous hj hjR
    have hC : PreconnectedSpace C :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have hyC : y ∈ C := mem_connectedComponentIn hy
    have heq := hC.constant hcc (x := ⟨y, hyC⟩) (y := ⟨y', hy'⟩)
    exact (hcard (j ⟨y, hyC⟩)).symm.trans (heq.trans (hcard (j ⟨y', hy'⟩)))

end Leanist.Degree
