import Mathlib
import FixedPoints.Cards.GC4.retained_points_lipschitz_graph

/-!
# Points retained near a point where the derivative is diagonal with a spectral gap

Let `f : ℝⁿ → ℝⁿ` have strict derivative `A` at `x₀`, and suppose that in the coordinates given by a
continuous linear equivalence `B` the map `A` is diagonal with entries `lam i`. Split the indices into
a set `I` on which `|lam i| ≥ b` and its complement on which `|lam i| ≤ a`, with `b > 1` and `b > a`.
Then `x₀` has an open neighbourhood `W` such that, for every set `X`, the points of `X ∩ W` all of
whose iterates stay in `W` form a set whose Hausdorff dimension is at most that of the image of
`X ∩ W` under the projection to the coordinates outside `I`.

The proof applies the cone lemma `GC4.retained_points_lipschitz_graph` in the coordinates `B`.
-/

open Set

namespace FixedPoints.Helpers.N4Retained
open scoped NNReal

/-- Split the contracting and expanding coordinates, including empty factors. -/
def splitCoords {n : ℕ} (I : Finset (Fin n)) :
    (Fin n → ℝ) ≃ ({i : Fin n // i ∉ I} → ℝ) × ({i : Fin n // i ∈ I} → ℝ) where
  toFun u := (fun i => u i.1, fun i => u i.1)
  invFun v i := if h : i ∈ I then v.2 ⟨i, h⟩ else v.1 ⟨i, h⟩
  left_inv u := by
    funext i
    dsimp
    split_ifs <;> rfl
  right_inv v := by
    apply Prod.ext <;> funext i <;> simp [i.property]

lemma splitCoords_sub {n : ℕ} (I : Finset (Fin n)) (u v : Fin n → ℝ) :
    splitCoords I (u - v) = splitCoords I u - splitCoords I v := rfl

lemma norm_splitCoords {n : ℕ} (I : Finset (Fin n)) (u : Fin n → ℝ) :
    ‖splitCoords I u‖ = ‖u‖ := by
  apply le_antisymm
  · rw [Prod.norm_def]
    apply max_le
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => norm_le_pi_norm u i.1
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => norm_le_pi_norm u i.1
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    by_cases hi : i ∈ I
    · exact (norm_le_pi_norm (splitCoords I u).2 ⟨i, hi⟩).trans (norm_snd_le _)
    · exact (norm_le_pi_norm (splitCoords I u).1 ⟨i, hi⟩).trans (norm_fst_le _)

lemma norm_le_split_sum {n : ℕ} (I : Finset (Fin n)) (u : Fin n → ℝ) :
    ‖u‖ ≤ ‖(splitCoords I u).1‖ + ‖(splitCoords I u).2‖ := by
  rw [← norm_splitCoords I u, Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

/-- A lower Lipschitz bound on a set bounds its dimension by that of its image. -/
lemma dimH_le_image_of_norm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (π : E → F) (T : Set E) (K : ℝ≥0)
    (h : ∀ p ∈ T, ∀ q ∈ T, ‖p - q‖ ≤ K * ‖π p - π q‖) :
    dimH T ≤ dimH (π '' T) := by
  let πT : T → F := fun p => π p.1
  have hanti : AntilipschitzWith K πT := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro p q
    simpa only [Subtype.dist_eq, dist_eq_norm] using h p.1 p.2 q.1 q.2
  have himage : πT '' (Set.univ : Set T) = π '' T := by
    ext y
    constructor
    · rintro ⟨p, _, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, Set.mem_univ _, rfl⟩
  have hdim : dimH (Set.univ : Set T) = dimH T := by
    have heq : (Subtype.val : T → E) '' Set.univ = T := by
      ext p
      simp
    simpa only [heq] using
      (isometry_subtype_coe (s := T)).dimH_image (Set.univ : Set T) |>.symm
  simpa only [himage, hdim] using hanti.le_dimH_image Set.univ


lemma diagonal_bounds {n : ℕ} (I : Finset (Fin n)) (lam u : Fin n → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hI : ∀ i ∈ I, b ≤ |lam i|) (hI' : ∀ i, i ∉ I → |lam i| ≤ a) :
    ‖(splitCoords I (fun i => lam i * u i)).1‖ ≤ a * ‖(splitCoords I u).1‖ ∧
    b * ‖(splitCoords I u).2‖ ≤ ‖(splitCoords I (fun i => lam i * u i)).2‖ := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg ha (norm_nonneg _))).2
    intro i
    change ‖lam i.1 * u i.1‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hI' i.1 i.2) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (splitCoords I u).1 i) ha)
  · have h : ‖b • (splitCoords I u).2‖ ≤
        ‖(splitCoords I (fun i => lam i * u i)).2‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      change ‖b * u i.1‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb]
      calc
        b * ‖u i.1‖ ≤ |lam i.1| * ‖u i.1‖ :=
          mul_le_mul_of_nonneg_right (hI i.1 i.2) (norm_nonneg _)
        _ = ‖lam i.1 * u i.1‖ := by simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ _ := norm_le_pi_norm (splitCoords I (fun i => lam i * u i)).2 i
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] using h

lemma cone_estimates {n : ℕ} (I : Finset (Fin n)) (lam : Fin n → ℝ)
    (a b ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hI : ∀ i ∈ I, b ≤ |lam i|) (hI' : ∀ i, i ∉ I → |lam i| ≤ a)
    (u v gu gv : Fin n → ℝ)
    (herr : ‖gu - gv - (fun i => lam i * (u - v) i)‖ ≤ ε * ‖u - v‖) :
    b * ‖(splitCoords I u).2 - (splitCoords I v).2‖ -
        ε * (‖(splitCoords I u).1 - (splitCoords I v).1‖ +
          ‖(splitCoords I u).2 - (splitCoords I v).2‖) ≤
      ‖(splitCoords I gu).2 - (splitCoords I gv).2‖ ∧
    ‖(splitCoords I gu).1 - (splitCoords I gv).1‖ ≤
      a * ‖(splitCoords I u).1 - (splitCoords I v).1‖ +
        ε * (‖(splitCoords I u).1 - (splitCoords I v).1‖ +
          ‖(splitCoords I u).2 - (splitCoords I v).2‖) := by
  let d : Fin n → ℝ := fun i => lam i * (u - v) i
  let R := ε * (‖(splitCoords I u).1 - (splitCoords I v).1‖ +
    ‖(splitCoords I u).2 - (splitCoords I v).2‖)
  have herr' : ‖gu - gv - d‖ ≤ R := by
    apply herr.trans
    exact mul_le_mul_of_nonneg_left (norm_le_split_sum I (u - v)) hε
  have he₁ : ‖((splitCoords I gu).1 - (splitCoords I gv).1) -
      (splitCoords I d).1‖ ≤ R := by
    exact (norm_fst_le (splitCoords I (gu - gv - d))).trans
      ((norm_splitCoords I _).le.trans herr')
  have he₂ : ‖((splitCoords I gu).2 - (splitCoords I gv).2) -
      (splitCoords I d).2‖ ≤ R := by
    exact (norm_snd_le (splitCoords I (gu - gv - d))).trans
      ((norm_splitCoords I _).le.trans herr')
  obtain ⟨hd₁, hd₂⟩ := diagonal_bounds I lam (u - v) a b ha hb hI hI'
  change ‖(splitCoords I d).1‖ ≤ a * ‖(splitCoords I u).1 - (splitCoords I v).1‖ at hd₁
  change b * ‖(splitCoords I u).2 - (splitCoords I v).2‖ ≤ ‖(splitCoords I d).2‖ at hd₂
  constructor
  · have h := norm_sub_norm_le (splitCoords I d).2
      ((splitCoords I gu).2 - (splitCoords I gv).2)
    rw [norm_sub_rev (splitCoords I d).2
      ((splitCoords I gu).2 - (splitCoords I gv).2)] at h
    change _ - R ≤ _
    linarith
  · have h := norm_sub_norm_le ((splitCoords I gu).1 - (splitCoords I gv).1)
      (splitCoords I d).1
    change _ ≤ _ + R
    linarith


/-- Apply the cone lemma to the coordinate splitting. -/
lemma retained_coordinate_norm {n : ℕ} (I : Finset (Fin n)) (lam : Fin n → ℝ)
    (g : (Fin n → ℝ) → (Fin n → ℝ)) (U : Set (Fin n → ℝ))
    (hU : Bornology.IsBounded U) (a b ε : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hε : 0 ≤ ε)
    (hgap : 1 < b - 2 * ε) (hgap' : a + 2 * ε ≤ b - 2 * ε)
    (hI : ∀ i ∈ I, b ≤ |lam i|) (hI' : ∀ i, i ∉ I → |lam i| ≤ a)
    (herr : ∀ u ∈ U, ∀ v ∈ U,
      ‖g u - g v - (fun i => lam i * (u - v) i)‖ ≤ ε * ‖u - v‖)
    (p q : Fin n → ℝ) (hp : p ∈ U) (hq : q ∈ U)
    (hp' : ∀ k : ℕ, g^[k] p ∈ U) (hq' : ∀ k : ℕ, g^[k] q ∈ U) :
    ‖p - q‖ ≤ ‖(splitCoords I p).1 - (splitCoords I q).1‖ := by
  let S := splitCoords I
  let F := fun z => S (g (S.symm z))
  have hbounded : Bornology.IsBounded (S '' U) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hU
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (norm_splitCoords I u).le.trans (hC u hu)
  have hstep : ∀ x ∈ S '' U, ∀ y ∈ S '' U,
      b * ‖x.2 - y.2‖ - ε * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) ≤
        ‖(F x).2 - (F y).2‖ ∧
      ‖(F x).1 - (F y).1‖ ≤ a * ‖x.1 - y.1‖ + ε * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simpa only [F, Equiv.symm_apply_apply] using
      cone_estimates I lam a b ε ha hb.le hε hI hI' u v (g u) (g v) (herr u hu v hv)
  have hsem : Function.Semiconj S g F := by
    intro u
    simp only [F, Equiv.symm_apply_apply]
  have horbit : ∀ u, (∀ k : ℕ, g^[k] u ∈ U) → ∀ k : ℕ, F^[k] (S u) ∈ S '' U := by
    intro u hu k
    rw [← hsem.iterate_right k u]
    exact mem_image_of_mem S (hu k)
  have hcone := GC4.retained_points_lipschitz_graph
    ({i : Fin n // i ∉ I} → ℝ) ({i : Fin n // i ∈ I} → ℝ)
    (S '' U) F a b ε hbounded ha hb hε hgap hgap' hstep
    (S p) (S q) (mem_image_of_mem S hp) (mem_image_of_mem S hq)
    (horbit p hp') (horbit q hq')
  calc
    ‖p - q‖ = ‖S p - S q‖ := (norm_splitCoords I (p - q)).symm
    _ ≤ ‖(S p).1 - (S q).1‖ := by
      rw [Prod.norm_def]
      exact max_le le_rfl hcone
/-- See the module docstring. `W` does not depend on `X`. -/
theorem exists_open_retained_dimH_le {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (hf : HasStrictFDerivAt f A x₀)
    (B : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (lam : Fin n → ℝ)
    (hdiag : ∀ (z : Fin n → ℝ) (i : Fin n), B (A z) i = lam i * B z i)
    (I : Finset (Fin n)) (a b : ℝ) (ha : 0 ≤ a) (hb : 1 < b) (hab : a < b)
    (hI : ∀ i ∈ I, b ≤ |lam i|) (hI' : ∀ i, i ∉ I → |lam i| ≤ a) :
    ∃ W : Set (Fin n → ℝ), IsOpen W ∧ x₀ ∈ W ∧
      ∀ X : Set (Fin n → ℝ),
        dimH {p | p ∈ W ∧ p ∈ X ∧ ∀ k : ℕ, f^[k] p ∈ W} ≤
          dimH ((fun (p : Fin n → ℝ) (i : {i : Fin n // i ∉ I}) => B p i.1) '' (X ∩ W)) := by
  classical
  let ε : ℝ := min ((b - 1) / 4) ((b - a) / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ (b - 1) / 4 := min_le_left _ _
  have hε₂ : ε ≤ (b - a) / 4 := min_le_right _ _
  have hgap : 1 < b - 2 * ε := by linarith
  have hgap' : a + 2 * ε ≤ b - 2 * ε := by linarith
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun u => B (f (B.symm u))
  let D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
      (A.comp (B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
  have hg : HasStrictFDerivAt g D (B x₀) := by
    have hf' : HasStrictFDerivAt f A (B.symm (B x₀)) := by
      simpa only [B.symm_apply_apply] using hf
    exact B.hasStrictFDerivAt.comp (B x₀) (hf'.comp (B x₀) B.symm.hasStrictFDerivAt)
  have hD : ∀ z : Fin n → ℝ, D z = fun i => lam i * z i := by
    intro z
    funext i
    change B (A (B.symm z)) i = lam i * z i
    rw [hdiag, B.apply_symm_apply]
  obtain ⟨s, hs, happ⟩ := hg.approximates_deriv_on_nhds
    (c := (⟨ε, hε.le⟩ : ℝ≥0)) (Or.inr (NNReal.coe_pos.mp hε))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let U : Set (Fin n → ℝ) := Metric.ball (B x₀) r
  let W : Set (Fin n → ℝ) := B ⁻¹' U
  have herr : ∀ u ∈ U, ∀ v ∈ U,
      ‖g u - g v - (fun i => lam i * (u - v) i)‖ ≤ ε * ‖u - v‖ := by
    intro u hu v hv
    have h := happ u (hrs hu) v (hrs hv)
    change ‖g u - g v - D (u - v)‖ ≤ ε * ‖u - v‖ at h
    rw [hD] at h
    exact h
  have hsem : Function.Semiconj B f g := by
    intro p
    simp only [g, B.symm_apply_apply]
  have horbit : ∀ p, (∀ k : ℕ, f^[k] p ∈ W) → ∀ k : ℕ, g^[k] (B p) ∈ U := by
    intro p hp k
    rw [← hsem.iterate_right k p]
    exact hp k
  refine ⟨W, B.continuous.isOpen_preimage U Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro X
  let T : Set (Fin n → ℝ) := {p | p ∈ W ∧ p ∈ X ∧ ∀ k : ℕ, f^[k] p ∈ W}
  let π : (Fin n → ℝ) → ({i : Fin n // i ∉ I} → ℝ) := fun p => (splitCoords I (B p)).1
  let K : ℝ≥0 := ‖(B.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖₊
  have hbound : ∀ p ∈ T, ∀ q ∈ T, ‖p - q‖ ≤ K * ‖π p - π q‖ := by
    intro p hp q hq
    have hcoord := retained_coordinate_norm I lam g U Metric.isBounded_ball a b ε
      ha (lt_trans zero_lt_one hb) hε.le hgap hgap' hI hI' herr
      (B p) (B q) hp.1 hq.1 (horbit p hp.2.2) (horbit q hq.2.2)
    calc
      ‖p - q‖ ≤ K * ‖B p - B q‖ := by
        simpa only [dist_eq_norm] using B.antilipschitzWith.le_mul_dist p q
      _ ≤ K * ‖π p - π q‖ := mul_le_mul_of_nonneg_left hcoord K.coe_nonneg
  change dimH T ≤ dimH (π '' (X ∩ W))
  exact (dimH_le_image_of_norm_le π T K hbound).trans
    (dimH_mono (Set.image_mono (fun p hp => ⟨hp.2.1, hp.1⟩)))

end FixedPoints.Helpers.N4Retained
