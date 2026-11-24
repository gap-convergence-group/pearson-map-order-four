import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.FPC.centered_isotropy_equal_length_fixed_points
import FixedPoints.Cards.CFP.complex_criterion_centered_planar_isotropy
import FixedPoints.Cards.Normal.every_fixed_point_has_the_normal
import FixedPoints.Cards.SignedExistence.existence_of_a_fixed_point_with
open Matrix
open scoped BigOperators
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.structural_description_rank_two_fixed_points

open scoped MatrixOrder

lemma equal_gram_factor {p r : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hpsd : R.PosSemidef) (hr : R.rank = r) (hd : ∀ i, R i i = 1) :
    ∃ X : Matrix (Fin p) (Fin r) ℝ, R = X * Xᵀ ∧ X.rank = r ∧
      ∀ i, ∑ j, X i j ^ 2 = 1 := by
  classical
  let A := CFC.sqrt R
  have hA : Aᵀ = A := by
    simpa using (CFC.sqrt_nonneg R).posSemidef.isHermitian.eq
  have hAA : Aᵀ * A = R := by
    rw [hA]
    exact CFC.sqrt_mul_sqrt_self R hpsd.nonneg
  have hArank : A.rank = r := by
    rw [← Matrix.rank_transpose_mul_self A, hAA, hr]
  let V := LinearMap.range A.toEuclideanLin
  have hdim : Module.finrank ℝ V = r := by
    rw [← hArank]
    exact (A.rank_eq_finrank_range_toLin (PiLp.basisFun 2 ℝ (Fin p))
      (PiLp.basisFun 2 ℝ (Fin p))).symm
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let y (i : Fin p) : V := ⟨A.toEuclideanLin (EuclideanSpace.single i 1),
    ⟨EuclideanSpace.single i 1, rfl⟩⟩
  have hy (i j : Fin p) : (y i).val j = A j i := by
    change (A *ᵥ Pi.single i 1) j = A j i
    simp [Matrix.mulVec_single]
  let X : Matrix (Fin p) (Fin r) ℝ := fun i j => b.repr (y i) j
  have hX : R = X * Xᵀ := by
    ext i j
    have he := b.repr.inner_map_map (y j) (y i)
    simp only [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] at he
    change (∑ k, X i k * X j k) = (∑ k, (y i).val k * (y j).val k) at he
    simp_rw [hy] at he
    rw [← hAA]
    change (∑ k, A k i * A k j) = ∑ k, X i k * X j k
    exact he.symm
  refine ⟨X, hX, ?_, ?_⟩
  · simpa only [hX, Matrix.rank_self_mul_transpose] using hr
  · intro i
    have hi := congrFun (congrFun hX i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two, hd i] using hi.symm

lemma equal_unit_angles {p : ℕ} (X : Matrix (Fin p) (Fin 2) ℝ)
    (hrows : ∀ i, ∑ j, X i j ^ 2 = 1) :
    ∃ θ : Fin p → ℝ, ∀ i, X i = ![Real.cos (θ i), Real.sin (θ i)] := by
  let z (i : Fin p) : ℂ := ⟨X i 0, X i 1⟩
  have hn (i : Fin p) : ‖z i‖ = 1 := by
    rw [Complex.norm_def]
    have hi := hrows i
    simp only [Fin.sum_univ_two] at hi
    have hz : Complex.normSq (z i) = 1 := by
      simpa [Complex.normSq_apply, z, pow_two] using hi
    rw [hz, Real.sqrt_one]
  refine ⟨fun i => Complex.arg (z i), ?_⟩
  intro i
  have hz : z i ≠ 0 := by
    intro h
    simpa [h] using hn i
  have hc := Complex.cos_arg hz
  have hs := Complex.sin_arg (z i)
  rw [hn i, div_one] at hc hs
  ext j
  fin_cases j
  · exact hc.symm
  · exact hs.symm

lemma equal_lambda_pos_iff {p : ℕ} (hp : 0 < p) (s : ℝ) (hs : 0 ≤ s) :
    0 < (1 / 2 : ℝ) * ((p : ℝ) - (1 / (p : ℝ)) * s ^ 2) ↔ s < p := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hpn : (p : ℝ) ≠ 0 := hpr.ne'
  have hid : (p : ℝ) * ((p : ℝ) - (1 / (p : ℝ)) * s ^ 2) =
      (p : ℝ) ^ 2 - s ^ 2 := by field_simp
  constructor
  · intro h
    have hprod := mul_pos hpr (show 0 < (p : ℝ) - (1 / (p : ℝ)) * s ^ 2 by linarith)
    rw [hid] at hprod
    nlinarith
  · intro h
    have hh : 0 < (p : ℝ) ^ 2 - s ^ 2 := by nlinarith
    rw [← hid] at hh
    have := (mul_pos_iff_of_pos_left hpr).mp hh
    linarith

lemma equal_part (p : ℕ) (hp : 3 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ) :
    (R ∈ FixedPointSet p ∧ (∀ i, 0 < rowLen R i) ∧
      R.rank = 2 ∧ EqualRowLengths R) ↔
    ∃ (θ : Fin p → ℝ) (z : Fin p → ℂ) (x : Matrix (Fin p) (Fin 2) ℝ),
      (∀ j, z j = Complex.exp (Complex.I * (θ j : ℂ))) ∧
      (∀ j, x j = ![Real.cos (θ j), Real.sin (θ j)]) ∧
      (∑ j, z j ^ 2) - (1 / (p : ℂ)) * (∑ j, z j) ^ 2 = 0 ∧
      ‖∑ j, z j‖ < (p : ℝ) ∧
      ∀ i j, R i j = x i ⬝ᵥ x j := by
  classical
  constructor
  · rintro ⟨hR, _, hr, heq⟩
    obtain ⟨X, hX, hXr, hrows⟩ := equal_gram_factor R hR.1.1 hr hR.1.2.1
    obtain ⟨θ, hθ⟩ := equal_unit_angles X hrows
    let z : Fin p → ℂ := fun i => Complex.exp (Complex.I * (θ i : ℂ))
    let M := Xᵀ * H p * X
    let F : ℂ := (∑ j, z j ^ 2) - (1 / (p : ℂ)) * (∑ j, z j) ^ 2
    obtain ⟨lam, hlam, hM⟩ :=
      ((FPC.centered_isotropy_equal_length_fixed_points p 2 (by omega) (by omega)
        X R hrows hX).2.2 hXr).mp ⟨hR, heq⟩
    obtain ⟨hre, him, hiff⟩ := CFP.complex_criterion_centered_planar_isotropy
      p (by omega) θ z (fun _ => rfl) X hθ M rfl F rfl
    have hF : F = 0 := by
      apply Complex.ext
      · simpa [M, hM] using hre
      · simpa [M, hM] using him
    have hscalar := hiff.mp hF
    have hlameq : lam = (1 / 2 : ℝ) * ((p : ℝ) - (1 / (p : ℝ)) * ‖∑ j, z j‖ ^ 2) := by
      have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hscalar
      simpa [M, hM] using he
    refine ⟨θ, z, X, fun _ => rfl, hθ, hF, ?_, ?_⟩
    · apply (equal_lambda_pos_iff (by omega) _ (norm_nonneg _)).mp
      rwa [← hlameq]
    · intro i j
      exact congrFun (congrFun hX i) j
  · rintro ⟨θ, z, X, hz, hθ, hF, hnorm, hRX⟩
    have hX : R = X * Xᵀ := by ext i j; exact hRX i j
    have hrows : ∀ i, ∑ j, X i j ^ 2 = 1 := by
      intro i
      rw [hθ i]
      simp [Fin.sum_univ_two]
    let lam := (1 / 2 : ℝ) * ((p : ℝ) - (1 / (p : ℝ)) * ‖∑ j, z j‖ ^ 2)
    have hlam : 0 < lam :=
      (equal_lambda_pos_iff (by omega) _ (norm_nonneg _)).mpr hnorm
    have hM : Xᵀ * H p * X = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      (CFP.complex_criterion_centered_planar_isotropy p (by omega) θ z hz X hθ
        _ rfl _ rfl).2.2.mp hF
    obtain ⟨_, hdom, hpos, hpear, hr, hsq⟩ :=
      (FPC.centered_isotropy_equal_length_fixed_points p 2 (by omega) (by omega)
        X R hrows hX).1 lam hlam hM
    have hfixed : R ∈ FixedPointSet p :=
      ⟨hdom, FixedPoints.Proofs.FPC.centered_isotropy_equal_length_fixed_points.pearson_equation
        R hpos hpear⟩
    refine ⟨hfixed, hpos, hr, ?_⟩
    intro i j
    have hi := hsq i
    have hj := hsq j
    have hpi := hpos i
    have hpj := hpos j
    nlinarith

lemma root_scalar_unique (α β γ k : ℝ)
    (ha : 0 < α) (hb : 0 < β) (hd : γ ^ 2 < α * β)
    (hk : k = Real.sqrt (α * β - γ ^ 2)) (hg : γ ≠ 0) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧
      |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) := by
  have hk0 : 0 ≤ k := by rw [hk]; exact Real.sqrt_nonneg _
  have hk2 : k ^ 2 = α * β - γ ^ 2 := by
    rw [hk, Real.sq_sqrt (by linarith : 0 ≤ α * β - γ ^ 2)]
  have hsum : 0 < α + β := add_pos ha hb
  have hksum : k < α + β := by nlinarith [sq_nonneg (α - β), sq_nonneg γ]
  have hg0 : 0 < |γ| := abs_pos.mpr hg
  have hgsum : |γ| < (α + β) / 2 := by
    nlinarith [sq_abs γ, sq_nonneg (α - β)]
  let f : ℝ → ℝ := fun q => q / (1 + q ^ 2) *
    (α + β - k * Real.sqrt (1 - q ^ 2))
  have hfc : Continuous f := by
    dsimp [f]
    fun_prop (disch := intro q; positivity)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = (α + β) / 2 := by norm_num [f]; ring
  have hmono : StrictMonoOn f (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have hdenx : 0 < 1 + x ^ 2 := by positivity
    have hdeny : 0 < 1 + y ^ 2 := by positivity
    have hprod : x * y < 1 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2)]
    have hrat : x / (1 + x ^ 2) < y / (1 + y ^ 2) := by
      apply (div_lt_div_iff₀ hdenx hdeny).mpr
      nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hprod)]
    have hsx : Real.sqrt (1 - x ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
    have hpx : 0 < α + β - k * Real.sqrt (1 - x ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hsx hk0]
    have hsxy : Real.sqrt (1 - y ^ 2) ≤ Real.sqrt (1 - x ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hx.1, hy.1])
    have hpxy : α + β - k * Real.sqrt (1 - x ^ 2) ≤
        α + β - k * Real.sqrt (1 - y ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hsxy hk0]
    dsimp [f]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hrat hpx)
      (mul_le_mul_of_nonneg_left hpxy (div_nonneg hy.1 hdeny.le))
  obtain ⟨q, hq, hqeq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    hfc.continuousOn (show |γ| ∈ Set.Ioo (f 0) (f 1) by rw [hf0, hf1]; exact ⟨hg0, hgsum⟩)
  refine ⟨q, ⟨hq.1, hq.2, hqeq.symm⟩, ?_⟩
  intro y hy
  exact hmono.injOn ⟨hy.1.le, hy.2.1.le⟩ ⟨hq.1.le, hq.2.le⟩
    (hy.2.2.symm.trans hqeq.symm)


lemma root_sign_sum_sq_le {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (hσ : ∀ i ∈ s, σ i = 1 ∨ σ i = -1) :
    ((∑ i ∈ s, σ i : ℤ) : ℝ) ^ 2 ≤ (s.card : ℝ) ^ 2 := by
  have hlo : -(s.card : ℤ) ≤ ∑ i ∈ s, σ i := by
    calc
      -(s.card : ℤ) = ∑ _i ∈ s, (-1 : ℤ) := by simp
      _ ≤ ∑ i ∈ s, σ i := Finset.sum_le_sum fun i hi => by
        rcases hσ i hi with h | h <;> omega
  have hhi : (∑ i ∈ s, σ i) ≤ (s.card : ℤ) := by
    calc
      (∑ i ∈ s, σ i) ≤ ∑ _i ∈ s, (1 : ℤ) :=
        Finset.sum_le_sum fun i hi => by
          rcases hσ i hi with h | h <;> omega
      _ = (s.card : ℤ) := by simp
  have hloR : -(s.card : ℝ) ≤ ((∑ i ∈ s, σ i : ℤ) : ℝ) := by exact_mod_cast hlo
  have hhiR : ((∑ i ∈ s, σ i : ℤ) : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hhi
  nlinarith

lemma root_sign_sum_sq_lt {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (hσ : ∀ i ∈ s, σ i = 1 ∨ σ i = -1)
    (hmix : ∃ i ∈ s, ∃ j ∈ s, σ i = 1 ∧ σ j = -1) :
    ((∑ i ∈ s, σ i : ℤ) : ℝ) ^ 2 < (s.card : ℝ) ^ 2 := by
  obtain ⟨i, hi, j, hj, hsi, hsj⟩ := hmix
  have hlo : -(s.card : ℤ) < ∑ i ∈ s, σ i := by
    calc
      -(s.card : ℤ) = ∑ _i ∈ s, (-1 : ℤ) := by simp
      _ < ∑ i ∈ s, σ i := Finset.sum_lt_sum
        (fun l hl => by rcases hσ l hl with h | h <;> omega)
        ⟨i, hi, by omega⟩
  have hhi : (∑ i ∈ s, σ i) < (s.card : ℤ) := by
    calc
      (∑ i ∈ s, σ i) < ∑ _i ∈ s, (1 : ℤ) := Finset.sum_lt_sum
        (fun l hl => by rcases hσ l hl with h | h <;> omega)
        ⟨j, hj, by omega⟩
      _ = (s.card : ℤ) := by simp
  have hloR : -(s.card : ℝ) < ((∑ i ∈ s, σ i : ℤ) : ℝ) := by exact_mod_cast hlo
  have hhiR : ((∑ i ∈ s, σ i : ℤ) : ℝ) < (s.card : ℝ) := by exact_mod_cast hhi
  nlinarith

lemma root_coeff_pos (p n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (m₁ m₂ : ℤ) (α β γ : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hnp : n₁ + n₂ = p)
    (hc₁ : (Finset.univ.filter (fun i => g i = 0)).card = n₁)
    (hc₂ : (Finset.univ.filter (fun i => g i = 1)).card = n₂)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmix : ∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1)
    (hm₁ : m₁ = ∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i)
    (hm₂ : m₂ = ∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i)
    (hα : α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ))
    (hβ : β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ))
    (hγ : γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ)) :
    0 < α ∧ 0 < β ∧ γ ^ 2 < α * β := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hn₁R : 0 < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn₂R : 0 < (n₂ : ℝ) := by exact_mod_cast hn₂
  have hnpR : (n₁ : ℝ) + (n₂ : ℝ) = p := by exact_mod_cast hnp
  have hm₁sq : (m₁ : ℝ) ^ 2 ≤ (n₁ : ℝ) ^ 2 := by
    rw [hm₁, ← hc₁]
    exact root_sign_sum_sq_le _ σ (fun i _ => hσ i)
  have hm₂sq : (m₂ : ℝ) ^ 2 ≤ (n₂ : ℝ) ^ 2 := by
    rw [hm₂, ← hc₂]
    exact root_sign_sum_sq_le _ σ (fun i _ => hσ i)
  have hstrict : (m₁ : ℝ) ^ 2 < (n₁ : ℝ) ^ 2 ∨
      (m₂ : ℝ) ^ 2 < (n₂ : ℝ) ^ 2 := by
    obtain ⟨i, j, hg, hsi, hsj⟩ := hmix
    have hi : g i = 0 ∨ g i = 1 := by omega
    rcases hi with hi | hi
    · left
      rw [hm₁, ← hc₁]
      exact root_sign_sum_sq_lt _ σ (fun l _ => hσ l)
        ⟨i, by simp [hi], j, by simp [← hg, hi], hsi, hsj⟩
    · right
      rw [hm₂, ← hc₂]
      exact root_sign_sum_sq_lt _ σ (fun l _ => hσ l)
        ⟨i, by simp [hi], j, by simp [← hg, hi], hsi, hsj⟩
  have haid : α * (p : ℝ) = (n₁ : ℝ) * (p : ℝ) - (m₁ : ℝ) ^ 2 := by
    rw [hα]; field_simp
  have hbid : β * (p : ℝ) = (n₂ : ℝ) * (p : ℝ) - (m₂ : ℝ) ^ 2 := by
    rw [hβ]; field_simp
  have ha : 0 < α := by
    have : 0 < α * (p : ℝ) := by
      nlinarith [mul_pos hn₁R hn₂R]
    exact pos_of_mul_pos_left this hp.le
  have hb : 0 < β := by
    have : 0 < β * (p : ℝ) := by
      nlinarith [mul_pos hn₁R hn₂R]
    exact pos_of_mul_pos_left this hp.le
  have hdetid : (α * β - γ ^ 2) * (p : ℝ) =
      (n₂ : ℝ) * ((n₁ : ℝ) ^ 2 - (m₁ : ℝ) ^ 2) +
        (n₁ : ℝ) * ((n₂ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) := by
    calc
      (α * β - γ ^ 2) * (p : ℝ) =
          (n₁ : ℝ) * (n₂ : ℝ) * (p : ℝ) -
            (n₂ : ℝ) * (m₁ : ℝ) ^ 2 - (n₁ : ℝ) * (m₂ : ℝ) ^ 2 := by
        rw [hα, hβ, hγ]
        field_simp [ne_of_gt hp]
        ring
      _ = _ := by rw [← hnpR]; ring
  have hdet : 0 < α * β - γ ^ 2 := by
    have h₁ := mul_nonneg hn₂R.le (sub_nonneg.mpr hm₁sq)
    have h₂ := mul_nonneg hn₁R.le (sub_nonneg.mpr hm₂sq)
    have hpos : 0 < (α * β - γ ^ 2) * (p : ℝ) := by
      rcases hstrict with hs | hs
      · have ht := mul_pos hn₂R (sub_pos.mpr hs)
        linarith only [hdetid, ht, h₂]
      · have ht := mul_pos hn₁R (sub_pos.mpr hs)
        linarith only [hdetid, h₁, ht]
    exact pos_of_mul_pos_left hpos hp.le
  exact ⟨ha, hb, by linarith⟩


lemma signed_equation_of_unsquared (α β γ k c : ℝ)
    (ha : 0 < α) (hb : 0 < β) (hd : γ ^ 2 < α * β)
    (hk : k = Real.sqrt (α * β - γ ^ 2)) (hcl : -1 < c) (hcu : c < 1)
    (heq : γ = c / (1 + c ^ 2) * (α + β - k * Real.sqrt (1 - c ^ 2))) :
    (γ = 0 ∧ c = 0) ∨
      (γ ≠ 0 ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) ∧
        c = (γ / |γ|) * q) := by
  have hk0 : 0 ≤ k := by rw [hk]; exact Real.sqrt_nonneg _
  have hk2 : k ^ 2 = α * β - γ ^ 2 := by
    rw [hk, Real.sq_sqrt (by linarith : 0 ≤ α * β - γ ^ 2)]
  have hksum : k < α + β := by nlinarith [sq_nonneg (α - β), sq_nonneg γ]
  have hs : Real.sqrt (1 - c ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg c])
  have hB : 0 < α + β - k * Real.sqrt (1 - c ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hs hk0]
  have hden : 0 < 1 + c ^ 2 := by positivity
  by_cases hg : γ = 0
  · left
    refine ⟨hg, ?_⟩
    have hz : c / (1 + c ^ 2) = 0 :=
      (mul_eq_zero.mp (heq.symm.trans hg)).resolve_right hB.ne'
    exact (div_eq_zero_iff).mp hz |>.resolve_right hden.ne'
  · right
    have hc : c ≠ 0 := by intro hc; simp [hc] at heq; exact hg heq
    refine ⟨hg, |c|, abs_pos.mpr hc, abs_lt.mpr ⟨hcl, hcu⟩, ?_, ?_⟩
    · simpa only [abs_mul, abs_div, abs_of_pos hden, abs_of_pos hB, sq_abs]
        using congrArg abs heq
    · by_cases hcp : 0 < c
      · have hgp : 0 < γ := by rw [heq]; exact mul_pos (div_pos hcp hden) hB
        rw [abs_of_pos hgp, abs_of_pos hcp, div_self hg, one_mul]
      · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc
        have hgn : γ < 0 := by rw [heq]; exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hcn hden) hB
        rw [abs_of_neg hgn, abs_of_neg hcn]
        field_simp

lemma root_signed_unique (p n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (m₁ m₂ : ℤ) (α β γ k : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hnp : n₁ + n₂ = p)
    (hc₁ : (Finset.univ.filter (fun i => g i = 0)).card = n₁)
    (hc₂ : (Finset.univ.filter (fun i => g i = 1)).card = n₂)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmix : ∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1)
    (hm₁ : m₁ = ∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i)
    (hm₂ : m₂ = ∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i)
    (hα : α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ))
    (hβ : β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ))
    (hγ : γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ))
    (hk : k = Real.sqrt (α * β - γ ^ 2)) (hg : γ ≠ 0) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧
      |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) := by
  obtain ⟨ha, hb, hd⟩ := root_coeff_pos p n₁ n₂ g σ m₁ m₂ α β γ
    hn₁ hn₂ hnp hc₁ hc₂ hσ hmix hm₁ hm₂ hα hβ hγ
  exact root_scalar_unique α β γ k ha hb hd hk hg

lemma signed_root_equation (α β γ k c : ℝ)
    (hc : (γ = 0 ∧ c = 0) ∨ (γ ≠ 0 ∧ ∃ q : ℝ,
      0 < q ∧ q < 1 ∧
      |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) ∧
      c = γ / |γ| * q)) :
    -1 < c ∧ c < 1 ∧
    γ = c / (1 + c ^ 2) * (α + β - k * Real.sqrt (1 - c ^ 2)) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨hg, q, hq0, hq1, heq, rfl⟩
  · norm_num
  · rcases lt_or_gt_of_ne hg with hg | hg
    · rw [abs_of_neg hg] at *
      have hs : γ / -γ = -1 := by field_simp
      rw [hs]
      simp only [neg_one_mul, neg_sq]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [neg_div, neg_mul, ← heq]
      ring
    · rw [abs_of_pos hg] at *
      rw [div_self (ne_of_gt hg), one_mul]
      exact ⟨by linarith, hq1, heq⟩

lemma two_core_equation (α β γ k c : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hdet : 0 < α * β - γ ^ 2)
    (hk : k = Real.sqrt (α * β - γ ^ 2))
    (hc0 : -1 < c) (hc1 : c < 1)
    (heq : γ = c / (1 + c ^ 2) * (α + β - k * Real.sqrt (1 - c ^ 2))) :
    let A := α + β * c ^ 2 - 2 * γ * c
    let B := β + α * c ^ 2 - 2 * γ * c
    0 < A ∧ 0 < B ∧
    (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![α, -γ; -γ, β] * !![1, c; c, 1] =
      diagonal ![Real.sqrt A, Real.sqrt B] * !![1, c; c, 1] *
        diagonal ![Real.sqrt A, Real.sqrt B] := by
  dsimp only
  have ht : 0 < 1 - c ^ 2 := by nlinarith
  have hA : 0 < α + β * c ^ 2 - 2 * γ * c := by
    have h : β * (α + β * c ^ 2 - 2 * γ * c) =
        (β * c - γ) ^ 2 + (α * β - γ ^ 2) := by ring
    nlinarith [sq_nonneg (β * c - γ)]
  have hB : 0 < β + α * c ^ 2 - 2 * γ * c := by
    have h : α * (β + α * c ^ 2 - 2 * γ * c) =
        (α * c - γ) ^ 2 + (α * β - γ ^ 2) := by ring
    nlinarith [sq_nonneg (α * c - γ)]
  refine ⟨hA, hB, ?_⟩
  have hsA := Real.sq_sqrt hA.le
  have hsB := Real.sq_sqrt hB.le
  have hsk : k ^ 2 = α * β - γ ^ 2 := by rw [hk, Real.sq_sqrt hdet.le]
  have hst := Real.sq_sqrt ht.le
  have hden : 1 + c ^ 2 ≠ 0 := by positivity
  have hN : (α + β) * c - γ * (1 + c ^ 2) =
      c * k * Real.sqrt (1 - c ^ 2) := by
    have hh := heq
    field_simp at hh
    nlinarith only [hh]
  have hident : (α + β * c ^ 2 - 2 * γ * c) *
      (β + α * c ^ 2 - 2 * γ * c) -
      ((α + β) * c - γ * (1 + c ^ 2)) ^ 2 =
        (α * β - γ ^ 2) * (1 - c ^ 2) ^ 2 := by ring
  have hprod : (Real.sqrt (α + β * c ^ 2 - 2 * γ * c) *
      Real.sqrt (β + α * c ^ 2 - 2 * γ * c)) ^ 2 =
        (k * Real.sqrt (1 - c ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, hsA, hsB, hsk, hst]
    rw [hN, mul_pow, mul_pow, hsk, hst] at hident
    nlinarith only [hident]
  have hp : Real.sqrt (α + β * c ^ 2 - 2 * γ * c) *
      Real.sqrt (β + α * c ^ 2 - 2 * γ * c) = k * Real.sqrt (1 - c ^ 2) := by
    have hk0 : 0 ≤ k := by rw [hk]; exact Real.sqrt_nonneg _
    nlinarith [Real.sqrt_nonneg (α + β * c ^ 2 - 2 * γ * c),
      Real.sqrt_nonneg (β + α * c ^ 2 - 2 * γ * c), Real.sqrt_nonneg (1 - c ^ 2),
      mul_nonneg hk0 (Real.sqrt_nonneg (1 - c ^ 2)),
      mul_nonneg (Real.sqrt_nonneg (α + β * c ^ 2 - 2 * γ * c))
        (Real.sqrt_nonneg (β + α * c ^ 2 - 2 * γ * c))]
  have hn : (α + β) * c - γ * (1 + c ^ 2) =
      c * (Real.sqrt (α + β * c ^ 2 - 2 * γ * c) *
        Real.sqrt (β + α * c ^ 2 - 2 * γ * c)) := by rw [hp, hN]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;>
    nlinarith only [hsA, hsB, hn]

noncomputable def signedLift {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ) :
    Matrix (Fin p) (Fin 2) ℝ := fun i a => if g i = a then (σ i : ℝ) else 0

lemma signedLift_sum {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ) (a : Fin 2) :
    (∑ i, signedLift g σ i a) =
      ((∑ i ∈ Finset.univ.filter (fun i => g i = a), σ i : ℤ) : ℝ) := by
  simp [signedLift, Finset.sum_filter]

lemma signedLift_gram {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (signedLift g σ)ᵀ * signedLift g σ =
      diagonal (fun a => ((Finset.univ.filter (fun i => g i = a)).card : ℝ)) := by
  classical
  have hs (i : Fin p) : (σ i : ℝ) * (σ i : ℝ) = 1 := by
    rcases hσ i with h | h <;> simp [h]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply, signedLift]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    simp_rw [ite_mul_ite, hs]
    simp
  · simp only [hab, ite_false]
    apply Finset.sum_eq_zero
    intro i hi
    split_ifs with ha hb
    · exact (hab (ha.symm.trans hb)).elim
    all_goals simp

lemma signedLift_centered {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (n : Fin 2 → ℕ) (m : Fin 2 → ℤ)
    (hn : ∀ a, (Finset.univ.filter (fun i => g i = a)).card = n a)
    (hm : ∀ a, m a = ∑ i ∈ Finset.univ.filter (fun i => g i = a), σ i) :
    (signedLift g σ)ᵀ * H p * signedLift g σ =
      diagonal (fun a => (n a : ℝ)) - (p : ℝ)⁻¹ •
        vecMulVec (fun a => (m a : ℝ)) (fun a => (m a : ℝ)) := by
  have hy := signedLift_gram g σ hσ
  ext a b
  rw [FixedPoints.Proofs.CFP.complex_criterion_centered_planar_isotropy.centered_entry]
  have hg := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b) hy
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hg
  rw [hg, signedLift_sum, signedLift_sum, ← hm a, ← hm b]
  simp [hn, Matrix.vecMulVec_apply, mul_assoc]

lemma signedLift_product {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin p) :
    (signedLift g σ * A * (signedLift g σ)ᵀ) i j =
      (σ i : ℝ) * (σ j : ℝ) * A (g i) (g j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedLift]
  simp [mul_ite, mul_comm, mul_assoc]

lemma signedLift_RHR {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (C K : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : (signedLift g σ)ᵀ * H p * signedLift g σ = K) :
    (signedLift g σ * C * (signedLift g σ)ᵀ) * H p *
      (signedLift g σ * C * (signedLift g σ)ᵀ) =
    signedLift g σ * (C * K * C) * (signedLift g σ)ᵀ := by
  rw [← hK]
  simp only [Matrix.mul_assoc]

lemma signedLift_lengths {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (C K : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : (signedLift g σ)ᵀ * H p * signedLift g σ = K)
    (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R = signedLift g σ * C * (signedLift g σ)ᵀ) (i : Fin p) :
    rowLen R i = Real.sqrt ((C * K * C) (g i) (g i)) := by
  unfold rowLen rowLenSq
  rw [hR, signedLift_RHR g σ C K hK, signedLift_product]
  rcases hσ i with hs | hs <;> simp [hs]

lemma diagonal_signedLift {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (d : Fin 2 → ℝ) :
    diagonal (fun i => d (g i)) * signedLift g σ = signedLift g σ * diagonal d := by
  ext i a
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, signedLift]
  by_cases h : g i = a
  · simp [h, mul_comm]
  · simp [h]

lemma signedLift_equation_iff {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hrank : (signedLift g σ).rank = 2)
    (C K : Matrix (Fin 2) (Fin 2) ℝ)
    (hK : (signedLift g σ)ᵀ * H p * signedLift g σ = K)
    (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R = signedLift g σ * C * (signedLift g σ)ᵀ) :
    R * H p * R = D R * R * D R ↔
      C * K * C = diagonal (fun a => Real.sqrt ((C * K * C) a a)) * C *
        diagonal (fun a => Real.sqrt ((C * K * C) a a)) := by
  let Y := signedLift g σ
  let E := diagonal (fun a => Real.sqrt ((C * K * C) a a))
  have hD : D R = diagonal (fun i => Real.sqrt ((C * K * C) (g i) (g i))) := by
    unfold D
    congr 1
    funext i
    exact signedLift_lengths g σ hσ C K hK R hR i
  have hDY : D R * Y = Y * E := by
    rw [hD]
    exact diagonal_signedLift g σ (fun a => Real.sqrt ((C * K * C) a a))
  have hYD : Yᵀ * D R = E * Yᵀ := by
    have ht := congrArg Matrix.transpose hDY
    simpa [Y, E, Matrix.transpose_mul, hD] using ht
  have he : D R * R * D R = Y * (E * C * E) * Yᵀ := by
    calc
      D R * R * D R = D R * (Y * C * Yᵀ) * D R :=
        congrArg (fun T => D R * T * D R) hR
      _ = (D R * Y) * C * (Yᵀ * D R) := by simp only [Matrix.mul_assoc]
      _ = Y * (E * C * E) * Yᵀ := by rw [hDY, hYD]; simp only [Matrix.mul_assoc]
  rw [he, hR, signedLift_RHR g σ C K hK]
  constructor
  · exact FixedPoints.Proofs.FPC.centered_isotropy_equal_length_fixed_points.cancel_gram
      Y hrank _ _
  · intro h
    exact congrArg (fun A => Y * A * Yᵀ) h

lemma two_core_entries (α β γ c : ℝ) :
    (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![α, -γ; -γ, β] * !![1, c; c, 1] =
        !![α + β * c ^ 2 - 2 * γ * c, (α + β) * c - γ * (1 + c ^ 2);
          (α + β) * c - γ * (1 + c ^ 2), β + α * c ^ 2 - 2 * γ * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma signedLift_centered_two {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (n₁ n₂ : ℕ) (m₁ m₂ : ℤ) (α β γ : ℝ)
    (hn₁ : (Finset.univ.filter (fun i => g i = 0)).card = n₁)
    (hn₂ : (Finset.univ.filter (fun i => g i = 1)).card = n₂)
    (hm₁ : m₁ = ∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i)
    (hm₂ : m₂ = ∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i)
    (hα : α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ))
    (hβ : β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ))
    (hγ : γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ)) :
    (signedLift g σ)ᵀ * H p * signedLift g σ = !![α, -γ; -γ, β] := by
  rw [signedLift_centered g σ hσ ![n₁,n₂] ![m₁,m₂]
    (by intro a; fin_cases a; exact hn₁; exact hn₂)
    (by intro a; fin_cases a; exact hm₁; exact hm₂)]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.vecMulVec_apply, hα, hβ, hγ, div_eq_mul_inv] <;> ring

lemma signedLift_eq_of_kernel {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (c : ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : ∀ i j, R i j = (σ i : ℝ) * (σ j : ℝ) *
      (if g i = g j then 1 else c)) :
    R = signedLift g σ * !![1,c;c,1] * (signedLift g σ)ᵀ := by
  ext i j
  rw [hR, signedLift_product]
  congr 1
  generalize g i = a, g j = b
  fin_cases a <;> fin_cases b <;> norm_num

lemma two_core_unsquared (α β γ k c da db : ℝ)
    (hdet : 0 < α * β - γ ^ 2) (hk : k = Real.sqrt (α * β - γ ^ 2))
    (hcl : -1 < c) (hcu : c < 1) (hda : 0 < da) (hdb : 0 < db)
    (hA : da ^ 2 = α + β * c ^ 2 - 2 * γ * c)
    (hB : db ^ 2 = β + α * c ^ 2 - 2 * γ * c)
    (hN : (α + β) * c - γ * (1 + c ^ 2) = c * da * db) :
    γ = c / (1 + c ^ 2) * (α + β - k * Real.sqrt (1 - c ^ 2)) := by
  have hc : 0 < 1 - c ^ 2 := by nlinarith
  have hk0 : 0 ≤ k := by rw [hk]; exact Real.sqrt_nonneg _
  have hk2 : k ^ 2 = α * β - γ ^ 2 := by rw [hk, Real.sq_sqrt hdet.le]
  have hs0 : 0 ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc.le
  have hdetid : da ^ 2 * db ^ 2 - ((α + β) * c - γ * (1 + c ^ 2)) ^ 2 =
      (α * β - γ ^ 2) * (1 - c ^ 2) ^ 2 := by
    rw [hA, hB]
    ring
  rw [hN] at hdetid
  have hfactor : ((da * db) ^ 2 - (α * β - γ ^ 2) * (1 - c ^ 2)) *
      (1 - c ^ 2) = 0 := by nlinarith only [hdetid]
  have hprod2 : (da * db) ^ 2 = (α * β - γ ^ 2) * (1 - c ^ 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hc.ne')
  have hrhs2 : (k * Real.sqrt (1 - c ^ 2)) ^ 2 =
      (α * β - γ ^ 2) * (1 - c ^ 2) := by rw [mul_pow, hk2, hs2]
  have hprod : da * db = k * Real.sqrt (1 - c ^ 2) := by
    nlinarith [mul_pos hda hdb, mul_nonneg hk0 hs0]
  have hden : 1 + c ^ 2 ≠ 0 := by positivity
  rw [mul_assoc c da db, hprod] at hN
  field_simp [hden]
  nlinarith only [hN]

lemma two_core_coeff_ne (α β γ c da db : ℝ)
    (hda : 0 < da) (hdb : 0 < db)
    (hA : da ^ 2 = α + β * c ^ 2 - 2 * γ * c)
    (hB : db ^ 2 = β + α * c ^ 2 - 2 * γ * c)
    (hne : da ≠ db) : α ≠ β := by
  intro h
  apply hne
  rw [h] at hA
  nlinarith

lemma signedLift_rank {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (hg : Function.Surjective g) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (signedLift g σ).rank = 2 := by
  have hinj : Function.Injective (signedLift g σ).mulVecLin := by
    intro x y hxy
    ext a
    obtain ⟨i, hi⟩ := hg a
    have he := congrFun hxy i
    change (signedLift g σ *ᵥ x) i = (signedLift g σ *ᵥ y) i at he
    simp only [Matrix.mulVec, dotProduct, signedLift] at he
    simp only [ite_mul, zero_mul, hi] at he
    rcases hσ i with hs | hs <;> simpa [hs] using he
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  simp

lemma signedLift_correlation {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (hg : Function.Surjective g) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (c : ℝ) (hc0 : -1 < c) (hc1 : c < 1) :
    let Y := signedLift g σ
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, c; c, 1]
    (Y * C * Yᵀ).PosSemidef ∧ (∀ i, (Y * C * Yᵀ) i i = 1) ∧
      (Y * C * Yᵀ).rank = 2 ∧ (Y * C * Yᵀ) ≠ onesMat p := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; c, Real.sqrt (1 - c ^ 2)]
  have ht : 0 < 1 - c ^ 2 := by nlinarith
  have hs := Real.sq_sqrt ht.le
  have hA : A * Aᵀ = (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith
  have hAdet : A.det ≠ 0 := by
    simpa [A, Matrix.det_fin_two] using (Real.sqrt_pos.mpr ht).ne'
  have hGram : signedLift g σ * !![1, c; c, 1] * (signedLift g σ)ᵀ =
      (signedLift g σ * A) * (signedLift g σ * A)ᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (signedLift g σ) A Aᵀ, hA]
  have hr : (signedLift g σ * !![1, c; c, 1] * (signedLift g σ)ᵀ).rank = 2 := by
    rw [hGram, Matrix.rank_self_mul_transpose,
      Matrix.rank_mul_eq_left_of_det_ne_zero A (signedLift g σ) hAdet]
    exact signedLift_rank g σ hg hσ
  refine ⟨?_, ?_, hr, ?_⟩
  · rw [hGram]
    simpa using Matrix.posSemidef_self_mul_conjTranspose (signedLift g σ * A)
  · intro i
    rw [signedLift_product]
    have hC : (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ) (g i) (g i) = 1 := by
      generalize g i = a
      fin_cases a <;> simp
    rw [hC]
    rcases hσ i with h | h <;> simp [h]
  · intro he
    have hone : onesMat p = vecMulVec (ones p) (ones p) := by ext i j; simp [onesMat, ones, Matrix.vecMulVec_apply]
    have hb := Matrix.rank_vecMulVec_le (ones p) (ones p)
    rw [he, hone] at hr
    omega

open FixedPoints.Proofs.Normal.every_fixed_point_has_the_normal

lemma forward_two_groups {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (hr : R.rank = 2) (hne : ¬ EqualRowLengths R) :
    ∃ (P : Matrix (Fin p) (Fin p) ℝ) (B : Group.Data p),
      IsOrthProj P ∧ P * R = R ∧ (∑ a, B.P a) = P ∧ B.Valid ∧
      (∀ a i, B.grp i = a → rowLen R i = B.d a) ∧ B.s = 2 ∧
      (∀ a, (B.P a).rank = 1) := by
  classical
  obtain ⟨P, hP, hPR, hl, _⟩ := spectral_projection R hR.1.1.isHermitian
  obtain ⟨B, hB, _, hrow, hsum, hrank⟩ := grouped_projection hR P hP hPR hl
  have hsle : B.s ≤ 2 := by
    calc
      B.s = ∑ _a : Fin B.s, 1 := by simp
      _ ≤ ∑ a, (B.P a).rank := Finset.sum_le_sum fun a _ => (hB.1 a).2.2
      _ = 2 := hrank.symm.trans hr
  have hsge : 2 ≤ B.s := by
    by_contra hh
    have hs : B.s ≤ 1 := by omega
    apply hne
    intro i j
    have hij : B.grp i = B.grp j := by
      apply Fin.ext
      have hi := (B.grp i).isLt
      have hj := (B.grp j).isLt
      omega
    rw [hrow _ i rfl, hrow _ j rfl, hij]
  have hs : B.s = 2 := le_antisymm hsle hsge
  refine ⟨P, B, hP, hl, hsum, hB, hrow, hs, ?_⟩
  intro a
  have hconst : (∑ a : Fin B.s, (B.P a).rank) = ∑ _a : Fin B.s, 1 := by
    simpa [hs] using hrank.symm.trans hr
  exact (Finset.sum_eq_sum_iff_of_le (fun b _ => (hB.1 b).2.2)).mp hconst.symm a
    (Finset.mem_univ a) |>.symm

lemma forward_group_rows {p : ℕ} (R P : Matrix (Fin p) (Fin p) ℝ)
    (B : Group.Data p) (hR : R.PosSemidef) (hd : ∀ i, R i i = 1)
    (hPR : P * R = R) (hsum : (∑ a, B.P a) = P) (hB : B.Valid)
    (hr : ∀ a, (B.P a).rank = 1) :
    ∀ i j, B.grp i = B.grp j →
      (R i j = 1 ∨ R i j = -1) ∧ ∀ k, R i k = R i j * R j k := by
  classical
  have hrow (a : Fin B.s) (i : Fin p) (hi : B.grp i = a) :
      ∀ k, (B.P a * R) i k = R i k := by
    have he (j : Fin p) : B.P a i j = P i j := by
      rw [← hsum, Matrix.sum_apply]
      symm
      apply Finset.sum_eq_single a
      · intro b _ hb
        by_contra hn
        exact hb (((hB.1 b).2.1 i j hn).1.symm.trans hi)
      · simp
    intro k
    calc
      (B.P a * R) i k = (P * R) i k := by simp only [Matrix.mul_apply, he]
      _ = R i k := congrFun₂ hPR i k
  intro i j hij
  let a := B.grp j
  have hn : (B.P a).row j ≠ 0 := by
    intro hz
    have hz' : (B.P a * R) j j = 0 := by
      change (∑ k, B.P a j k * R k j) = 0
      apply Finset.sum_eq_zero
      intro k _
      have hk : B.P a j k = 0 := congrFun hz k
      rw [hk, zero_mul]
    rw [hrow a j rfl j, hd] at hz'
    norm_num at hz'
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one
    ((Matrix.rank_eq_finrank_span_row (B.P a)).symm.trans (hr a))
    (Submodule.subset_span (Set.mem_range_self j)) hn
  have hi : (B.P a).row i ∈ Submodule.span ℝ (Set.range (B.P a).row) :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [hspan, Submodule.mem_span_singleton] at hi
  obtain ⟨c, hc⟩ := hi
  have hprop (k : Fin p) : R i k = c * R j k := by
    rw [← hrow a i hij k, ← hrow a j rfl k]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hl : c * B.P a j l = B.P a i l := congrFun hc l
    rw [← hl]
    ring
  have hci : c = R i j := by simpa only [hd, mul_one] using (hprop j).symm
  have hs : R j i = R i j := hR.isHermitian.isSymm.apply i j
  have hsq : (R i j) ^ 2 = 1 := by
    have hh := hprop i
    rw [hci, hd, hs] at hh
    nlinarith
  refine ⟨?_, fun k => hci ▸ hprop k⟩
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma forward_signed_kernel {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (hr : R.rank = 2) (hne : ¬ EqualRowLengths R) :
    ∃ (g : Fin p → Fin 2) (σ : Fin p → ℤ) (c : ℝ),
      Function.Surjective g ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1) ∧ |c| < 1 ∧
      ∀ i j, R i j = (σ i : ℝ) * (σ j : ℝ) * (if g i = g j then 1 else c) := by
  classical
  obtain ⟨P, B, _, hPR, hsum, hB, _, hs, hBr⟩ := forward_two_groups hR hr hne
  have hBsur : Function.Surjective B.grp := by
    intro a
    have hc : 0 < (Finset.univ.filter fun i => B.grp i = a).card := B.size_pos hB a
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  let e : Fin B.s ≃ Fin 2 := finCongr hs
  let g : Fin p → Fin 2 := e ∘ B.grp
  have hsur : Function.Surjective g := e.surjective.comp hBsur
  have hsur' := hsur
  choose f hf using hsur'
  have hrows := forward_group_rows R P B hR.1.1 hR.1.2.1 hPR hsum hB hBr
  have hge (i j : Fin p) : g i = g j ↔ B.grp i = B.grp j := e.injective.eq_iff
  have hsign (i : Fin p) : R i (f (g i)) = 1 ∨ R i (f (g i)) = -1 :=
    (hrows i (f (g i)) ((hge _ _).mp (hf (g i)).symm)).1
  let σ : Fin p → ℤ := fun i => if R i (f (g i)) = 1 then 1 else -1
  have hσ (i : Fin p) : σ i = 1 ∨ σ i = -1 := by
    dsimp only [σ]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcast (i : Fin p) : (σ i : ℝ) = R i (f (g i)) := by
    dsimp only [σ]
    split_ifs with hi
    · simpa using hi.symm
    · simpa using ((hsign i).resolve_left hi).symm
  let c := R (f 0) (f 1)
  have hsym (i j : Fin p) : R j i = R i j := hR.1.1.isHermitian.isSymm.apply i j
  have hrep (a b : Fin 2) : R (f a) (f b) = if a = b then 1 else c := by
    fin_cases a <;> fin_cases b <;> simp [c, hR.1.2.1, hsym]
  have he (i j : Fin p) :
      R i j = (σ i : ℝ) * (σ j : ℝ) * (if g i = g j then 1 else c) := by
    have hi := (hrows i (f (g i)) ((hge _ _).mp (hf (g i)).symm)).2 j
    have hj := (hrows j (f (g j)) ((hge _ _).mp (hf (g j)).symm)).2 (f (g i))
    rw [hsym (f (g i)) j, hsym (f (g i)) (f (g j))] at hj
    rw [hi, hj, ← hcast i, ← hcast j, hrep]
    ring
  have hC : (R.submatrix f f).PosSemidef := hR.1.1.submatrix f
  have hc : c ^ 2 ≤ 1 := by
    have hnn := hC.dotProduct_mulVec_nonneg ![-c, 1]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.submatrix_apply, hrep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hnn
    norm_num at hnn
    nlinarith
  have hcne : c ^ 2 ≠ 1 := by
    intro heq
    let v : Fin p → ℝ := fun i => (σ i : ℝ) * if g i = 0 then 1 else c
    have hrank : R = vecMulVec v v := by
      ext i j
      rw [he]
      simp only [vecMulVec_apply, v]
      have hai := (g i).isLt
      have haj := (g j).isLt
      have hi : g i = 0 ∨ g i = 1 := by omega
      have hj : g j = 0 ∨ g j = 1 := by omega
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj] <;> ring_nf
      rw [heq, mul_one]
    have hb := rank_vecMulVec_le v v
    rw [← hrank, hr] at hb
    omega
  have hclt : |c| < 1 := by
    have hlt : c ^ 2 < 1 := lt_of_le_of_ne hc hcne
    apply abs_lt.mpr
    constructor <;> nlinarith
  have hmixed : ∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1 := by
    have hsigreal (i : Fin p) : (σ i : ℝ) = -1 ∨ (σ i : ℝ) = 1 := by
      rcases hσ i with hi | hi
      · right; simp [hi]
      · left; simp [hi]
    obtain ⟨a, i, j, hi, hj, hsi, hsj⟩ :=
      (FixedPoints.SignedExistence.existence_of_a_fixed_point_with p 2 g
        (fun i => (σ i : ℝ)) hsur hsigreal).mp ⟨R, hR, hr, by
          intro a i j hi hj
          simp [he, hi, hj]⟩
    exact ⟨i, j, hi.trans hj.symm, by exact_mod_cast hsi, by exact_mod_cast hsj⟩
  exact ⟨g, σ, c, hsur, hσ, hmixed, hclt, he⟩

lemma forward_counts {p : ℕ} (g : Fin p → Fin 2) (hg : Function.Surjective g) :
    ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ = p ∧
      (Finset.univ.filter (fun i => g i = 0)).card = n₁ ∧
      (Finset.univ.filter (fun i => g i = 1)).card = n₂ := by
  classical
  refine ⟨_, _, ?_, ?_, ?_, rfl, rfl⟩
  · obtain ⟨i, hi⟩ := hg 0
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · obtain ⟨i, hi⟩ := hg 1
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · have hfilter : Finset.univ.filter (fun i => g i = 1) =
        Finset.univ.filter (fun i => ¬ g i = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := (g i).isLt
      omega
    rw [hfilter, Finset.card_filter_add_card_filter_not]
    simp

lemma forward_signed_vectors {p : ℕ} (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (c : ℝ) (hc : |c| < 1) :
    ∃ (a b : Fin 2 → ℝ) (x : Matrix (Fin p) (Fin 2) ℝ),
      a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = c ∧
      (∀ i, x i = (σ i : ℝ) • (if g i = 0 then a else b)) ∧
      ∀ i j, x i ⬝ᵥ x j = (σ i : ℝ) * (σ j : ℝ) *
        (if g i = g j then 1 else c) := by
  let a : Fin 2 → ℝ := ![1, 0]
  let b : Fin 2 → ℝ := ![c, Real.sqrt (1 - c ^ 2)]
  let x : Matrix (Fin p) (Fin 2) ℝ := fun i =>
    (σ i : ℝ) • (if g i = 0 then a else b)
  have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 :=
    Real.sq_sqrt (by have habs := abs_lt.mp hc; nlinarith)
  have ha : a ⬝ᵥ a = 1 := by norm_num [a, dotProduct, Fin.sum_univ_two]
  have hb : b ⬝ᵥ b = 1 := by
    simp only [b, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [hs]
  have hab : a ⬝ᵥ b = c := by simp [a, b, dotProduct, Fin.sum_univ_two]
  have hba : b ⬝ᵥ a = c := (dotProduct_comm _ _).trans hab
  refine ⟨a, b, x, ha, hb, hab, fun _ => rfl, ?_⟩
  intro i j
  have hgi : g i = 0 ∨ g i = 1 := by have := (g i).isLt; omega
  have hgj : g j = 0 ∨ g j = 1 := by have := (g j).isLt; omega
  rcases hgi with hi | hi <;> rcases hgj with hj | hj <;>
    simp [x, hi, hj, smul_dotProduct, dotProduct_smul, ha, hb, hab, hba, mul_assoc, mul_comm]

lemma forward_unequal {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R ∈ FixedPointSet p) (hd : ∀ i, 0 < rowLen R i)
    (hr : R.rank = 2) (hne : ¬ EqualRowLengths R) :
    ∃ (n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
      (m₁ m₂ : ℤ) (α β γ k : ℝ),
      0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ = p ∧
      (Finset.univ.filter (fun i => g i = 0)).card = n₁ ∧
      (Finset.univ.filter (fun i => g i = 1)).card = n₂ ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1) ∧
      m₁ = (∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i) ∧
      m₂ = (∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i) ∧
      α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ) ∧
      β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ) ∧
      γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ) ∧
      k = Real.sqrt (α * β - γ ^ 2) ∧ α ≠ β ∧
      ∃ (a b : Fin 2 → ℝ) (c : ℝ) (x : Matrix (Fin p) (Fin 2) ℝ),
        a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = c ∧
        ((γ = 0 ∧ c = 0) ∨
          (γ ≠ 0 ∧ ∃ q : ℝ,
            0 < q ∧ q < 1 ∧
            |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) ∧
            c = (γ / |γ|) * q)) ∧
        (∀ i, x i = (σ i : ℝ) • (if g i = 0 then a else b)) ∧
        ∀ i j, R i j = x i ⬝ᵥ x j := by
  classical
  obtain ⟨g, σ, c, hsur, hσ, hmix, hc, hentries⟩ := forward_signed_kernel hR hr hne
  obtain ⟨n₁, n₂, hn₁, hn₂, hnp, hcard₁, hcard₂⟩ := forward_counts g hsur
  let m₁ : ℤ := ∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i
  let m₂ : ℤ := ∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i
  let α : ℝ := (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ)
  let β : ℝ := (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ)
  let γ : ℝ := (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ)
  let k : ℝ := Real.sqrt (α * β - γ ^ 2)
  obtain ⟨hα, hβ, hdet⟩ := root_coeff_pos p n₁ n₂ g σ m₁ m₂ α β γ
    hn₁ hn₂ hnp hcard₁ hcard₂ hσ hmix rfl rfl rfl rfl rfl
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, c; c, 1]
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![α, -γ; -γ, β]
  have hCent (a b : Fin 2) : C a b = if a = b then 1 else c := by
    fin_cases a <;> fin_cases b <;> simp [C]
  have hRlift : R = signedLift g σ * C * (signedLift g σ)ᵀ := by
    ext i j
    rw [signedLift_product, hCent]
    exact hentries i j
  have hK : (signedLift g σ)ᵀ * H p * signedLift g σ = K :=
    signedLift_centered_two g σ hσ n₁ n₂ m₁ m₂ α β γ hcard₁ hcard₂
      rfl rfl rfl rfl rfl
  have hYrank : (signedLift g σ).rank = 2 := by
    apply le_antisymm (Matrix.rank_le_width _)
    calc
      2 = R.rank := hr.symm
      _ = (signedLift g σ * C * (signedLift g σ)ᵀ).rank := congrArg Matrix.rank hRlift
      _ ≤ (signedLift g σ * C).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (signedLift g σ).rank := Matrix.rank_mul_le_left _ _
  let A : ℝ := α + β * c ^ 2 - 2 * γ * c
  let B : ℝ := β + α * c ^ 2 - 2 * γ * c
  let da : ℝ := Real.sqrt A
  let db : ℝ := Real.sqrt B
  have hCK : C * K * C =
      !![A, (α + β) * c - γ * (1 + c ^ 2);
        (α + β) * c - γ * (1 + c ^ 2), B] := two_core_entries α β γ c
  have hlen (i : Fin p) : rowLen R i = if g i = 0 then da else db := by
    rw [signedLift_lengths g σ hσ C K hK R hRlift i, hCK]
    generalize hgi : g i = a
    fin_cases a <;> simp [da, db]
  have hda : 0 < da := by
    obtain ⟨i, hi⟩ := hsur 0
    simpa [hlen, hi] using hd i
  have hdb : 0 < db := by
    obtain ⟨i, hi⟩ := hsur 1
    simpa [hlen, hi] using hd i
  have hda2 : da ^ 2 = α + β * c ^ 2 - 2 * γ * c :=
    Real.sq_sqrt (Real.sqrt_pos.mp hda).le
  have hdb2 : db ^ 2 = β + α * c ^ 2 - 2 * γ * c :=
    Real.sq_sqrt (Real.sqrt_pos.mp hdb).le
  have hdd : da ≠ db := by
    intro heq
    apply hne
    intro i j
    rw [hlen, hlen, heq]
    simp
  have habne : α ≠ β := two_core_coeff_ne α β γ c da db hda hdb hda2 hdb2 hdd
  have hcore := (signedLift_equation_iff g σ hσ hYrank C K hK R hRlift).mp hR.2
  have hN : (α + β) * c - γ * (1 + c ^ 2) = c * da * db := by
    have hh := congrFun₂ hcore 0 1
    rw [hCK] at hh
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
    change (α + β) * c - γ * (1 + c ^ 2) = da * c * db at hh
    calc
      _ = da * c * db := hh
      _ = c * da * db := by ring
  have hunsq := two_core_unsquared α β γ k c da db (by linarith) rfl
    (abs_lt.mp hc).1 (abs_lt.mp hc).2 hda hdb hda2 hdb2 hN
  have hsigned := signed_equation_of_unsquared α β γ k c hα hβ hdet rfl
    (abs_lt.mp hc).1 (abs_lt.mp hc).2 hunsq
  obtain ⟨a, b, x, ha, hb, hab, hx, hgram⟩ := forward_signed_vectors g σ c hc
  refine ⟨n₁, n₂, g, σ, m₁, m₂, α, β, γ, k, hn₁, hn₂, hnp,
    hcard₁, hcard₂, hσ, hmix, rfl, rfl, rfl, rfl, rfl, rfl, habne,
    a, b, c, x, ha, hb, hab, hsigned, hx, ?_⟩
  intro i j
  exact (hentries i j).trans (hgram i j).symm

lemma unequal_backward {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (h : ∃ (n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
      (m₁ m₂ : ℤ) (α β γ k : ℝ),
      0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ = p ∧
      (Finset.univ.filter (fun i => g i = 0)).card = n₁ ∧
      (Finset.univ.filter (fun i => g i = 1)).card = n₂ ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1) ∧
      m₁ = (∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i) ∧
      m₂ = (∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i) ∧
      α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ) ∧
      β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ) ∧
      γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ) ∧
      k = Real.sqrt (α * β - γ ^ 2) ∧
      α ≠ β ∧
      ∃ (a b : Fin 2 → ℝ) (c : ℝ) (x : Matrix (Fin p) (Fin 2) ℝ),
        a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = c ∧
        ((γ = 0 ∧ c = 0) ∨
          (γ ≠ 0 ∧ ∃ q : ℝ,
            0 < q ∧ q < 1 ∧
            |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) ∧
            c = (γ / |γ|) * q)) ∧
        (∀ i, x i = (σ i : ℝ) • (if g i = 0 then a else b)) ∧
        ∀ i j, R i j = x i ⬝ᵥ x j) :
    R ∈ FixedPointSet p ∧ (∀ i, 0 < rowLen R i) ∧
      R.rank = 2 ∧ ¬ EqualRowLengths R := by
  classical
  rcases h with ⟨n₁,n₂,g,σ,m₁,m₂,α,β,γ,k,hn₁,hn₂,hnp,hc₁,hc₂,hσ,
    hmix,hm₁,hm₂,hα,hβ,hγ,hk,hne,a,b,c,x,ha,hb,hab,hc,hx,hR⟩
  obtain ⟨hαpos, hβpos, hdet⟩ := root_coeff_pos p n₁ n₂ g σ m₁ m₂ α β γ
    hn₁ hn₂ hnp hc₁ hc₂ hσ hmix hm₁ hm₂ hα hβ hγ
  obtain ⟨hcl,hcu,heq⟩ := signed_root_equation α β γ k c hc
  have hg : Function.Surjective g := by
    intro d
    fin_cases d
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 <
        (Finset.univ.filter (fun i => g i = 0)).card by omega)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 <
        (Finset.univ.filter (fun i => g i = 1)).card by omega)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hba : b ⬝ᵥ a = c := by rw [dotProduct_comm]; exact hab
  have hkernel : ∀ i j, R i j = (σ i : ℝ) * (σ j : ℝ) *
      (if g i = g j then 1 else c) := by
    intro i j
    rw [hR, hx i, hx j]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    by_cases hi : g i = 0
    · by_cases hj : g j = 0
      · simp [hi,hj,ha,mul_comm]
      · have hj1 : g j = 1 := by omega
        simp [hi,hj1,hab,mul_comm,mul_assoc]
    · have hi1 : g i = 1 := by omega
      by_cases hj : g j = 0
      · simp [hi1,hj,hba,mul_comm,mul_assoc]
      · have hj1 : g j = 1 := by omega
        simp [hi1,hj1,hb,mul_comm]
  have hrepr := signedLift_eq_of_kernel g σ c R hkernel
  have hcorr := signedLift_correlation g σ hg hσ c hcl hcu
  dsimp only at hcorr
  rw [← hrepr] at hcorr
  obtain ⟨hpsd, hdiag, hrank, hnotones⟩ := hcorr
  have hK := signedLift_centered_two g σ hσ n₁ n₂ m₁ m₂ α β γ
    hc₁ hc₂ hm₁ hm₂ hα hβ hγ
  obtain ⟨hA,hB,hcore⟩ := two_core_equation α β γ k c
    hαpos hβpos (by linarith) hk hcl hcu heq
  have hentries := two_core_entries α β γ c
  have hdvec : (fun d => Real.sqrt
      (((!![1,c;c,1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![α,-γ;-γ,β] * !![1,c;c,1]) d d)) =
      ![Real.sqrt (α + β * c ^ 2 - 2 * γ * c),
        Real.sqrt (β + α * c ^ 2 - 2 * γ * c)] := by
    funext d
    rw [hentries]
    fin_cases d <;> simp
  have hfixed : R * H p * R = D R * R * D R := by
    apply (signedLift_equation_iff g σ hσ (signedLift_rank g σ hg hσ)
      !![1,c;c,1] !![α,-γ;-γ,β] hK R hrepr).mpr
    rw [hdvec]
    exact hcore
  have hlen (i : Fin p) : rowLen R i =
      ![Real.sqrt (α + β * c ^ 2 - 2 * γ * c),
        Real.sqrt (β + α * c ^ 2 - 2 * γ * c)] (g i) := by
    rw [signedLift_lengths g σ hσ !![1,c;c,1] !![α,-γ;-γ,β] hK R hrepr]
    exact congrFun hdvec (g i)
  refine ⟨⟨⟨hpsd,hdiag,hnotones⟩,hfixed⟩, ?_, hrank, ?_⟩
  · intro i
    rw [hlen]
    generalize g i = d
    fin_cases d
    · exact Real.sqrt_pos.mpr hA
    · exact Real.sqrt_pos.mpr hB
  · intro hequal
    obtain ⟨i, hi⟩ := hg 0
    obtain ⟨j, hj⟩ := hg 1
    have he := hequal i j
    rw [hlen i, hlen j, hi, hj] at he
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he
    have hs : α + β * c ^ 2 - 2 * γ * c = β + α * c ^ 2 - 2 * γ * c := by
      have hh := congrArg (fun z : ℝ => z ^ 2) he
      rwa [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le] at hh
    have hcpos : 0 < 1 - c ^ 2 := by nlinarith
    have hprod : (α - β) * (1 - c ^ 2) = 0 := by nlinarith only [hs]
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hcpos.ne'))

theorem solution :
    ∀ (p : ℕ), 3 ≤ p →
  (∀ R : Matrix (Fin p) (Fin p) ℝ,
    (R ∈ FixedPointSet p ∧ (∀ i, 0 < rowLen R i) ∧
      R.rank = 2 ∧ EqualRowLengths R) ↔
    ∃ (θ : Fin p → ℝ) (z : Fin p → ℂ) (x : Matrix (Fin p) (Fin 2) ℝ),
      (∀ j, z j = Complex.exp (Complex.I * (θ j : ℂ))) ∧
      (∀ j, x j = ![Real.cos (θ j), Real.sin (θ j)]) ∧
      (∑ j, z j ^ 2) - (1 / (p : ℂ)) * (∑ j, z j) ^ 2 = 0 ∧
      ‖∑ j, z j‖ < (p : ℝ) ∧
      ∀ i j, R i j = x i ⬝ᵥ x j) ∧
  (∀ R : Matrix (Fin p) (Fin p) ℝ,
    (R ∈ FixedPointSet p ∧ (∀ i, 0 < rowLen R i) ∧
      R.rank = 2 ∧ ¬ EqualRowLengths R) ↔
    ∃ (n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
      (m₁ m₂ : ℤ) (α β γ k : ℝ),
      0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ = p ∧
      (Finset.univ.filter (fun i => g i = 0)).card = n₁ ∧
      (Finset.univ.filter (fun i => g i = 1)).card = n₂ ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1) ∧
      m₁ = (∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i) ∧
      m₂ = (∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i) ∧
      α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ) ∧
      β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ) ∧
      γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ) ∧
      k = Real.sqrt (α * β - γ ^ 2) ∧
      α ≠ β ∧
      ∃ (a b : Fin 2 → ℝ) (c : ℝ) (x : Matrix (Fin p) (Fin 2) ℝ),
        a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = c ∧
        ((γ = 0 ∧ c = 0) ∨
          (γ ≠ 0 ∧ ∃ q : ℝ,
            0 < q ∧ q < 1 ∧
            |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2)) ∧
            c = (γ / |γ|) * q)) ∧
        (∀ i, x i = (σ i : ℝ) • (if g i = 0 then a else b)) ∧
        ∀ i j, R i j = x i ⬝ᵥ x j) ∧
  (∀ (n₁ n₂ : ℕ) (g : Fin p → Fin 2) (σ : Fin p → ℤ)
    (m₁ m₂ : ℤ) (α β γ k : ℝ),
    0 < n₁ → 0 < n₂ → n₁ + n₂ = p →
    (Finset.univ.filter (fun i => g i = 0)).card = n₁ →
    (Finset.univ.filter (fun i => g i = 1)).card = n₂ →
    (∀ i, σ i = 1 ∨ σ i = -1) →
    (∃ i j, g i = g j ∧ σ i = 1 ∧ σ j = -1) →
    m₁ = (∑ i ∈ Finset.univ.filter (fun i => g i = 0), σ i) →
    m₂ = (∑ i ∈ Finset.univ.filter (fun i => g i = 1), σ i) →
    α = (n₁ : ℝ) - (m₁ : ℝ) ^ 2 / (p : ℝ) →
    β = (n₂ : ℝ) - (m₂ : ℝ) ^ 2 / (p : ℝ) →
    γ = (m₁ : ℝ) * (m₂ : ℝ) / (p : ℝ) →
    k = Real.sqrt (α * β - γ ^ 2) →
    α ≠ β → γ ≠ 0 →
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧
      |γ| = q / (1 + q ^ 2) * (α + β - k * Real.sqrt (1 - q ^ 2))) := by
  intro p hp
  refine ⟨equal_part p hp, ?_, ?_⟩
  · intro R
    constructor
    · rintro ⟨hR, hd, hr, hne⟩
      exact forward_unequal R hR hd hr hne
    · exact unequal_backward R
  · intro n₁ n₂ g σ m₁ m₂ α β γ k hn₁ hn₂ hnp hc₁ hc₂ hσ hmix
      hm₁ hm₂ hα hβ hγ hk _hne hg
    exact root_signed_unique p n₁ n₂ g σ m₁ m₂ α β γ k
      hn₁ hn₂ hnp hc₁ hc₂ hσ hmix hm₁ hm₂ hα hβ hγ hk hg

end FixedPoints.Proofs.FPC.structural_description_rank_two_fixed_points
