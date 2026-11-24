import FixedPoints.Defs
import FixedPoints.Cards.TwoCoreAlgebraic.finite_algebraic_classification_of_all_normalized
import FixedPoints.Cards.TwoCoreAlgebraic.explicit_reconstruction_of_the_order_two
import FixedPoints.TwoCore

open Matrix

namespace FixedPoints.Helpers.SameRange

namespace AuxNumerics
noncomputable def ff (z : ℝ) : ℝ :=
  27214738780657153485648835159709184000*z^6 +
  55866627883427973893319210855740928000*z^5 +
  29645163213526131251266456678158568000*z^4 -
  180031397333392047373489214103218513600*z^3 -
  1308125650645528898705180024881578512423*z^2 +
  2683034352706376010610222691605752883246*z -
  1310475656509624324744963348565279841223

noncomputable def ad (z : ℝ) : ℝ :=
  142163265958912898597*z^2 - 3237242882088085*z - 142161646639195369602
noncomputable def bd (z : ℝ) : ℝ :=
  396067051526388258369618400*z^4 - 791792522195640569434407200*z^3 -
  16713669846728254683225912307*z^2 + 34218781623610156660273738214*z -
  17109390811805078330136869107
noncomputable def den (z : ℝ) : ℝ := 2784800 * ad z
noncomputable def wn (z : ℝ) : ℝ := -bd z / den z
noncomputable def PP (z w : ℝ) : ℝ :=
  9071486000*w*(z^2-z+1+w)^2 - 14501637913009*z^2*(z-1)^2
noncomputable def HH (z w : ℝ) : ℝ :=
  -382969700945*w^2 - 382804487060*w*z^2 - 382969700945*w +
  14510709399009*z^4 - 14893513886069*z^2
noncomputable def lin (z w : ℝ) : ℝ := den z * w + bd z
noncomputable def quotient (z w : ℝ) : ℝ :=
  81849119201200*w + 81884429072800*z^2 - 163698238402400*z + 81849119201200
noncomputable def quadraticQuotient (z w : ℝ) : ℝ :=
  -382969700945 * (den z*w - bd z) +
  (-382804487060*z^2 - 382969700945) * den z

-- 兩個整係數恆等式同時提供消去與重建所需的證書。
lemma linear_certificate (z w : ℝ) :
    3455413225914169 * PP z w + quotient z w * HH z w = 3*z^2*lin z w := by
  unfold PP HH quotient lin den ad bd
  ring

lemma sextic_certificate (z w : ℝ) :
    (den z)^2 * HH z w - quadraticQuotient z w * lin z w =
      83567495291221235324346097535 * (z-1)^2 * ff z := by
  unfold HH quadraticQuotient lin den ad bd ff
  ring

lemma PP_eq_cubic (z w : ℝ) :
    PP z w = 9071486000 * TwoCore.cubic 6048585600
      ![(5938426104 : ℝ), 179339676394 / 1629] z w := by
  norm_num [PP, TwoCore.cubic, TwoCore.C, TwoCore.beta, TwoCore.A, TwoCore.B,
    Core.eps, Fin.sum_univ_two]
  ring

lemma normResidual_eq_HH (z w : ℝ) :
    TwoCore.normResidual 6048585600
      ![(5938426104 : ℝ), 179339676394 / 1629]
      ![(5938426104 : ℝ), 110159496] ![1, 44] z w = (4344 / 6515 : ℝ) * HH z w := by
  norm_num [HH, TwoCore.normResidual, TwoCore.rho, TwoCore.kappa1, TwoCore.kappa2,
    TwoCore.A, TwoCore.B, Core.eps, Fin.sum_univ_two]
  ring

lemma z_ne_one_of_HH {z w : ℝ} (hw : 0 ≤ w) (hH : HH z w = 0) : z ≠ 1 := by
  intro hz
  subst z
  norm_num [HH] at hH
  nlinarith [sq_nonneg w]

lemma lin_eq_zero_of_PP_HH {z w : ℝ} (hz : z ≠ 0)
    (hP : PP z w = 0) (hH : HH z w = 0) : lin z w = 0 := by
  have he := linear_certificate z w
  rw [hP, hH] at he
  have hmul : 3*z^2*lin z w = 0 := by simpa using he.symm
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz))

lemma ff_eq_zero_of_PP_HH {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w)
    (hP : PP z w = 0) (hH : HH z w = 0) : ff z = 0 := by
  have hlin := lin_eq_zero_of_PP_HH (ne_of_gt hz) hP hH
  have he := sextic_certificate z w
  rw [hH, hlin] at he
  have hmul : 83567495291221235324346097535 * (z-1)^2 * ff z = 0 := by
    simpa using he.symm
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr (z_ne_one_of_HH hw hH))))

lemma den_ne_zero {z : ℝ} (had : ad z ≠ 0) : den z ≠ 0 := by
  exact mul_ne_zero (by norm_num) had

lemma lin_wn_eq_zero {z : ℝ} (had : ad z ≠ 0) : lin z (wn z) = 0 := by
  unfold lin wn
  field_simp [den_ne_zero had]
  ring

lemma HH_wn_eq_zero {z : ℝ} (hf : ff z = 0) (had : ad z ≠ 0) : HH z (wn z) = 0 := by
  have he := sextic_certificate z (wn z)
  rw [lin_wn_eq_zero had, hf] at he
  have hmul : (den z)^2 * HH z (wn z) = 0 := by simpa using he
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (den_ne_zero had))

lemma PP_wn_eq_zero {z : ℝ} (hf : ff z = 0) (had : ad z ≠ 0) : PP z (wn z) = 0 := by
  have he := linear_certificate z (wn z)
  rw [HH_wn_eq_zero hf had, lin_wn_eq_zero had] at he
  have hmul : 3455413225914169 * PP z (wn z) = 0 := by simpa using he
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

lemma ff_of_residuals {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w)
    (hP : TwoCore.cubic 6048585600
      ![(5938426104 : ℝ), 179339676394 / 1629] z w = 0)
    (hH : TwoCore.normResidual 6048585600
      ![(5938426104 : ℝ), 179339676394 / 1629]
      ![(5938426104 : ℝ), 110159496] ![1, 44] z w = 0) : ff z = 0 := by
  apply ff_eq_zero_of_PP_HH hz hw
  · rw [PP_eq_cubic, hP, mul_zero]
  · rw [normResidual_eq_HH] at hH
    exact (mul_eq_zero.mp hH).resolve_left (by norm_num)

lemma residuals_of_ff {z : ℝ} (hf : ff z = 0) (had : ad z ≠ 0) :
    TwoCore.cubic 6048585600
      ![(5938426104 : ℝ), 179339676394 / 1629] z (wn z) = 0 ∧
    TwoCore.normResidual 6048585600
      ![(5938426104 : ℝ), 179339676394 / 1629]
      ![(5938426104 : ℝ), 110159496] ![1, 44] z (wn z) = 0 := by
  constructor
  · have hP := PP_wn_eq_zero hf had
    rw [PP_eq_cubic] at hP
    exact (mul_eq_zero.mp hP).resolve_left (by norm_num)
  · rw [normResidual_eq_HH, HH_wn_eq_zero hf had, mul_zero]

noncomputable def ffP : Polynomial ℝ :=
  Polynomial.C 27214738780657153485648835159709184000 * Polynomial.X^6 +
  Polynomial.C 55866627883427973893319210855740928000 * Polynomial.X^5 +
  Polynomial.C 29645163213526131251266456678158568000 * Polynomial.X^4 -
  Polynomial.C 180031397333392047373489214103218513600 * Polynomial.X^3 -
  Polynomial.C 1308125650645528898705180024881578512423 * Polynomial.X^2 +
  Polynomial.C 2683034352706376010610222691605752883246 * Polynomial.X -
  Polynomial.C 1310475656509624324744963348565279841223

lemma ffP_eval (z : ℝ) : ffP.eval z = ff z := by simp [ffP, ff]
lemma ffP_degree : ffP.degree = 6 := by unfold ffP; compute_degree!
lemma ffP_ne_zero : ffP ≠ 0 := by
  intro h
  have := ffP_degree
  simp [h] at this
lemma ffP_signVariations : ffP.signVariations = 3 := by
  unfold Polynomial.signVariations List.signVariations Polynomial.coeffList
  rw [ffP_degree]
  norm_num [ffP, List.range_succ, List.destutter, List.destutter', sign_apply]

lemma ff_continuous : Continuous ff := by unfold ff; fun_prop
lemma ff_left_one : ff (1054 / 1000) < 0 := by norm_num [ff]
lemma ff_right_one : 0 < ff (1055 / 1000) := by norm_num [ff]
lemma ff_left_two : 0 < ff (1099 / 1000) := by norm_num [ff]
lemma ff_right_two : ff (1101 / 1000) < 0 := by norm_num [ff]
lemma ff_left_three : ff (1362 / 1000) < 0 := by norm_num [ff]
lemma ff_right_three : 0 < ff (1363 / 1000) := by norm_num [ff]

-- 笛卡兒符號法則給出正根上界；三段異號區間提供下界。
lemma ff_positive_roots_card_le :
    (ffP.roots.filter (0 < ·)).toFinset.card ≤ 3 := by
  classical
  apply (Multiset.toFinset_card_le _).trans
  rw [← Multiset.countP_eq_card_filter]
  exact ffP.roots_countP_pos_le_signVariations.trans_eq ffP_signVariations

lemma continuous_exists_zero_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ z ∈ Set.Ioo a b, f z = 0 := by
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hab.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hzero⟩
  · intro h
    subst z
    linarith
  · intro h
    subst z
    linarith

lemma ff_root_one : ∃ z ∈ Set.Ioo (1054 / 1000 : ℝ) (1055 / 1000), ff z = 0 := by
  exact continuous_exists_zero_Ioo ff_continuous (by norm_num) ff_left_one ff_right_one

lemma ff_root_two : ∃ z ∈ Set.Ioo (1099 / 1000 : ℝ) (1101 / 1000), ff z = 0 := by
  obtain ⟨z, hz, hz0⟩ := continuous_exists_zero_Ioo ff_continuous.neg
    (show (1099 / 1000 : ℝ) < 1101 / 1000 by norm_num)
    (show -ff (1099 / 1000) < 0 by linarith [ff_left_two])
    (show 0 < -ff (1101 / 1000) by linarith [ff_right_two])
  exact ⟨z, hz, neg_eq_zero.mp hz0⟩

lemma ff_root_three : ∃ z ∈ Set.Ioo (1362 / 1000 : ℝ) (1363 / 1000), ff z = 0 := by
  exact continuous_exists_zero_Ioo ff_continuous (by norm_num) ff_left_three ff_right_three

lemma ff_roots_exhaust {z₁ z₂ z₃ : ℝ}
    (h₁ : 0 < z₁) (h₂ : 0 < z₂) (h₃ : 0 < z₃)
    (hf₁ : ff z₁ = 0) (hf₂ : ff z₂ = 0) (hf₃ : ff z₃ = 0)
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    ∀ z : ℝ, 0 < z → ff z = 0 → z = z₁ ∨ z = z₂ ∨ z = z₃ := by
  classical
  intro z hz hf
  by_contra h
  push_neg at h
  have hsub : ({z, z₁, z₂, z₃} : Finset ℝ) ⊆
      (ffP.roots.filter (0 < ·)).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals simp [Polynomial.mem_roots ffP_ne_zero,
      Polynomial.IsRoot, ffP_eval, hz, hf, h₁, h₂, h₃, hf₁, hf₂, hf₃]
  have hcard : ({z, z₁, z₂, z₃} : Finset ℝ).card = 4 := by
    simp [h.1, h.2.1, h.2.2, h₁₂, h₁₃, h₂₃]
  have := (Finset.card_le_card hsub).trans ff_positive_roots_card_le
  rw [hcard] at this
  omega

lemma ff_exactly_three_positive_roots :
    ∃ z₁ z₂ z₃ : ℝ,
      z₁ ∈ Set.Ioo (1054 / 1000 : ℝ) (1055 / 1000) ∧
      z₂ ∈ Set.Ioo (1099 / 1000 : ℝ) (1101 / 1000) ∧
      z₃ ∈ Set.Ioo (1362 / 1000 : ℝ) (1363 / 1000) ∧
      ff z₁ = 0 ∧ ff z₂ = 0 ∧ ff z₃ = 0 ∧
      ∀ z : ℝ, 0 < z → ff z = 0 → z = z₁ ∨ z = z₂ ∨ z = z₃ := by
  obtain ⟨z₁, hz₁, hf₁⟩ := ff_root_one
  obtain ⟨z₂, hz₂, hf₂⟩ := ff_root_two
  obtain ⟨z₃, hz₃, hf₃⟩ := ff_root_three
  refine ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, hf₁, hf₂, hf₃, ?_⟩
  apply ff_roots_exhaust (by linarith [hz₁.1]) (by linarith [hz₂.1])
    (by linarith [hz₃.1]) hf₁ hf₂ hf₃
  · linarith [hz₁.2, hz₂.1]
  · linarith [hz₁.2, hz₃.1]
  · linarith [hz₂.2, hz₃.1]

lemma ad_pos (z : ℝ) (hz : 1054/1000 ≤ z) : 0 < ad z := by
  have he : ad z = 142163265958912898597*(z-1)^2 +
      284323294674943709109*(z-1) - 1617923164559090 := by unfold ad; ring
  rw [he]
  nlinarith [sq_nonneg (z-1)]

lemma bd_neg (z : ℝ) (hl : 1054/1000 ≤ z) (hu : z ≤ 1363/1000) : bd z < 0 := by
  let y := z - 1
  have hy : 1/20 ≤ y := by dsimp [y]; linarith
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have h2 : y / 20 ≤ y^2 := by nlinarith [mul_nonneg hy0 (show 0 ≤ y-1/20 by linarith)]
  have h3 : y^3 ≤ y^2 := by nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1-y by linarith)]
  have h4 : y^4 ≤ y^2 := by
    have ht : y^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1-y^2 by linarith)]
  have he : bd z = 396067051526388258369618400*y^4 +
      792475683909912464044066400*y^3 - 16712645104156846841311423507*y^2 +
      332569672278618997165600*y - 4505592428664153832000 := by dsimp [bd, y]; ring
  rw [he]
  nlinarith

lemma cubic_unique (p : ℕ) (t : Fin 2 → ℝ) (z u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : TwoCore.cubic p t z u = 0) (hvv : TwoCore.cubic p t z v = 0) : u = v := by
  have hc : 0 < TwoCore.C z := by unfold TwoCore.C; nlinarith [sq_nonneg (z-1/2)]
  have h : (u-v) * ((TwoCore.C z)^2 + 2*TwoCore.C z*(u+v) + (u^2+u*v+v^2)) = 0 := by
    dsimp [TwoCore.cubic] at huv hvv
    nlinarith [huv, hvv]
  have hp : 0 < (TwoCore.C z)^2 + 2*TwoCore.C z*(u+v) + (u^2+u*v+v^2) := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (ne_of_gt hp))

lemma triple_of_bijOn {X Y : Type*} {s : Set X} {t : Set Y} {f : X → Y}
    (hf : Set.BijOn f s t) (a b c : X)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : ∀ x ∈ s, x = a ∨ x = b ∨ x = c) :
    ∃ a' b' c' : Y, a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' ∧
      ∀ y, y ∈ t ↔ y = a' ∨ y = b' ∨ y = c' := by
  refine ⟨f a, f b, f c, ?_, ?_, ?_, ?_⟩
  · exact fun h => hab (hf.injOn ha hb h)
  · exact fun h => hac (hf.injOn ha hc h)
  · exact fun h => hbc (hf.injOn hb hc h)
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
      rcases he x hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact hf.mapsTo ha
      · exact hf.mapsTo hb
      · exact hf.mapsTo hc

def srSolutions : Set (ℝ × ℝ) := {zw |
  0 < zw.1 ∧ 0 ≤ zw.2 ∧
  TwoCore.cubic 6048585600 ![(5938426104 : ℝ), 179339676394 / 1629] zw.1 zw.2 = 0 ∧
  TwoCore.normResidual 6048585600 ![(5938426104 : ℝ), 179339676394 / 1629]
    ![(5938426104 : ℝ), 110159496] ![1,44] zw.1 zw.2 = 0}

def srWeights : Set (Fin 2 → ℝ) := {α |
  Core.Normalized (Core.K0 6048585600 ![(5938426104 : ℝ), 179339676394 / 1629])
    ![(5938426104 : ℝ), 110159496] ![(1 : ℝ),44] α}

noncomputable def srAlpha (zw : ℝ × ℝ) : Fin 2 → ℝ :=
  TwoCore.alpha 6048585600 ![(5938426104 : ℝ), 179339676394 / 1629]
    ![(5938426104 : ℝ), 110159496] ![1,44] zw.1 zw.2

-- 將三個純量解經由已證明的分類雙射轉為正規化權重。
lemma sr_bijective : Set.BijOn srAlpha srSolutions srWeights := by
  have h := TwoCoreAlgebraic.finite_algebraic_classification_of_all_normalized
    6048585600 ![(5938426104 : ℝ), 179339676394 / 1629]
    ![(5938426104 : ℝ), 110159496] ![1,44]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by intro i; fin_cases i <;> norm_num)
  have hr : (fun i : Fin 2 => ((![(1 : ℕ), 44] i) : ℝ)) = ![(1 : ℝ), 44] := by
    ext i
    fin_cases i <;> norm_num
  unfold srAlpha srSolutions srWeights
  simpa only [hr] using h.2


lemma sr_mem_of_root {z : ℝ} (hl : 1054/1000 ≤ z) (hu : z ≤ 1363/1000)
    (hf : ff z = 0) : (z, wn z) ∈ srSolutions := by
  have ha := ad_pos z hl
  have hb := bd_neg z hl hu
  refine ⟨by linarith, ?_, residuals_of_ff hf (ne_of_gt ha)⟩
  change 0 ≤ -bd z / (2784800 * ad z)
  exact div_nonneg (neg_nonneg.mpr hb.le) (mul_pos (by norm_num) ha).le

lemma sr_fst_inj {a b : ℝ × ℝ} (ha : a ∈ srSolutions) (hb : b ∈ srSolutions)
    (hab : a.1 = b.1) : a = b := by
  apply Prod.ext hab
  apply cubic_unique 6048585600 ![(5938426104 : ℝ), 179339676394 / 1629]
    a.1 a.2 b.2 ha.2.1 hb.2.1 ha.2.2.1
  rw [hab]
  exact hb.2.2.1

end AuxNumerics

open AuxNumerics


/-- The data of `thm:same-range-three-fixed-points`: `n₁ = 5938426104`, `n₂ = 110159496`,
`p = n₁ + n₂ = 6048585600`, `(r₁, r₂) = (1, 44)`, `t₁ = n₁`, `t₂ = n₂ h²` with `h = 3257/3258`
(so `t₂ = 179339676394/1629`). Exactly three positive weight vectors are core-normalized. -/
theorem three_normalized_weights :
    ∃ α₁ α₂ α₃ : Fin 2 → ℝ, α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧
      ∀ α : Fin 2 → ℝ,
        Core.Normalized
          (Core.K0 6048585600 ![(5938426104 : ℝ), 179339676394 / 1629])
          ![(5938426104 : ℝ), 110159496] ![(1 : ℝ), 44] α ↔
        α = α₁ ∨ α = α₂ ∨ α = α₃ := by
  obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, hf₁, hf₂, hf₃, hex⟩ :=
    ff_exactly_three_positive_roots
  have hs₁ : (z₁, wn z₁) ∈ srSolutions :=
    sr_mem_of_root hz₁.1.le (by linarith [hz₁.2]) hf₁
  have hs₂ : (z₂, wn z₂) ∈ srSolutions :=
    sr_mem_of_root (by linarith [hz₂.1]) (by linarith [hz₂.2]) hf₂
  have hs₃ : (z₃, wn z₃) ∈ srSolutions :=
    sr_mem_of_root (by linarith [hz₃.1]) hz₃.2.le hf₃
  apply triple_of_bijOn sr_bijective (z₁, wn z₁) (z₂, wn z₂) (z₃, wn z₃)
    hs₁ hs₂ hs₃
  · intro h
    have he := congrArg Prod.fst h
    dsimp at he
    linarith [hz₁.2, hz₂.1]
  · intro h
    have he := congrArg Prod.fst h
    dsimp at he
    linarith [hz₁.2, hz₃.1]
  · intro h
    have he := congrArg Prod.fst h
    dsimp at he
    linarith [hz₂.2, hz₃.1]
  · intro x hx
    have hf := ff_of_residuals hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    rcases hex x.1 hx.1 hf with h | h | h
    · exact Or.inl (sr_fst_inj hx hs₁ h)
    · exact Or.inr (Or.inl (sr_fst_inj hx hs₂ h))
    · exact Or.inr (Or.inr (sr_fst_inj hx hs₃ h))

end FixedPoints.Helpers.SameRange
