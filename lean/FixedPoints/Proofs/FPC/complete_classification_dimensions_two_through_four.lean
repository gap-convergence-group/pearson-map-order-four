import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.CorankTwo.exists_of_fixed
import FixedPoints.Cards.FPC.rank_cardinality_continuous_family
import FixedPoints.Cards.CFP.natural_domain_rank_forward_invariance
import FixedPoints.Cards.FPC.structural_description_rank_two_fixed_points
import FixedPoints.Cards.FPC.selection_coupled_fixed_point_root
import FixedPoints.Cards.FPC.six_orthogonal_repeated_point_fixed_points
import FixedPoints.Cards.FPC.twelve_nonorthogonal_two_line_fixed_points
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.FPC.every_pearson_fixed_point_arises_reconstruction
import FixedPoints.Cards.FPC.seven_four_dimensional_sign_fixed_points
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Cards.CFP.complete_three_dimensional_classification
import FixedPoints.Cards.CFP.unique_two_dimensional_fixed_point
import FixedPoints.Cards.CFP.classification_count_rank_one_fixed_points
import FixedPoints.Cards.CFP.cardinality_pearson_fixed_points
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.CFP.injective_continuous_family_four_dimensional_fixed
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four

namespace EqualFour

open Matrix

lemma paired (v : Fin 4 → ℝ) (hv : CorankTwo.Admissible v) :
    ∃ (π : Equiv.Perm (Fin 4)) (a b : ℝ),
      (fun i => v (π i)) = ![a, -a, b, -b] := by
  obtain ⟨hs, _, hc⟩ := hv
  simp only [Fin.sum_univ_succ] at hs hc
  norm_num at hs hc
  have hp : (v 0 + v 1) * (v 0 + v 2) * (v 1 + v 2) = 0 := by
    have h3 : v 3 = -(v 0 + v 1 + v 2) := by linarith
    rw [h3] at hc
    nlinarith [hc]
  rcases mul_eq_zero.mp hp with h | h
  · rcases mul_eq_zero.mp h with h | h
    · refine ⟨Equiv.refl _, v 0, v 2, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
    · refine ⟨Equiv.swap 1 2, v 0, v 1, ?_⟩
      ext i
      fin_cases i <;> norm_num [Equiv.swap_apply_def] <;> linarith
  · refine ⟨Equiv.swap 1 3, v 0, v 2, ?_⟩
    ext i
    fin_cases i <;> norm_num [Equiv.swap_apply_def] <;> linarith

lemma corank_perm (v : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    CorankTwo.R (fun i => v (π i)) = (CorankTwo.R v).submatrix π π := by
  have hm : CorankTwo.μ4 (fun i => v (π i)) = CorankTwo.μ4 v := by
    exact Equiv.sum_comp π (fun i => v i ^ 4)
  have ha : CorankTwo.α (fun i => v (π i)) = CorankTwo.α v := by
    simp only [CorankTwo.α, hm]
  ext i j
  simp [CorankTwo.R, ha, hm, submatrix_apply, onesMat, ones,
    Matrix.one_apply, π.injective.eq_iff, vecMulVec]
  ring

lemma mem_perm (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4))
    (h : R.submatrix π π ∈ FPC.A) : R ∈ FPC.A := by
  obtain ⟨u, hu, σ, hs⟩ := h
  refine ⟨u, hu, π.symm.trans σ, ?_⟩
  ext i j
  have hh := congrFun (congrFun hs (π.symm i)) (π.symm j)
  simpa [submatrix_apply] using hh

lemma scalar_params (a b : ℝ) (hn : 2 * a ^ 2 + 2 * b ^ 2 = 1) :
    let k := 16 / (7 + 8 * (a ^ 4 + b ^ 4))
    let u := Real.sqrt (1 - k * b ^ 2)
    let v := Real.sqrt (1 - k * a ^ 2)
    u ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
    v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 ∧
    u ^ 2 = 1 - k * b ^ 2 ∧ v ^ 2 = 1 - k * a ^ 2 ∧
    u * v = 3 * k / 4 - 1 ∧
    Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) = k * |a * b| := by
  dsimp only
  let k := 16 / (7 + 8 * (a ^ 4 + b ^ 4))
  let u := Real.sqrt (1 - k * b ^ 2)
  let v := Real.sqrt (1 - k * a ^ 2)
  change u ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
    v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 ∧
    u ^ 2 = 1 - k * b ^ 2 ∧ v ^ 2 = 1 - k * a ^ 2 ∧
    u * v = 3 * k / 4 - 1 ∧
    Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) = k * |a * b|
  have hs : a ^ 2 + b ^ 2 = 1 / 2 := by linarith
  have hab : 0 ≤ a ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have hden : 7 + 8 * (a ^ 4 + b ^ 4) = 9 - 16 * a ^ 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2), sq_nonneg (a ^ 2 - b ^ 2),
      congrArg (fun t : ℝ => t ^ 2) hs]
  have hd8 : 8 ≤ 7 + 8 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), congrArg (fun t : ℝ => t ^ 2) hs]
  have hd9 : 7 + 8 * (a ^ 4 + b ^ 4) ≤ 9 := by nlinarith
  have hdpos : 0 < 7 + 8 * (a ^ 4 + b ^ 4) := by linarith
  have hkpos : 0 < k := div_pos (by norm_num) hdpos
  have hkl : 16 / 9 ≤ k := (le_div_iff₀ hdpos).2 (by nlinarith)
  have hku : k ≤ 2 := (div_le_iff₀ hdpos).2 (by nlinarith)
  have hke : k * (9 - 16 * a ^ 2 * b ^ 2) = 16 := by
    rw [← hden]
    exact div_mul_cancel₀ _ (ne_of_gt hdpos)
  have ha : 0 ≤ 1 - k * a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hku) (sq_nonneg a)]
  have hb : 0 ≤ 1 - k * b ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hku) (sq_nonneg b)]
  have hu : u ^ 2 = 1 - k * b ^ 2 := Real.sq_sqrt hb
  have hv : v ^ 2 = 1 - k * a ^ 2 := Real.sq_sqrt ha
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by nlinarith [mul_nonneg hkpos.le (sq_nonneg b)]
  have hv1 : v ≤ 1 := by nlinarith [mul_nonneg hkpos.le (sq_nonneg a)]
  have hks : k * a ^ 2 + k * b ^ 2 = k / 2 := by nlinarith [congrArg (k * ·) hs]
  have hprod : u * v = 3 * k / 4 - 1 := by
    have he : (u * v) ^ 2 = (3 * k / 4 - 1) ^ 2 := by
      calc
        (u * v) ^ 2 = (1 - k * b ^ 2) * (1 - k * a ^ 2) := by rw [mul_pow, hu, hv]
        _ = (3 * k / 4 - 1) ^ 2 := by
          nlinarith only [hks, congrArg (k * ·) hke]
    nlinarith only [he, hkl, mul_nonneg hu0 hv0]
  have hu13 : 1 / 3 ≤ u := by
    nlinarith only [hprod, hkl, mul_nonneg hu0 (sub_nonneg.mpr hv1)]
  have hconic : 3 * u ^ 2 + 2 * u * v + 3 * v ^ 2 = 4 := by nlinarith only [hu, hv, hprod, hks]
  have hsqrt : Real.sqrt (12 - 8 * u ^ 2) = u + 3 * v := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by nlinarith only [hu0, hu1, sq_nonneg (u - 1)]) (by positivity)).2
    nlinarith only [hconic]
  refine ⟨⟨hu13, hu1⟩, ?_, hu, hv, hprod, ?_⟩
  · rw [hsqrt]
    ring
  · have he : (1 - u ^ 2) * (1 - v ^ 2) = (k * |a * b|) ^ 2 := by
      rw [hu, hv, mul_pow, sq_abs]
      ring
    rw [he, Real.sqrt_sq (mul_nonneg hkpos.le (abs_nonneg _))]

set_option maxHeartbeats 2000000 in
lemma paired_matrix (a b : ℝ) (hn : 2 * a ^ 2 + 2 * b ^ 2 = 1)
    (hab : a * b ≤ 0) : CorankTwo.R ![a, -a, b, -b] ∈ FPC.A := by
  let k := 16 / (7 + 8 * (a ^ 4 + b ^ 4))
  let u := Real.sqrt (1 - k * b ^ 2)
  let v := Real.sqrt (1 - k * a ^ 2)
  obtain ⟨hurange, hveq, hu, hv, huv, hw⟩ := scalar_params a b hn
  change u ∈ Set.Icc (1 / 3 : ℝ) 1 at hurange
  change v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 at hveq
  change u ^ 2 = 1 - k * b ^ 2 at hu
  change v ^ 2 = 1 - k * a ^ 2 at hv
  change u * v = 3 * k / 4 - 1 at huv
  change Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) = k * |a * b| at hw
  rw [abs_of_nonpos hab] at hw
  have hm : CorankTwo.μ4 (![a, -a, b, -b] : Fin 4 → ℝ) = 2 * (a ^ 4 + b ^ 4) := by
    simp [CorankTwo.μ4, Fin.sum_univ_succ]
    ring
  have hk : CorankTwo.α (![a, -a, b, -b] : Fin 4 → ℝ) = k := by
    rw [CorankTwo.α, hm]
    norm_num
    congr 1
    ring
  have hd : 7 + 8 * (a ^ 4 + b ^ 4) ≠ 0 := by positivity
  have hkc : k * (1 + (2 * (a ^ 4 + b ^ 4)) / 4 - 9 / 16) = 1 := by
    dsimp [k]
    field_simp
    ring
  have hkn : k * a ^ 2 + k * b ^ 2 = k / 2 := by
    nlinarith only [congrArg (k * ·) hn]
  refine ⟨u, hurange, Equiv.refl _, ?_⟩
  change CorankTwo.R ![a, -a, b, -b] = CFP.R u
  simp only [CFP.R, ← hveq, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CorankTwo.R, hk, hm, onesMat, ones, vecMulVec, Matrix.one_apply] <;>
    nlinarith only [hu, hv, huv, hkc, hkn]

lemma paired_matrix_any (a b : ℝ) (hn : 2 * a ^ 2 + 2 * b ^ 2 = 1) :
    CorankTwo.R (![a, -a, b, -b] : Fin 4 → ℝ) ∈ FPC.A := by
  by_cases hab : a * b ≤ 0
  · exact paired_matrix a b hn hab
  · apply mem_perm _ (Equiv.swap 2 3)
    rw [← corank_perm]
    have he : (fun i => (![a, -a, b, -b] : Fin 4 → ℝ) (Equiv.swap 2 3 i)) =
        ![a, -a, -b, -(-b)] := by
      ext i
      fin_cases i <;> norm_num [Equiv.swap_apply_def]
    rw [he]
    exact paired_matrix a (-b) (by nlinarith only [hn]) (by nlinarith only [hab])

lemma corank_mem (v : Fin 4 → ℝ) (hv : CorankTwo.Admissible v) :
    CorankTwo.R v ∈ FPC.A := by
  obtain ⟨π, a, b, hp⟩ := paired v hv
  have hn : ∑ i : Fin 4, ((![a, -a, b, -b] : Fin 4 → ℝ) i) ^ 2 = 1 := by
    rw [← hp]
    exact (Equiv.sum_comp π (fun i => v i ^ 2)).trans hv.2.1
  norm_num [Fin.sum_univ_succ] at hn
  apply mem_perm _ π
  rw [← corank_perm, hp]
  exact paired_matrix_any a b (by linarith only [hn])

theorem classification :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
  (R.PosSemidef ∧
    (∀ i : Fin 4, R i i = 1) ∧
    R.rank = 2 ∧
    (∀ i : Fin 4, 0 < rowLen R i) ∧
    EqualRowLengths R ∧
    R * H 4 * R = D R * R * D R) ↔
  R ∈ FPC.A := by
  intro R
  constructor
  · rintro ⟨hpos, hdiag, hrank, hlen, heq, hfix⟩
    have hnat : NaturalDomain R := by
      have hsets := (CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.1
      exact (Set.ext_iff.mp hsets R).mp ⟨hpos, hdiag, hlen⟩
    obtain ⟨v, hv, rfl⟩ := CorankTwo.exists_of_fixed (by norm_num) R
      ⟨hnat, hfix⟩ hrank heq
    exact corank_mem v hv
  · intro h
    obtain ⟨hr, hf, hd, he⟩ :=
      (FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 R h
    exact ⟨hf.1.1, hf.1.2.1, hr, hd, he, hf.2⟩

end EqualFour

namespace UnequalFour

open Matrix
open scoped BigOperators

def sg (s : Fin 4 → Bool) (i : Fin 4) : ℤ := if s i then 1 else -1
def cnt (g : Fin 4 → Fin 2) (a : Fin 2) : ℕ :=
  (Finset.univ.filter (fun i => g i = a)).card
def sm (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (a : Fin 2) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = a), sg s i
def wt (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (a : Fin 2) : ℤ :=
  4 * (cnt g a : ℤ) - sm g s a ^ 2
def ac (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (i j : Fin 4) : ℤ :=
  if g i = g j then sg s i * sg s j else 0
def bc (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (i j : Fin 4) : ℤ :=
  if g i = g j then 0 else sg s i * sg s j
def qz : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,-1,0,0; -1,1,0,0; 0,0,1,1; 0,0,1,1]
def wz0 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,0; 0,1,1,-1; 0,1,1,-1; 0,-1,-1,1]
def wz1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,1,-1; 1,0,0,0; 1,0,0,0; -1,0,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumeration : ∀ (g : Fin 4 → Fin 2) (s : Fin 4 → Bool),
    0 < cnt g 0 → 0 < cnt g 1 →
    (∃ i j, g i = g j ∧ s i = true ∧ s j = false) →
    wt g s 0 ≠ wt g s 1 →
    (sm g s 0 * sm g s 1 = 0 ∧
      ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧ ∀ i j, ac g s i j = qz (π i) (π j)) ∨
    ((wt g s 0 = 3 ∧ wt g s 1 = 11 ∨ wt g s 0 = 11 ∧ wt g s 1 = 3) ∧
      (sm g s 0 * sm g s 1 = 1 ∨ sm g s 0 * sm g s 1 = -1) ∧
      ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧ ∀ i j,
        ac g s i j = wz0 (π i) (π j) ∧
        sm g s 0 * sm g s 1 * bc g s i j = wz1 (π i) (π j)) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

lemma coupled_unique
    (hroot : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
    (q : ℝ) (hq : 0 < q ∧ q < 1 ∧
      (1 / 4 : ℝ) = q / (1 + q ^ 2) *
        (7 / 2 - Real.sqrt 2 * Real.sqrt (1 - q ^ 2))) : q = FPC.cStar := by
  have hu := (FPC.structural_description_rank_two_fixed_points 4 (by norm_num)).2.2
    1 3 (![0,1,1,1] : Fin 4 → Fin 2) (![1,1,1,-1] : Fin 4 → ℤ)
    1 1 (3/4) (11/4) (1/4) (Real.sqrt 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
    (by intro i; fin_cases i <;> simp)
    (by exact ⟨1, 3, by decide, by decide, by decide⟩)
    (by norm_num [Finset.sum_filter, Fin.sum_univ_succ])
    (by norm_num [Finset.sum_filter, Fin.sum_univ_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at hu
  obtain ⟨r, ⟨hl, hh⟩, hp⟩ := hroot.exists
  obtain ⟨⟨hr0, hr1⟩, he, hrs⟩ :=
    (FPC.selection_coupled_fixed_point_root hroot).2 r hl hh hp
  have hr : (1/4 : ℝ) = r / (1+r^2) *
      (7/2 - Real.sqrt 2 * Real.sqrt (1-r^2)) := by
    have hn : 1+r^2 ≠ 0 := by positivity
    field_simp
    nlinarith [he]
  exact (hu.unique hq ⟨hr0, hr1, hr⟩).trans hrs

lemma gram_entries (R : Matrix (Fin 4) (Fin 4) ℝ)
    (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (a b : Fin 2 → ℝ) (c : ℝ)
    (x : Matrix (Fin 4) (Fin 2) ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : a ⬝ᵥ b = c)
    (hx : ∀ i, x i = (sg s i : ℝ) • (if g i = 0 then a else b))
    (hR : ∀ i j, R i j = x i ⬝ᵥ x j) :
    ∀ i j, R i j = (ac g s i j : ℝ) + (bc g s i j : ℝ) * c := by
  intro i j
  rw [hR, hx, hx, smul_dotProduct, dotProduct_smul]
  have hba : b ⬝ᵥ a = c := by rw [dotProduct_comm, hc]
  by_cases hi : g i = 0 <;> by_cases hj : g j = 0
  · simp [ac, bc, hi, hj, ha]
  · have hj1 : g j = 1 := by omega
    simp [ac, bc, hi, hj1, hc, mul_assoc]
  · have hi1 : g i = 1 := by omega
    simp [ac, bc, hi1, hj, hba, mul_assoc]
  · have hi1 : g i = 1 := by omega
    have hj1 : g j = 1 := by omega
    simp [ac, bc, hi1, hj1, hb]

lemma qz_cast (i j : Fin 4) : (qz i j : ℝ) = FPC.Q i j := by
  fin_cases i <;> fin_cases j <;> norm_num [qz, FPC.Q]
lemma wz_cast (c : ℝ) (i j : Fin 4) :
    (wz0 i j : ℝ) + (wz1 i j : ℝ) * c = FPC.W c i j := by
  fin_cases i <;> fin_cases j <;> norm_num [wz0, wz1, FPC.W]

lemma classify
    (hroot : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hfixed : R ∈ FixedPointSet 4) (hd : ∀ i, 0 < rowLen R i)
    (hrank : R.rank = 2) (huneq : ¬ EqualRowLengths R) :
    R ∈ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) := by
  classical
  obtain ⟨n₁,n₂,g,σ,m₁,m₂,α,β,γ,k, hn₁,hn₂,hn,hg₁,hg₂,hσ,hmix,
    hm₁,hm₂,hα,hβ,hγ,hk,hneq,a,b,c,x,ha,hb,hc,hcouple,hx,hGram⟩ :=
    ((FPC.structural_description_rank_two_fixed_points 4 (by norm_num)).2.1 R).mp
      ⟨hfixed, hd, hrank, huneq⟩
  let s : Fin 4 → Bool := fun i => decide (σ i = 1)
  have hs : σ = sg s := by
    funext i
    rcases hσ i with hi | hi <;> simp [sg, s, hi]
  rw [hs] at hm₁ hm₂ hmix hx
  change cnt g 0 = n₁ at hg₁
  change cnt g 1 = n₂ at hg₂
  change m₁ = sm g s 0 at hm₁
  change m₂ = sm g s 1 at hm₂
  have hw0 : (wt g s 0 : ℝ) = 4 * α := by
    simp only [wt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_pow, hg₁, ← hm₁]
    rw [hα]
    ring
  have hw1 : (wt g s 1 : ℝ) = 4 * β := by
    simp only [wt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_pow, hg₂, ← hm₂]
    rw [hβ]
    ring
  have hwi : wt g s 0 ≠ wt g s 1 := by
    intro he
    have hh := congrArg (fun z : ℤ => (z : ℝ)) he
    rw [hw0, hw1] at hh
    exact hneq (by linarith)
  have hmixed : ∃ i j, g i = g j ∧ s i = true ∧ s j = false := by
    obtain ⟨i,j,hij,hi,hj⟩ := hmix
    refine ⟨i,j,hij,?_,?_⟩
    · cases hsi : s i <;> simp [sg, hsi] at hi ⊢
    · cases hsj : s j <;> simp [sg, hsj] at hj ⊢
  have hentries := gram_entries R g s a b c x ha hb hc hx hGram
  have hprod : ((sm g s 0 * sm g s 1 : ℤ) : ℝ) = 4 * γ := by
    push_cast
    rw [← hm₁, ← hm₂, hγ]
    ring
  rcases enumeration g s (by omega) (by omega) hmixed hwi with hQ | hW
  · obtain ⟨hm,π,hπ,hA⟩ := hQ
    have hγ0 : γ = 0 := by rw [hm] at hprod; norm_num at hprod; linarith
    have hc0 : c = 0 := by
      rcases hcouple with hh | ⟨hh, _⟩
      · exact hh.2
      · exact (hh hγ0).elim
    left
    refine ⟨Equiv.ofBijective π hπ, ?_⟩
    ext i j
    simpa only [hentries i j, hc0, mul_zero, add_zero, hA,
      Matrix.submatrix_apply, Equiv.ofBijective_apply] using qz_cast (π i) (π j)
  · obtain ⟨hw, hm, π, hπ, hAB⟩ := hW
    have hab : α + β = 7/2 ∧ α*β - γ^2 = 2 := by
      rcases hw with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
        rw [h0] at hw0 <;> rw [h1] at hw1 <;> norm_num at hw0 hw1
      all_goals
        rcases hm with hm | hm <;> rw [hm] at hprod <;> norm_num at hprod
        all_goals constructor <;> nlinarith
    have habs : |γ| = 1/4 := by
      rcases hm with hm | hm <;> rw [hm] at hprod <;> norm_num at hprod
      · rw [abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_neg (by linarith)]
        linarith
    have hγne : γ ≠ 0 := by intro he; simp [he] at habs
    rcases hcouple with ⟨he,_⟩ | ⟨_,q,hq0,hq1,hq,hcq⟩
    · exact (hγne he).elim
    · have hqs : q = FPC.cStar := by
        apply coupled_unique hroot q
        refine ⟨hq0,hq1,?_⟩
        simpa only [habs, hk, hab.1, hab.2] using hq
      right
      refine ⟨Equiv.ofBijective π hπ, ?_⟩
      ext i j
      have hA := congrArg (fun z : ℤ => (z : ℝ)) (hAB i j).1
      have hB := congrArg (fun z : ℤ => (z : ℝ)) (hAB i j).2
      push_cast at hB
      have hprod' : (sm g s 0 : ℝ) * (sm g s 1 : ℝ) = 4*γ := by
        exact_mod_cast hprod
      rw [hprod'] at hB
      change R i j = FPC.W FPC.cStar (π i) (π j)
      rw [hentries, hcq, habs, ← hqs, ← wz_cast, ← hA, ← hB]
      ring

lemma rowLen_perm (A : Matrix (Fin 4) (Fin 4) ℝ)
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rowLen (A.submatrix π π) i = rowLen A (π i) := by
  have hH : (H 4).submatrix π π = H 4 := by
    ext i j
    simp [H, onesMat, Matrix.one_apply]
  have hm : A.submatrix π π * H 4 * A.submatrix π π =
      (A * H 4 * A).submatrix π π := by
    calc
      _ = A.submatrix π π * (H 4).submatrix π π * A.submatrix π π := by rw [hH]
      _ = _ := by simp only [Matrix.submatrix_mul_equiv]
  simp only [rowLen, rowLenSq, hm, Matrix.submatrix_apply]

lemma Q_unequal (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ FPC.Orb FPC.Q) : ¬ EqualRowLengths R := by
  obtain ⟨π, rfl⟩ := hR
  intro he
  have h := he (π.symm 0) (π.symm 2)
  simp only [rowLen_perm, Equiv.apply_symm_apply] at h
  have h0 : rowLen FPC.Q 0 = Real.sqrt 2 := by
    norm_num [rowLen, rowLenSq, FPC.Q, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.vecMul, dotProduct]
  have h2 : rowLen FPC.Q 2 = 1 := by
    norm_num [rowLen, rowLenSq, FPC.Q, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.vecMul, dotProduct]
    norm_num [Finset.filter_singleton]
  rw [h0, h2] at h
  have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h] at hh
  norm_num at hh

end UnequalFour


set_option maxHeartbeats 2000000

def signs (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {R | ∃ s : Fin p → ℝ, (∀ i, s i = -1 ∨ s i = 1) ∧
    s ≠ ones p ∧ s ≠ -ones p ∧ R = vecMulVec s s}

lemma fixed_iff {p : ℕ} (hp : 1 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ) :
    R ∈ FixedPointSet p ↔ NaturalDomain R ∧ pearson R = R := by
  constructor
  · rintro ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    have hd := FixedPoints.Goal.every_d_i_is_positive_on p hp R hdom
    ext i j
    simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [heq]
    simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc,
      ne_of_gt (hd i), ne_of_gt (hd j)]
  · rintro ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    have hd := FixedPoints.Goal.every_d_i_is_positive_on p hp R hdom
    ext i j
    have hij := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) heq
    simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp [ne_of_gt (hd i), ne_of_gt (hd j)] at hij
    nlinarith only [hij]

lemma signs_iff {p : ℕ} (hp : 2 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ) :
    R ∈ signs p ↔ R ∈ FixedPointSet p ∧ R.rank = 1 := by
  have hc := CFP.classification_count_rank_one_fixed_points p hp
  constructor
  · rintro ⟨s, hs, hp', hm, rfl⟩
    have hmix : (∃ i, s i = -1) ∧ (∃ i, s i = 1) := by
      constructor
      · by_contra h
        push Not at h
        apply hp'
        funext i
        exact (hs i).resolve_left (h i)
      · by_contra h
        push Not at h
        apply hm
        funext i
        exact (hs i).resolve_right (h i)
    have hdom := (hc.2.1 s hs).1.mpr hmix
    exact ⟨(fixed_iff (by omega) _).mpr ⟨hdom, (hc.2.1 s hs).2 hdom⟩,
      ((hc.1 _).mpr ⟨s, hs, rfl⟩).2.2⟩
  · rintro ⟨hf, hr⟩
    obtain ⟨s, hs, he⟩ := (hc.1 R).mp ⟨hf.1.1, hf.1.2.1, hr⟩
    refine ⟨s, hs, ?_, ?_, he⟩
    · intro h
      apply hf.1.2.2
      rw [he, h]
      ext i j
      simp [vecMulVec, ones, onesMat]
    · intro h
      apply hf.1.2.2
      rw [he, h]
      ext i j
      simp [vecMulVec, ones, onesMat]

lemma classification_two : FixedPointSet 2 = signs 2 ∧
    signs 2 = {(!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)} := by
  have hf : FixedPointSet 2 = signs 2 := by
    ext R
    rw [signs_iff (by norm_num)]
    exact ⟨fun h => ⟨h, (CFP.unique_two_dimensional_fixed_point R).1
      ((fixed_iff (by norm_num) R).mp h)⟩, And.left⟩
  refine ⟨hf, ?_⟩
  rw [← hf]
  ext R
  exact (fixed_iff (by norm_num) R).trans (CFP.unique_two_dimensional_fixed_point R).2

lemma classification_three : FixedPointSet 3 =
    signs 3 ∪ {R | ∃ π : Equiv.Perm (Fin 3),
      R = (!![1,-1,0; -1,1,0; 0,0,1] : Matrix (Fin 3) (Fin 3) ℝ).submatrix π π} ∪
    {(3/2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1/2 : ℝ) • onesMat 3} := by
  have ht : (3/2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1/2 : ℝ) • onesMat 3 =
      !![1,-1/2,-1/2; -1/2,1,-1/2; -1/2,-1/2,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, onesMat]
  ext R
  rw [fixed_iff (by norm_num), (CFP.complete_three_dimensional_classification R).1, ht]
  have hs : R ∈ signs 3 → R.rank = 1 := fun h =>
    ((signs_iff (by norm_num) R).mp h).2
  change (R.rank = 1 ∧ R ∈ signs 3) ∨ _ ∨ _ ↔ (R ∈ signs 3 ∨ _) ∨ _
  tauto

lemma small_counts : (FixedPointSet 2).ncard = 1 ∧ (FixedPointSet 3).ncard = 7 := by
  constructor
  · rw [classification_two.1, classification_two.2]
    exact Set.ncard_singleton _
  · have h := (CFP.cardinality_pearson_fixed_points 3 (by norm_num)).2.1 rfl
    have hn := congrArg Cardinal.toNat h
    simpa [← Nat.card_coe_set_eq, Nat.card] using hn

abbrev RootCondition : Prop := ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
  33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0

lemma classification_four (hc : RootCondition) :
    FixedPointSet 4 = FPC.A ∪ signs 4 ∪ FPC.Orb FPC.Q ∪
      FPC.Orb (FPC.W FPC.cStar) ∪ {FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V := by
  ext R
  constructor
  · intro hf
    obtain ⟨hlo, hhi, _, hd, _⟩ :=
      (FPC.every_pearson_fixed_point_arises_reconstruction 4 (by norm_num)).1 R hf
    have hr : R.rank = 1 ∨ R.rank = 2 ∨ R.rank = 3 := by omega
    rcases hr with hr | hr | hr
    · have hs := (signs_iff (by norm_num) R).mpr ⟨hf, hr⟩
      simp only [Set.mem_union, Set.mem_singleton_iff]
      tauto
    · by_cases he : EqualRowLengths R
      · have ha := (EqualFour.classification R).mp
          ⟨hf.1.1, hf.1.2.1, hr, hd, he, hf.2⟩
        simp only [Set.mem_union, Set.mem_singleton_iff]
        tauto
      · have ha := UnequalFour.classify hc R hf hd hr he
        simp only [Set.mem_union, Set.mem_singleton_iff] at ha ⊢
        tauto
    · have ha := (FPC.four_dimensional_rank_three_classification R).mp
        ⟨hf.1.1, hf.1.2.1, hr, hd, hf.2⟩
      simp only [Set.mem_union, Set.mem_singleton_iff] at ha ⊢
      tauto
  · intro h
    rcases h with (((((ha | hs) | hq) | hw) | ht) | hu) | hv
    · exact ((FPC.rank_cardinality_continuous_family (by norm_num)).2 R ha).2.1
    · exact ((signs_iff (by norm_num) R).mp hs).1
    · exact ((FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).2 R hq).1
    · exact ((FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hc).2 R hw).1
    · have he : R = FPC.T := ht
      subst R
      exact (FPC.tetrahedral_fixed_point (by norm_num)).2.1
    · exact ((FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2 R hu).2.1
    · exact ((FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 R hv).1

lemma cStar_bounds (hc : RootCondition) : 0 < FPC.cStar ∧ FPC.cStar < 1 := by
  obtain ⟨c, ⟨hl, hu⟩, hp⟩ := hc.exists
  obtain ⟨h, _, he⟩ := (FPC.selection_coupled_fixed_point_root hc).2 c hl hu hp
  simpa only [he] using h

lemma orbit_entry (M R : Matrix (Fin 4) (Fin 4) ℝ) (h : R ∈ FPC.Orb M)
    (i j : Fin 4) : ∃ a b, R a b = M i j := by
  obtain ⟨π, rfl⟩ := h
  exact ⟨π.symm i, π.symm j, by simp⟩

lemma orbit_forall (M R : Matrix (Fin 4) (Fin 4) ℝ) (P : ℝ → Prop)
    (h : R ∈ FPC.Orb M) (hM : ∀ i j, P (M i j)) : ∀ i j, P (R i j) := by
  obtain ⟨π, rfl⟩ := h
  exact fun i j => hM (π i) (π j)

lemma disjoint_Q_W (hc : RootCondition) : Disjoint (FPC.Orb FPC.Q) (FPC.Orb (FPC.W FPC.cStar)) := by
  apply Set.disjoint_left.mpr
  intro R hq hw
  obtain ⟨i,j,he⟩ := orbit_entry _ R hq 0 2
  have hb := cStar_bounds hc
  have hn : ∀ i j, FPC.W FPC.cStar i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.W, ne_of_gt hb.1]
  exact orbit_forall _ R (· ≠ 0) hw hn i j (by simpa [FPC.Q] using he)

lemma disjoint_T_U : Disjoint ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)) (FPC.Orb FPC.U) := by
  apply Set.disjoint_left.mpr
  rintro R rfl hu
  obtain ⟨i,j,h⟩ := orbit_entry _ _ hu 0 3
  fin_cases i <;> fin_cases j <;> norm_num [FPC.T, FPC.U, Matrix.one_apply, onesMat] at h

lemma disjoint_T_V : Disjoint ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)) (FPC.Orb FPC.V) := by
  apply Set.disjoint_left.mpr
  rintro R rfl hv
  obtain ⟨i,j,h⟩ := orbit_entry _ _ hv 0 2
  fin_cases i <;> fin_cases j <;> norm_num [FPC.T, FPC.V, Matrix.one_apply, onesMat] at h

lemma disjoint_U_V : Disjoint (FPC.Orb FPC.U) (FPC.Orb FPC.V) := by
  apply Set.disjoint_left.mpr
  intro R hu hv
  obtain ⟨i,j,he⟩ := orbit_entry _ R hv 0 1
  have hn : ∀ i j, FPC.U i j ≠ -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.U]
  exact orbit_forall _ R (· ≠ -1) hu hn i j (by simpa [FPC.V] using he)

lemma disjoint_of_rank (S T : Set (Matrix (Fin 4) (Fin 4) ℝ)) (a b : ℕ)
    (hS : ∀ R ∈ S, R.rank = a) (hT : ∀ R ∈ T, R.rank = b) (hab : a ≠ b) :
    Disjoint S T := Set.disjoint_left.mpr fun R hs ht => hab ((hS R hs).symm.trans (hT R ht))

lemma all_disjoint (hc : RootCondition) : List.Pairwise Disjoint
    [FPC.A, signs 4, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar),
      {FPC.T}, FPC.Orb FPC.U, FPC.Orb FPC.V] := by
  have hA : ∀ R ∈ FPC.A, R.rank = 2 := fun R h =>
    ((FPC.rank_cardinality_continuous_family (by norm_num)).2 R h).1
  have hS : ∀ R ∈ signs 4, R.rank = 1 := fun R h => ((signs_iff (by norm_num) R).mp h).2
  have hQ : ∀ R ∈ FPC.Orb FPC.Q, R.rank = 2 := fun R h =>
    ((FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).2 R h).2.2.1
  have hW : ∀ R ∈ FPC.Orb (FPC.W FPC.cStar), R.rank = 2 := fun R h =>
    ((FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hc).2 R h).2.1
  have hT : ∀ R ∈ ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)), R.rank = 3 := by
    rintro R rfl
    exact (FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1
  have hU : ∀ R ∈ FPC.Orb FPC.U, R.rank = 3 := fun R h =>
    ((FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2 R h).1
  have hV : ∀ R ∈ FPC.Orb FPC.V, R.rank = 3 := fun R h =>
    ((FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 R h).2.2.1
  have hAQ : Disjoint FPC.A (FPC.Orb FPC.Q) := by
    apply Set.disjoint_left.mpr
    intro R ha hq
    exact UnequalFour.Q_unequal R hq
      ((FPC.rank_cardinality_continuous_family (by norm_num)).2 R ha).2.2.2
  have hAW : Disjoint FPC.A (FPC.Orb (FPC.W FPC.cStar)) := by
    apply Set.disjoint_left.mpr
    intro R ha hw
    exact ((FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hc).2 R hw).2.2.2.1
      ((FPC.rank_cardinality_continuous_family (by norm_num)).2 R ha).2.2.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, forall_false, implies_true, List.Pairwise.nil, and_true]
  exact ⟨⟨disjoint_of_rank _ _ 2 1 hA hS (by decide), hAQ, hAW,
    disjoint_of_rank _ _ 2 3 hA hT (by decide),
    disjoint_of_rank _ _ 2 3 hA hU (by decide), disjoint_of_rank _ _ 2 3 hA hV (by decide)⟩,
    ⟨⟨disjoint_of_rank _ _ 1 2 hS hQ (by decide), disjoint_of_rank _ _ 1 2 hS hW (by decide),
      disjoint_of_rank _ _ 1 3 hS hT (by decide), disjoint_of_rank _ _ 1 3 hS hU (by decide),
      disjoint_of_rank _ _ 1 3 hS hV (by decide)⟩,
    ⟨⟨disjoint_Q_W hc, disjoint_of_rank _ _ 2 3 hQ hT (by decide),
      disjoint_of_rank _ _ 2 3 hQ hU (by decide), disjoint_of_rank _ _ 2 3 hQ hV (by decide)⟩,
    ⟨⟨disjoint_of_rank _ _ 2 3 hW hT (by decide),
      disjoint_of_rank _ _ 2 3 hW hU (by decide), disjoint_of_rank _ _ 2 3 hW hV (by decide)⟩,
    ⟨⟨disjoint_T_U, disjoint_T_V⟩, disjoint_U_V⟩⟩⟩⟩⟩


lemma fold_disjoint {α : Type*} (S : Set α) (l : List (Set α))
    (h : ∀ T ∈ l, Disjoint S T) : Disjoint S (l.foldr (· ∪ ·) ∅) := by
  induction l with
  | nil => simp
  | cons T l ih =>
    simp only [List.foldr_cons, Set.disjoint_union_right]
    exact ⟨h T (by simp), ih (fun U hU => h U (by simp [hU]))⟩

lemma fold_finite_ncard {α : Type*} (l : List (Set α))
    (hp : l.Pairwise Disjoint) (hf : ∀ S ∈ l, S.Finite) :
    (l.foldr (· ∪ ·) ∅).Finite ∧
    (l.foldr (· ∪ ·) ∅).ncard = (l.map Set.ncard).sum := by
  induction l with
  | nil => simp
  | cons S l ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨ht, hn⟩ := ih hp (fun T hT => hf T (by simp [hT]))
    have hs := hf S (by simp)
    refine ⟨hs.union ht, ?_⟩
    simpa only [List.foldr_cons, List.map_cons, List.sum_cons, hn] using
      Set.ncard_union_eq (fold_disjoint S l hd) hs ht

abbrev parts : List (Set (Matrix (Fin 4) (Fin 4) ℝ)) :=
  [signs 4, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar), {FPC.T}, FPC.Orb FPC.U, FPC.Orb FPC.V]

lemma individual_counts (hc : RootCondition) :
    (signs 4).ncard = 7 ∧ (FPC.Orb FPC.Q).ncard = 6 ∧
    (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
    ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 ∧
    (FPC.Orb FPC.U).ncard = 4 ∧ (FPC.Orb FPC.V).ncard = 6 := by
  exact ⟨(FPC.seven_four_dimensional_sign_fixed_points (by norm_num) (signs 4) rfl).1,
    (FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).1,
    (FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hc).1,
    Set.ncard_singleton _,
    (FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).1,
    (FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).1⟩

lemma finite_part (hc : RootCondition) :
    (parts.foldr (· ∪ ·) ∅).Finite ∧ (parts.foldr (· ∪ ·) ∅).ncard = 36 := by
  obtain ⟨hs,hq,hw,ht,hu,hv⟩ := individual_counts hc
  have hf : ∀ S ∈ parts, S.Finite := by
    intro S h
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply Set.finite_of_ncard_ne_zero <;> omega
  obtain ⟨hfin, hn⟩ := fold_finite_ncard parts (all_disjoint hc).tail hf
  refine ⟨hfin, ?_⟩
  simpa [parts, hs, hq, hw, ht, hu, hv] using hn

lemma four_union (hc : RootCondition) :
    FixedPointSet 4 = FPC.A ∪ parts.foldr (· ∪ ·) ∅ := by
  rw [classification_four hc]
  simp only [parts, List.foldr_cons, List.foldr_nil, Set.union_empty, Set.union_assoc]

lemma four_difference (hc : RootCondition) :
    FixedPointSet 4 \ FPC.A = parts.foldr (· ∪ ·) ∅ := by
  have hd := fold_disjoint FPC.A parts (List.pairwise_cons.mp (all_disjoint hc)).1
  rw [four_union hc]
  ext R
  simp only [Set.mem_sdiff, Set.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun h => ⟨Or.inr h, fun ha => Set.disjoint_left.mp hd ha h⟩⟩

lemma compact_A : IsCompact FPC.A := by
  have he : FPC.A = ⋃ π : Equiv.Perm (Fin 4),
      (fun u => (CFP.R u).submatrix π π) '' Set.Icc (1/3 : ℝ) 1 := by
    ext R
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨u, hu, π, he⟩
      exact ⟨π, u, hu, he.symm⟩
    · rintro ⟨π, u, hu, he⟩
      exact ⟨u, hu, π, he.symm⟩
  rw [he]
  apply isCompact_iUnion
  intro π
  apply isCompact_Icc.image_of_continuousOn
  have hcont := (CFP.injective_continuous_family_four_dimensional_fixed 1
    (by norm_num : (1 : ℝ) ∈ Set.Icc (1/3 : ℝ) 1)).2.2.2.2.1
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact continuousOn_pi.mp (continuousOn_pi.mp hcont (π i)) (π j)

lemma isolated_finite_part (hc : RootCondition) :
    ∀ R ∈ FixedPointSet 4 \ FPC.A,
      ∃ ε > (0 : ℝ), ∀ R' ∈ FixedPointSet 4,
        (∀ i j, |R' i j - R i j| < ε) → R' = R := by
  intro R hR
  letI := Matrix.normedAddCommGroup (m := Fin 4) (n := Fin 4) (α := ℝ)
  have hopen : IsOpen (FPC.A ∪ (parts.foldr (· ∪ ·) ∅ \ {R}))ᶜ :=
    (compact_A.isClosed.union (finite_part hc).1.sdiff.isClosed).isOpen_compl
  have hmem : R ∈ (FPC.A ∪ (parts.foldr (· ∪ ·) ∅ \ {R}))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    simp only [hR.2, false_or, not_true_eq_false, and_false, not_false_eq_true]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen R hmem
  refine ⟨ε, hε, ?_⟩
  intro R' hf hdist
  have hball : R' ∈ Metric.ball R ε := by
    apply (dist_pi_lt_iff hε).mpr
    intro i
    apply (dist_pi_lt_iff hε).mpr
    intro j
    simpa only [Real.dist_eq] using hdist i j
  have hn := hb hball
  rw [four_union hc] at hf
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hf hn
  tauto

theorem solution :
    ∀ (_hcStar : ∃! c : ℝ,
    (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
  (fun S : (p : ℕ) → Set (Matrix (Fin p) (Fin p) ℝ) =>
    FixedPointSet 2 = S 2 ∧
    S 2 = { (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) } ∧
    FixedPointSet 3 =
      S 3 ∪
        {R | ∃ π : Equiv.Perm (Fin 3),
          R = (!![1, -1, 0; -1, 1, 0; 0, 0, 1] :
            Matrix (Fin 3) (Fin 3) ℝ).submatrix π π} ∪
        { (3 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          (1 / 2 : ℝ) • onesMat 3 } ∧
    FixedPointSet 4 =
      FPC.A ∪ S 4 ∪ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) ∪
        {FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V ∧
    (FixedPointSet 2).ncard = 1 ∧
    (FixedPointSet 3).ncard = 7 ∧
    List.Pairwise Disjoint
      [FPC.A, S 4, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar),
        {FPC.T}, FPC.Orb FPC.U, FPC.Orb FPC.V] ∧
    (FixedPointSet 4 \ FPC.A).ncard = 36 ∧
    (∀ R ∈ FixedPointSet 4 \ FPC.A,
      ∃ ε > (0 : ℝ), ∀ R' ∈ FixedPointSet 4,
        (∀ i j, |R' i j - R i j| < ε) → R' = R) ∧
    (S 4).ncard = 7 ∧
    (FPC.Orb FPC.Q).ncard = 6 ∧
    (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
    ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 ∧
    (FPC.Orb FPC.U).ncard = 4 ∧
    (FPC.Orb FPC.V).ncard = 6)
  (fun p => {R | ∃ s : Fin p → ℝ,
    (∀ i, s i = -1 ∨ s i = 1) ∧ s ≠ ones p ∧ s ≠ -ones p ∧
      R = vecMulVec s s}) := by
  intro hcStar
  refine ⟨classification_two.1, classification_two.2, classification_three,
    classification_four hcStar, small_counts.1, small_counts.2,
    all_disjoint hcStar, ?_, isolated_finite_part hcStar, individual_counts hcStar⟩
  rw [four_difference hcStar]
  exact (finite_part hcStar).2

end FixedPoints.Proofs.FPC.complete_classification_dimensions_two_through_four
