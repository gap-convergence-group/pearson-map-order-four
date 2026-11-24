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
import FixedPoints.Cards.FPC.seven_four_dimensional_sign_fixed_points
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Cards.FPC.four_dimensional_rank_three_classification
import FixedPoints.Cards.FPC.every_pearson_fixed_point_arises_reconstruction
import FixedPoints.Cards.CFP.classification_count_rank_one_fixed_points
import FixedPoints.Cards.CFP.injective_continuous_family_four_dimensional_fixed
open Matrix
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.complete_four_dimensional_fixed_point_classification

namespace EqualRankTwo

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

theorem characterization :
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


end EqualRankTwo

namespace UnequalRankTwo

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

theorem characterization :
    ∀ (_hroot : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
  (R : Matrix (Fin 4) (Fin 4) ℝ),
  (R.PosSemidef ∧
    (∀ i : Fin 4, R i i = 1) ∧
    R.rank = 2 ∧
    (∀ i : Fin 4, 0 < rowLen R i) ∧
    R * H 4 * R = D R * R * D R ∧
    ¬ EqualRowLengths R) ↔
  R ∈ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) := by
  intro hroot R
  constructor
  · rintro ⟨hp, hdiag, hr, hd, heq, huneq⟩
    have hn : R ≠ onesMat 4 := by
      intro hh
      have hz := hd 0
      rw [hh] at hz
      norm_num [rowLen, rowLenSq, onesMat, H, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply, Matrix.vecMul, dotProduct] at hz
    exact classify hroot R ⟨⟨hp,hdiag,hn⟩,heq⟩ hd hr huneq
  · intro hR
    rcases hR with hQ | hW
    · obtain ⟨hf, hd, hr, _⟩ :=
        (FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).2 R hQ
      exact ⟨hf.1.1,hf.1.2.1,hr,hd,hf.2,Q_unequal R hQ⟩
    · obtain ⟨hf, hr, hd, hu, _⟩ :=
        (FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hroot).2 R hW
      exact ⟨hf.1.1,hf.1.2.1,hr,hd,hf.2,hu⟩


end UnequalRankTwo

def signs : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | ∃ s : Fin 4 → ℝ, (∀ i, s i = -1 ∨ s i = 1) ∧
    s ≠ ones 4 ∧ s ≠ -ones 4 ∧ M = vecMulVec s s}

def isolatedPart : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  signs ∪ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) ∪
    {FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V

set_option maxHeartbeats 2000000 in
lemma classification
    (hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0) :
    FixedPointSet 4 = FPC.A ∪ isolatedPart := by
  have hA := (FPC.rank_cardinality_continuous_family (by norm_num)).2
  have hS := (FPC.seven_four_dimensional_sign_fixed_points (by norm_num) signs rfl).2
  have hQ := (FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).2
  have hW := (FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hc).2
  have hT := (FPC.tetrahedral_fixed_point (by norm_num)).2.1
  have hU := (FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2
  have hV := (FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2
  ext R
  constructor
  · intro hR
    obtain ⟨hrlo, hrhi, _, hd, _⟩ :=
      (FPC.every_pearson_fixed_point_arises_reconstruction 4 (by norm_num)).1 R hR
    have hr : R.rank = 1 ∨ R.rank = 2 ∨ R.rank = 3 := by omega
    rcases hr with hr | hr | hr
    · obtain ⟨s, hs, he⟩ :=
        ((CFP.classification_count_rank_one_fixed_points 4 (by norm_num)).1 R).mp
          ⟨hR.1.1, hR.1.2.1, hr⟩
      have hn : s ≠ ones 4 ∧ s ≠ -ones 4 := by
        constructor <;> intro h <;> apply hR.1.2.2 <;>
          rw [he, h] <;> ext i j <;> simp [vecMulVec, ones, onesMat]
      have hmem : R ∈ signs := ⟨s, hs, hn.1, hn.2, he⟩
      exact Or.inr (by simp only [isolatedPart, Set.mem_union] at *; tauto)
    · by_cases hEq : EqualRowLengths R
      · exact Or.inl ((EqualRankTwo.characterization R).mp
          ⟨hR.1.1, hR.1.2.1, hr, hd, hEq, hR.2⟩)
      · have hmem := UnequalRankTwo.classify hc R hR hd hr hEq
        exact Or.inr (by simp only [isolatedPart, Set.mem_union] at *; tauto)
    · have hmem := (FPC.four_dimensional_rank_three_classification R).mp
        ⟨hR.1.1, hR.1.2.1, hr, hd, hR.2⟩
      exact Or.inr (by simp only [isolatedPart, Set.mem_union] at *; tauto)
  · intro h
    rcases h with h | h
    · exact (hA R h).2.1
    · simp only [isolatedPart, Set.mem_union, Set.mem_singleton_iff] at h
      rcases h with (((((h | h) | h) | h) | h) | h)
      · exact (hS R h).2.1
      · exact (hQ R h).1
      · exact (hW R h).1
      · subst R; exact hT
      · exact (hU R h).2.1
      · exact (hV R h).1

lemma disjoint_rank {s t : Set (Matrix (Fin 4) (Fin 4) ℝ)} {a b : ℕ}
    (hs : ∀ R ∈ s, R.rank = a) (ht : ∀ R ∈ t, R.rank = b) (hab : a ≠ b) :
    Disjoint s t := by
  apply Set.disjoint_left.mpr
  intro R hR hR'
  exact hab ((hs R hR).symm.trans (ht R hR'))

lemma orbit_entry_disjoint (B C : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4)
    (h : ∀ i j, B i j ≠ C a b) : Disjoint (FPC.Orb B) (FPC.Orb C) := by
  apply Set.disjoint_left.mpr
  rintro R ⟨π, hπ⟩ ⟨σ, hσ⟩
  have he := congrFun (congrFun (hπ.symm.trans hσ) (σ.symm a)) (σ.symm b)
  exact h _ _ (by simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using he)

lemma orbit_self (B : Matrix (Fin 4) (Fin 4) ℝ) : B ∈ FPC.Orb B :=
  ⟨Equiv.refl _, rfl⟩

lemma components_disjoint
    (hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0) :
    List.Pairwise Disjoint
      [FPC.A, signs, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar),
        {FPC.T}, FPC.Orb FPC.U, FPC.Orb FPC.V] := by
  have hA := (FPC.rank_cardinality_continuous_family (by norm_num)).2
  have hS := (FPC.seven_four_dimensional_sign_fixed_points (by norm_num) signs rfl).2
  have hQ := (FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).2
  have hW := (FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hc).2
  have hU := (FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2
  have hV := (FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2
  have rA : ∀ R ∈ FPC.A, R.rank = 2 := fun R h => (hA R h).1
  have rS : ∀ R ∈ signs, R.rank = 1 := fun R h => (hS R h).1
  have rQ : ∀ R ∈ FPC.Orb FPC.Q, R.rank = 2 := fun R h => (hQ R h).2.2.1
  have rW : ∀ R ∈ FPC.Orb (FPC.W FPC.cStar), R.rank = 2 := fun R h => (hW R h).2.1
  have rT : ∀ R ∈ ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)), R.rank = 3 := by
    rintro R (rfl : R = FPC.T)
    exact (FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1
  have rU : ∀ R ∈ FPC.Orb FPC.U, R.rank = 3 := fun R h => (hU R h).1
  have rV : ∀ R ∈ FPC.Orb FPC.V, R.rank = 3 := fun R h => (hV R h).2.2.1
  have dAQ : Disjoint FPC.A (FPC.Orb FPC.Q) := by
    apply Set.disjoint_left.mpr
    intro R ha hq
    exact UnequalRankTwo.Q_unequal R hq (hA R ha).2.2.2
  have dAW : Disjoint FPC.A (FPC.Orb (FPC.W FPC.cStar)) := by
    apply Set.disjoint_left.mpr
    intro R ha hw
    exact (hW R hw).2.2.2.1 (hA R ha).2.2.2
  have hcs : 0 < FPC.cStar ∧ FPC.cStar < 1 := by
    have hspec : (121 / 1000 < FPC.cStar ∧ FPC.cStar < 122 / 1000) ∧
        33 * FPC.cStar ^ 4 - 28 * FPC.cStar ^ 3 +
          166 * FPC.cStar ^ 2 - 28 * FPC.cStar + 1 = 0 := by
      simpa only [FPC.cStar, dite_eq_left hc] using Classical.choose_spec hc.exists
    constructor <;> linarith [hspec.1.1, hspec.1.2]
  have dQW : Disjoint (FPC.Orb FPC.Q) (FPC.Orb (FPC.W FPC.cStar)) := by
    apply orbit_entry_disjoint _ _ 0 1
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.Q, FPC.W] <;> linarith [hcs.1, hcs.2]
  have dTU : Disjoint ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)) (FPC.Orb FPC.U) := by
    apply (orbit_entry_disjoint FPC.T FPC.U 0 3 ?_).mono_left
      (Set.singleton_subset_iff.mpr (orbit_self _))
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.T, FPC.U, onesMat, Matrix.one_apply]
  have dTV : Disjoint ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)) (FPC.Orb FPC.V) := by
    apply (orbit_entry_disjoint FPC.T FPC.V 0 2 ?_).mono_left
      (Set.singleton_subset_iff.mpr (orbit_self _))
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.T, FPC.V, onesMat, Matrix.one_apply]
  have dUV : Disjoint (FPC.Orb FPC.U) (FPC.Orb FPC.V) := by
    apply orbit_entry_disjoint _ _ 0 1
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [FPC.U, FPC.V]
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨disjoint_rank rA rS (by decide), dAQ, dAW,
      disjoint_rank rA rT (by decide), disjoint_rank rA rU (by decide),
      disjoint_rank rA rV (by decide)⟩,
    ⟨disjoint_rank rS rQ (by decide), disjoint_rank rS rW (by decide),
      disjoint_rank rS rT (by decide), disjoint_rank rS rU (by decide),
      disjoint_rank rS rV (by decide)⟩,
    ⟨dQW, disjoint_rank rQ rT (by decide), disjoint_rank rQ rU (by decide),
      disjoint_rank rQ rV (by decide)⟩,
    ⟨disjoint_rank rW rT (by decide), disjoint_rank rW rU (by decide),
      disjoint_rank rW rV (by decide)⟩, ⟨dTU, dTV⟩, dUV⟩

lemma disjoint_fold_union {α : Type*} (s : Set α) (l : List (Set α))
    (h : ∀ t ∈ l, Disjoint s t) : Disjoint s (l.foldr (· ∪ ·) ∅) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    exact Set.disjoint_union_right.mpr
      ⟨h t (by simp), ih (fun u hu => h u (by simp [hu]))⟩

lemma finite_card_fold_union {α : Type*} (l : List (Set α))
    (hfin : ∀ s ∈ l, s.Finite) (hd : l.Pairwise Disjoint) :
    (l.foldr (· ∪ ·) ∅).Finite ∧
      (l.foldr (· ∪ ·) ∅).ncard = (l.map Set.ncard).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have hs := hfin s (by simp)
    have hh := List.pairwise_cons.mp hd
    have ht := ih (fun t ht => hfin t (by simp [ht])) hh.2
    refine ⟨hs.union ht.1, ?_⟩
    change (s ∪ l.foldr (· ∪ ·) ∅).ncard = s.ncard + (l.map Set.ncard).sum
    rw [Set.ncard_union_eq (disjoint_fold_union s l hh.1) hs ht.1, ht.2]

lemma isolated_counts
    (hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0) :
    Disjoint FPC.A isolatedPart ∧ isolatedPart.Finite ∧ isolatedPart.ncard = 36 := by
  have hS := (FPC.seven_four_dimensional_sign_fixed_points (by norm_num) signs rfl).1
  have hQ := (FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).1
  have hW := (FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hc).1
  have hT : ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 := Set.ncard_singleton _
  have hU := (FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).1
  have hV := (FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).1
  let l : List (Set (Matrix (Fin 4) (Fin 4) ℝ)) :=
    [signs, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar), {FPC.T},
      FPC.Orb FPC.U, FPC.Orb FPC.V]
  have he : l.foldr (· ∪ ·) ∅ = isolatedPart := by
    simp only [l, List.foldr_cons, List.foldr_nil, Set.union_empty, isolatedPart, Set.union_assoc]
  have hd := List.pairwise_cons.mp (components_disjoint hc)
  have hf : ∀ s ∈ l, s.Finite := by
    intro s hs
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply Set.finite_of_ncard_pos <;> omega
  have hcard := finite_card_fold_union l hf hd.2
  refine ⟨he ▸ disjoint_fold_union FPC.A l hd.1, he ▸ hcard.1, ?_⟩
  rw [← he, hcard.2]
  norm_num [l, hS, hQ, hW, hT, hU, hV]

lemma family_continuous (π : Equiv.Perm (Fin 4)) :
    Continuous (fun u : ℝ => (CFP.R u).submatrix π π) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Matrix.submatrix_apply]
  generalize hi : π i = a
  generalize hj : π j = b
  fin_cases a <;> fin_cases b <;> simp only [CFP.R, Matrix.of_apply]
  all_goals fun_prop

lemma family_closed : IsClosed FPC.A := by
  have he : FPC.A = ⋃ π : Equiv.Perm (Fin 4),
      (fun u : ℝ => (CFP.R u).submatrix π π) '' Set.Icc (1 / 3 : ℝ) 1 := by
    ext R
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨u, hu, π, h⟩
      exact ⟨π, u, hu, h.symm⟩
    · rintro ⟨π, u, hu, h⟩
      exact ⟨u, hu, π, h.symm⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro π
  exact (isCompact_Icc.image (family_continuous π)).isClosed

lemma interval_singleton_not_open (u : Set.Icc (1 / 3 : ℝ) 1) :
    ¬ IsOpen ({u} : Set (Set.Icc (1 / 3 : ℝ) 1)) := by
  let : PreconnectedSpace (Set.Icc (1 / 3 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  intro h
  have he := (show IsClopen ({u} : Set (Set.Icc (1 / 3 : ℝ) 1)) from
    ⟨isClosed_singleton, h⟩).eq_univ (Set.singleton_nonempty u)
  have hlo : (⟨1 / 3, by norm_num⟩ : Set.Icc (1 / 3 : ℝ) 1) = u := by
    apply Set.mem_singleton_iff.mp
    rw [he]
    trivial
  have hhi : (⟨1, by norm_num⟩ : Set.Icc (1 / 3 : ℝ) 1) = u := by
    apply Set.mem_singleton_iff.mp
    rw [he]
    trivial
  have hf := congrArg Subtype.val (hlo.trans hhi.symm)
  norm_num at hf

lemma family_not_isolated (M : FixedPointSet 4) (hM : M.val ∈ FPC.A) :
    ¬ IsOpen ({M} : Set (FixedPointSet 4)) := by
  obtain ⟨u, hu, π, hMu⟩ := hM
  have hA := (FPC.rank_cardinality_continuous_family (by norm_num)).2
  let f : Set.Icc (1 / 3 : ℝ) 1 → FixedPointSet 4 := fun t =>
    ⟨(CFP.R t).submatrix π π, (hA _ ⟨t, t.property, π, rfl⟩).2.1⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (family_continuous π).comp continuous_subtype_val
  have hRI : Set.InjOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) :=
    (CFP.injective_continuous_family_four_dimensional_fixed (1/3) (by norm_num)).2.2.2.2.2.1
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hRI a.property b.property
    ext i j
    have hij := congrArg (fun N : FixedPointSet 4 => N.val (π.symm i) (π.symm j)) hab
    simpa [f] using hij
  let v : Set.Icc (1 / 3 : ℝ) 1 := ⟨u, hu⟩
  have hv : f v = M := Subtype.ext hMu.symm
  have he : f ⁻¹' {M} = {v} := by
    rw [← hv]
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hinj.eq_iff
  intro hopen
  have hp := hopen.preimage hf
  rw [he] at hp
  exact interval_singleton_not_open v hp

lemma isolated_of_outside_family
    (hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
    (M : FixedPointSet 4) (hM : M.val ∉ FPC.A) :
    IsOpen ({M} : Set (FixedPointSet 4)) := by
  have hf := (isolated_counts hc).2.1
  have hopen : IsOpen (FPC.A ∪ (isolatedPart \ {M.val}))ᶜ :=
    (family_closed.union hf.sdiff.isClosed).isOpen_compl
  have he : (fun x : FixedPointSet 4 => x.val) ⁻¹'
      (FPC.A ∪ (isolatedPart \ {M.val}))ᶜ = {M} := by
    ext x
    have hx : x.val ∈ FPC.A ∪ isolatedPart := by
      rw [← classification hc]
      exact x.property
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_union,
      Set.mem_sdiff, Set.mem_singleton_iff, not_or] at *
    constructor
    · intro h
      apply Subtype.ext
      tauto
    · rintro rfl
      exact ⟨hM, by simp⟩
  rw [← he]
  exact hopen.preimage continuous_subtype_val

theorem solution :
    ∀ (_hp : 2 ≤ (4 : ℕ))
  (_hc : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
  (S₄ : Set (Matrix (Fin 4) (Fin 4) ℝ))
  (_hS₄ : S₄ = {M | ∃ s : Fin 4 → ℝ,
    (∀ i, s i = -1 ∨ s i = 1) ∧ s ≠ ones 4 ∧ s ≠ -ones 4 ∧
      M = vecMulVec s s}),
  (FixedPointSet 4 =
    FPC.A ∪ S₄ ∪ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) ∪
      {FPC.T} ∪ FPC.Orb FPC.U ∪ FPC.Orb FPC.V) ∧
  List.Pairwise Disjoint
    [FPC.A, S₄, FPC.Orb FPC.Q, FPC.Orb (FPC.W FPC.cStar),
      {FPC.T}, FPC.Orb FPC.U, FPC.Orb FPC.V] ∧
  (∀ π : Equiv.Perm (Fin 4),
    ContinuousOn (fun u : ℝ => (CFP.R u).submatrix π π) (Set.Icc (1 / 3 : ℝ) 1)) ∧
  S₄.ncard = 7 ∧
  (FPC.Orb FPC.Q).ncard = 6 ∧
  (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
  ({FPC.T} : Set (Matrix (Fin 4) (Fin 4) ℝ)).ncard = 1 ∧
  (FPC.Orb FPC.U).ncard = 4 ∧
  (FPC.Orb FPC.V).ncard = 6 ∧
  (FixedPointSet 4 \ FPC.A).ncard = 36 ∧
  (∀ M : FixedPointSet 4,
    IsOpen ({M} : Set (FixedPointSet 4)) ↔
      (M : Matrix (Fin 4) (Fin 4) ℝ) ∉ FPC.A) := by
  intro hp hc S hS
  have heS : S = signs := hS
  rw [heS]
  have hd := isolated_counts hc
  refine ⟨?_, components_disjoint hc, fun π => (family_continuous π).continuousOn,
    (FPC.seven_four_dimensional_sign_fixed_points hp signs rfl).1,
    (FPC.six_orthogonal_repeated_point_fixed_points hp).1,
    (FPC.twelve_nonorthogonal_two_line_fixed_points hp hc).1,
    Set.ncard_singleton _,
    (FPC.four_triangle_orthogonal_point_fixed_points hp).1,
    (FPC.six_antipodal_correlated_pair_fixed_points hp).1, ?_, ?_⟩
  · simpa only [isolatedPart, Set.union_assoc] using classification hc
  · have he : FixedPointSet 4 \ FPC.A = isolatedPart := by
      rw [classification hc]
      ext R
      have hh := Set.disjoint_left.mp hd.1
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hA | hI, hn⟩
        · exact (hn hA).elim
        · exact hI
      · intro hI
        exact ⟨Or.inr hI, fun hA => hh hA hI⟩
    rw [he]
    exact hd.2.2
  · intro M
    exact ⟨fun h hA => family_not_isolated M hA h, isolated_of_outside_family hc M⟩

end FixedPoints.Proofs.FPC.complete_four_dimensional_fixed_point_classification
