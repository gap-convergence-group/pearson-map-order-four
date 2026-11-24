import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.FPC.centered_isotropy_equal_length_fixed_points
import FixedPoints.Cards.CFP.admissibility_four_point_branch
import FixedPoints.Cards.CFP.sum_difference_conic_identity
open Matrix
open scoped BigOperators
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.unbalanced_four_dimensional_continuum_fixed_points

lemma family_continuous : Continuous FixedPoints.CFP.R := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [FixedPoints.CFP.R] <;> fun_prop
lemma family_inj : Set.InjOn FixedPoints.CFP.R (Set.Icc (1 / 3 : ℝ) 1) := by
  intro u hu t ht h
  have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  change 2 * u ^ 2 - 1 = 2 * t ^ 2 - 1 at hentry
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have ht0 : 0 ≤ t := by linarith [ht.1]
  nlinarith [sq_nonneg (u - t)]
lemma balance_parameter (u v : ℝ) (hu : (1 / 3 : ℝ) ≤ u)
    (hv : (1 / 3 : ℝ) ≤ v) (hcon : 2 * (u + v) ^ 2 + (u - v) ^ 2 = 4) :
    u = v ↔ u = 1 / Real.sqrt 2 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, hs]
    norm_num
  have hq0 : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr hs0
  constructor
  · intro h
    rw [← h] at hcon
    nlinarith [sq_nonneg (u - 1 / Real.sqrt 2)]
  · intro h
    have hu2 : u ^ 2 = (1 / 2 : ℝ) := by rw [h]; exact hq
    have he : (v - u) * (3 * v + 5 * u) = 0 := by nlinarith [hcon]
    have hp : 0 < 3 * v + 5 * u := by linarith
    rcases mul_eq_zero.mp he with he | he
    · linarith
    · exact False.elim ((ne_of_gt hp) he)

theorem solution :
    ∀ (v : ℝ → ℝ) (X : ℝ → Matrix (Fin 4) (Fin 2) ℝ),
  (∀ u ∈ Set.Icc (1 / 3 : ℝ) 1,
    v u = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3) →
  (∀ u ∈ Set.Icc (1 / 3 : ℝ) 1,
    X u = !![u, Real.sqrt (1 - u ^ 2);
             u, -Real.sqrt (1 - u ^ 2);
             -v u, Real.sqrt (1 - (v u) ^ 2);
             -v u, -Real.sqrt (1 - (v u) ^ 2)]) →
  ContinuousOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
  Set.InjOn CFP.R (Set.Icc (1 / 3 : ℝ) 1) ∧
  ∀ u ∈ Set.Icc (1 / 3 : ℝ) 1,
    CFP.R u = X u * (X u)ᵀ ∧
    (∀ i : Fin 4, ∑ j : Fin 2, (X u i j) ^ 2 = 1) ∧
    (X u)ᵀ * H 4 * X u = (u + v u) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    0 < (u + v u) ^ 2 ∧
    CFP.R u ∈ CFP.CorrelationMatrices 4 ∧
    (CFP.R u).rank = 2 ∧
    (∀ i : Fin 4, 0 < rowLenSq (CFP.R u) i) ∧
    (∀ i j : Fin 4,
      0 < Real.sqrt (rowLenSq (CFP.R u) i * rowLenSq (CFP.R u) j)) ∧
    CFP.C (CFP.R u) = CFP.R u ∧
    (X u)ᵀ *ᵥ ones 4 = ![2 * (u - v u), 0] ∧
    (u ≠ 1 / Real.sqrt 2 → (X u)ᵀ *ᵥ ones 4 ≠ 0) ∧
    ((X u)ᵀ *ᵥ ones 4 = 0 ↔ u = 1 / Real.sqrt 2) := by
  intro v X hv hX
  refine ⟨family_continuous.continuousOn, family_inj, ?_⟩
  intro u hu
  obtain ⟨hvI, hrad, ha, hb, hpsd, hdiag, hpos⟩ :=
    FixedPoints.CFP.admissibility_four_point_branch u (v u)
      (Real.sqrt (1 - u ^ 2)) (Real.sqrt (1 - (v u) ^ 2)) (X u)
      hu (hv u hu) rfl rfl (hX u hu)
  have hcon := FixedPoints.CFP.sum_difference_conic_identity
    u (v u) (u + v u) (u - v u) hu (hv u hu) rfl rfl
  have hrows : ∀ i : Fin 4, ∑ j : Fin 2, (X u i j) ^ 2 = 1 := by
    intro i
    rw [hX u hu]
    fin_cases i <;> norm_num [Fin.sum_univ_succ] <;> nlinarith [ha.2.2, hb.2.2]
  have hR : FixedPoints.CFP.R u = X u * (X u)ᵀ := by
    simp only [FixedPoints.CFP.R, ← hv u hu]
    rw [hX u hu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Real.sqrt_mul ha.1] <;>
      nlinarith [ha.2.2, hb.2.2]
  have hiso : (X u)ᵀ * H 4 * X u =
      (u + v u) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hX u hu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      nlinarith [ha.2.2, hb.2.2, hcon]
  have hlam : 0 < (u + v u) ^ 2 := by
    have hp : 0 < u + v u := by linarith [hu.1, hvI.1]
    positivity
  obtain ⟨hsymm, hdom, hlen, hfixed, hrank, hlenSq⟩ :=
    (FixedPoints.FPC.centered_isotropy_equal_length_fixed_points
      4 2 (by norm_num) (by norm_num) (X u) (FixedPoints.CFP.R u) hrows hR).1
      ((u + v u) ^ 2) hlam hiso
  have hden : ∀ i : Fin 4, 0 < rowLenSq (FixedPoints.CFP.R u) i := by
    intro i
    exact Real.sqrt_pos.mp (hlen i)
  have hmean : (X u)ᵀ *ᵥ ones 4 = ![2 * (u - v u), 0] := by
    rw [hX u hu]
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, ones, Fin.sum_univ_succ] <;> ring
  have hbalance : (X u)ᵀ *ᵥ ones 4 = 0 ↔ u = 1 / Real.sqrt 2 := by
    rw [hmean]
    have heq : (![2 * (u - v u), 0] : Fin 2 → ℝ) = 0 ↔ u = v u := by
      constructor
      · intro hz
        have hz0 := congrFun hz 0
        dsimp at hz0
        linarith
      · intro he
        have hz : u - v u = 0 := sub_eq_zero.mpr he
        simp [hz]
    exact heq.trans (balance_parameter u (v u) hu.1 hvI.1 hcon)
  refine ⟨hR, hrows, hiso, hlam, ⟨hdom.1, hdom.2.1⟩, hrank, hden, ?_,
    hfixed, hmean, ?_, hbalance⟩
  · intro i j
    exact Real.sqrt_pos.mpr (mul_pos (hden i) (hden j))
  · intro hne hz
    exact hne (hbalance.mp hz)

end FixedPoints.Proofs.CFP.unbalanced_four_dimensional_continuum_fixed_points
