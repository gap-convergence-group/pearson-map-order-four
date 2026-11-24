import FixedPoints.Defs
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.GC4Coords
import FixedPoints.Cards.GC4.global_convergence_order_four
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.invariant_axis

noncomputable def axisMap (c : ℝ) : ℝ :=
  (6 * c - 1 - c ^ 2) / (3 * c ^ 2 - 2 * c + 3)

lemma axis_den_pos (c : ℝ) : 0 < 3 * c ^ 2 - 2 * c + 3 := by
  nlinarith [sq_nonneg (c - 1 / 3)]

lemma axis_legal (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) :
    NaturalDomain (antipodalForm 0 0 c) := by
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.conjTranspose_apply, antipodalForm]
  · intro x
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, antipodalForm]
    have hp := mul_nonneg (show 0 ≤ 1 + c by linarith) (sq_nonneg (x 2 + x 3))
    have hm := mul_nonneg (show 0 ≤ 1 - c by linarith) (sq_nonneg (x 2 - x 3))
    nlinarith [sq_nonneg (x 0 - x 1)]
  · intro i
    fin_cases i <;> norm_num [antipodalForm]
  · intro h
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
    norm_num [antipodalForm, onesMat] at this

lemma axis_scatter (c : ℝ) :
    antipodalForm 0 0 c * H 4 * antipodalForm 0 0 c =
      !![2, -2, 0, 0; -2, 2, 0, 0;
         0, 0, (3 * c ^ 2 - 2 * c + 3) / 4, (6 * c - 1 - c ^ 2) / 4;
         0, 0, (6 * c - 1 - c ^ 2) / 4, (3 * c ^ 2 - 2 * c + 3) / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [antipodalForm, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring

lemma axis_update (c : ℝ) :
    pearson (antipodalForm 0 0 c) = antipodalForm 0 0 (axisMap c) := by
  have hq : 0 < (3 * c ^ 2 - 2 * c + 3) / 4 := div_pos (axis_den_pos c) (by norm_num)
  have hr : rowLen (antipodalForm 0 0 c) =
      ![Real.sqrt 2, Real.sqrt 2,
        Real.sqrt ((3 * c ^ 2 - 2 * c + 3) / 4),
        Real.sqrt ((3 * c ^ 2 - 2 * c + 3) / 4)] := by
    funext i
    fin_cases i <;> simp [rowLen, rowLenSq, axis_scatter]
  have hnorm (x : ℝ) (hx : 0 < x) : (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = 1 := by
    have hs := Real.sq_sqrt hx.le
    have hn := ne_of_gt (Real.sqrt_pos.mpr hx)
    field_simp
    nlinarith
  have hcross :
      (Real.sqrt ((3 * c ^ 2 - 2 * c + 3) / 4))⁻¹ *
        ((6 * c - 1 - c ^ 2) / 4) *
        (Real.sqrt ((3 * c ^ 2 - 2 * c + 3) / 4))⁻¹ = axisMap c := by
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hq.le]
    dsimp [axisMap]
    rw [inv_div]
    ring
  ext i j
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul, axis_scatter, hr]
  fin_cases i <;> fin_cases j <;>
    simp [antipodalForm, -Real.sqrt_div, -Real.sqrt_div',
      hnorm 2 (by norm_num), hnorm _ hq, hcross]

lemma axis_drift (c : ℝ) :
    axisMap c - c = (1 - c ^ 2) * (3 * c - 1) / (3 * c ^ 2 - 2 * c + 3) := by
  apply (eq_div_iff (ne_of_gt (axis_den_pos c))).2
  dsimp [axisMap]
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt (axis_den_pos c))]
  ring

lemma axis_bounds (c : ℝ) : -1 ≤ axisMap c ∧ axisMap c ≤ 1 := by
  constructor
  · apply (le_div_iff₀ (axis_den_pos c)).2
    nlinarith [sq_nonneg (c + 1)]
  · apply (div_le_iff₀ (axis_den_pos c)).2
    nlinarith [sq_nonneg (c - 1)]

lemma axis_decrease (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1 / 3) :
    axisMap c ≤ c := by
  rw [← sub_nonpos, axis_drift]
  apply div_nonpos_of_nonpos_of_nonneg _ (axis_den_pos c).le
  apply mul_nonpos_of_nonneg_of_nonpos
  · nlinarith [mul_nonneg (show 0 ≤ c + 1 by linarith) (show 0 ≤ 1 - c by linarith)]
  · linarith

lemma axis_increase (c : ℝ) (hlo : 1 / 3 ≤ c) (hhi : c ≤ 1) :
    c ≤ axisMap c := by
  rw [← sub_nonneg, axis_drift]
  apply div_nonneg _ (axis_den_pos c).le
  apply mul_nonneg
  · nlinarith [mul_nonneg (show 0 ≤ c + 1 by linarith) (show 0 ≤ 1 - c by linarith)]
  · linarith

lemma axis_fixed_roots (c : ℝ) (h : axisMap c = c) :
    c = -1 ∨ c = 1 / 3 ∨ c = 1 := by
  have hd := axis_drift c
  rw [h, sub_self] at hd
  have hp : (1 - c ^ 2) * (3 * c - 1) = 0 := by
    have he := (div_eq_iff (ne_of_gt (axis_den_pos c))).mp hd.symm
    simpa using he
  rcases mul_eq_zero.mp hp with hsq | hlin
  · have hs : c ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hs with h1 | hm1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl hm1
  · exact Or.inr (Or.inl (by linarith))

lemma orbit_axis (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (c : ℝ) (h0 : R 0 = antipodalForm 0 0 c) :
    ∀ k, R k = antipodalForm 0 0 (axisMap^[k] c) := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [hR.2 k, ih, axis_update, Function.iterate_succ_apply']

lemma axis_continuous : Continuous (fun c : ℝ => antipodalForm 0 0 c) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [antipodalForm] <;> continuity

lemma axis_limit (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (h0 : R 0 = antipodalForm 0 0 c) :
    ∃ l : ℝ,
      Filter.Tendsto (fun k => axisMap^[k] c) Filter.atTop (nhds l) ∧
      Filter.Tendsto R Filter.atTop (nhds (antipodalForm 0 0 l)) ∧
      axisMap l = l := by
  obtain ⟨S, L, hS0, hS, _, hfix, hlim⟩ :=
    FixedPoints.GC4.global_convergence_order_four _ (axis_legal c hc hc')
  have hSR : S = R := by
    funext k
    induction k with
    | zero => exact hS0.trans h0.symm
    | succ k ih => rw [hS.2 k, hR.2 k, ih]
  rw [hSR] at hlim
  let l := L 2 3
  have hcoord : Filter.Tendsto (fun k => axisMap^[k] c) Filter.atTop (nhds l) := by
    have he := ((continuous_apply 3).comp (continuous_apply 2)).tendsto L |>.comp hlim
    change Filter.Tendsto (fun k => R k 2 3) Filter.atTop (nhds (L 2 3)) at he
    simpa [orbit_axis R hR c h0, antipodalForm, l] using he
  have hshape : L = antipodalForm 0 0 l := by
    apply tendsto_nhds_unique hlim
    have he := axis_continuous.tendsto l |>.comp hcoord
    simpa only [Function.comp_def, ← orbit_axis R hR c h0] using he
  refine ⟨l, hcoord, hshape ▸ hlim, ?_⟩
  rw [hshape, axis_update] at hfix
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) hfix
  simpa [antipodalForm] using he

lemma axis_limit_left (c : ℝ) (hc : -1 ≤ c) (hc' : c < 1 / 3)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (h0 : R 0 = antipodalForm 0 0 c) :
    Filter.Tendsto R Filter.atTop (nhds (antipodalForm 0 0 (-1))) := by
  obtain ⟨l, hcoord, hlim, hfix⟩ := axis_limit c hc (by linarith) R hR h0
  have hb : ∀ k : ℕ, -1 ≤ axisMap^[k] c ∧ axisMap^[k] c ≤ c := by
    intro k
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(axis_bounds _).1, (axis_decrease _ ih.1 (by linarith [ih.2])).trans ih.2⟩
  have hlc : l ≤ c := le_of_tendsto hcoord (Filter.Eventually.of_forall (fun k => (hb k).2))
  have hl : l = -1 := by
    rcases axis_fixed_roots l hfix with h | h | h
    · exact h
    · linarith
    · linarith
  simpa only [hl] using hlim

lemma axis_limit_right (c : ℝ) (hc : 1 / 3 < c) (hc' : c ≤ 1)
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (h0 : R 0 = antipodalForm 0 0 c) :
    Filter.Tendsto R Filter.atTop (nhds (antipodalForm 0 0 1)) := by
  obtain ⟨l, hcoord, hlim, hfix⟩ := axis_limit c (by linarith) hc' R hR h0
  have hb : ∀ k : ℕ, c ≤ axisMap^[k] c ∧ axisMap^[k] c ≤ 1 := by
    intro k
    induction k with
    | zero => simpa using hc'
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (axis_increase _ (by linarith [ih.1]) ih.2), (axis_bounds _).2⟩
  have hlc : c ≤ l := ge_of_tendsto hcoord (Filter.Eventually.of_forall (fun k => (hb k).1))
  have hl : l = 1 := by
    rcases axis_fixed_roots l hfix with h | h | h
    · linarith
    · linarith
    · exact h
  simpa only [hl] using hlim

theorem solution :
    ∀ (c : ℝ), -1 ≤ c → c ≤ 1 →
  NaturalDomain (GC4.antipodalForm 0 0 c) ∧
  pearson (GC4.antipodalForm 0 0 c) =
    GC4.antipodalForm 0 0 ((6 * c - 1 - c ^ 2) / (3 * c ^ 2 - 2 * c + 3)) ∧
  (6 * c - 1 - c ^ 2) / (3 * c ^ 2 - 2 * c + 3) - c =
    ((1 - c ^ 2) * (3 * c - 1)) / (3 * c ^ 2 - 2 * c + 3) ∧
  (-1 ≤ c → c < (1 / 3 : ℝ) →
    ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      GC4.IsLegalOrbit R → R 0 = GC4.antipodalForm 0 0 c →
        Filter.Tendsto R Filter.atTop (nhds (GC4.antipodalForm 0 0 (-1)))) ∧
  ((1 / 3 : ℝ) < c → c ≤ 1 →
    ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      GC4.IsLegalOrbit R → R 0 = GC4.antipodalForm 0 0 c →
        Filter.Tendsto R Filter.atTop (nhds (GC4.antipodalForm 0 0 1))) ∧
  GC4.antipodalForm 0 0 (1 / 3) = FPC.V ∧
  GC4.antipodalForm 0 0 1 = FPC.Q ∧
  GC4.antipodalForm 0 0 (-1) ∈ FPC.Orb (GC4.curveC 0) := by
  intro c hc hc'
  refine ⟨axis_legal c hc hc', axis_update c, axis_drift c, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlo hhi R hR h0
    exact axis_limit_left c hlo hhi R hR h0
  · intro hlo hhi R hR h0
    exact axis_limit_right c hlo hhi R hR h0
  · simp [antipodalForm, FPC.V]
  · simp [antipodalForm, FPC.Q]
  · refine ⟨Equiv.swap (1 : Fin 4) 3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [antipodalForm, curveC, Matrix.submatrix, Equiv.swap_apply_def]

end FixedPoints.Proofs.GC4.invariant_axis
