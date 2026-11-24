import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.IsStationary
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
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.antipodal_boundary_m_one

lemma boundary_rank (a b c : ℝ) (hpos : (antipodalForm a b c).PosSemidef)
    (h : a ^ 2 = 1 ∨ b ^ 2 = 1) : (antipodalForm a b c).rank ≤ 2 := by
  rcases h with ha | hb
  · have hz : (antipodalForm a b c) *ᵥ ![-a, 0, 1, 0] = 0 := by
      apply hpos.dotProduct_mulVec_zero_iff.mp
      simp [antipodalForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      nlinarith
    have hc : c = a * b := by
      have hz3 := congrFun hz 3
      simp [antipodalForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hz3
      linarith
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; a, 0; 0, 1]
    let Y : Matrix (Fin 2) (Fin 4) ℝ := !![1, -1, a, b; b, -b, c, 1]
    have hf : antipodalForm a b c = X * Y := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [antipodalForm, X, Y, Matrix.mul_apply, Fin.sum_univ_succ, hc]
      all_goals nlinarith
    rw [hf]
    exact (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_width X)
  · have hz : (antipodalForm a b c) *ᵥ ![-b, 0, 0, 1] = 0 := by
      apply hpos.dotProduct_mulVec_zero_iff.mp
      simp [antipodalForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      nlinarith
    have hc : c = a * b := by
      have hz2 := congrFun hz 2
      simp [antipodalForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hz2
      linarith
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; b, 0]
    let Y : Matrix (Fin 2) (Fin 4) ℝ := !![1, -1, a, b; a, -a, 1, c]
    have hf : antipodalForm a b c = X * Y := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [antipodalForm, X, Y, Matrix.mul_apply, Fin.sum_univ_succ, hc]
      all_goals nlinarith
    rw [hf]
    exact (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_width X)

theorem solution :
    ∀ (a b c : ℕ → ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ),
  (∀ k : ℕ, GC4.antipodalForm (a k) (b k) (c k) ∈ CFP.CorrelationMatrices 4) →
  Filter.Tendsto (fun k => GC4.antipodalForm (a k) (b k) (c k))
    Filter.atTop (nhds L) →
  Filter.Tendsto (fun k => GC4.antipodalMax (a k) (b k))
    Filter.atTop (nhds (1 : ℝ)) →
  ((L 0 2 = 1 ∨ L 0 2 = -1) ∨ (L 0 3 = 1 ∨ L 0 3 = -1)) ∧
    L.rank ≤ 2 := by
  intro a b c L hcorr hlim hmax
  have he (i j : Fin 4) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i)) j
  have ha : Filter.Tendsto a Filter.atTop (𝓝 (L 0 2)) := by
    simpa [antipodalForm] using he 0 2
  have hb : Filter.Tendsto b Filter.atTop (𝓝 (L 0 3)) := by
    simpa [antipodalForm] using he 0 3
  have hc : Filter.Tendsto c Filter.atTop (𝓝 (L 2 3)) := by
    simpa [antipodalForm] using he 2 3
  have hform : L = antipodalForm (L 0 2) (L 0 3) (L 2 3) := by
    apply tendsto_nhds_unique hlim
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [antipodalForm]
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact ha
    · exact hb
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact ha.neg
    · exact hb.neg
    · exact ha
    · exact ha.neg
    · exact tendsto_const_nhds
    · exact hc
    · exact hb
    · exact hb.neg
    · exact hc
    · exact tendsto_const_nhds
  have hm : max |L 0 2| |L 0 3| = 1 :=
    tendsto_nhds_unique (ha.abs.max hb.abs) hmax
  have hboundary : (L 0 2 = 1 ∨ L 0 2 = -1) ∨ (L 0 3 = 1 ∨ L 0 3 = -1) := by
    rcases max_eq_iff.mp hm with h | h
    · exact Or.inl ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h.1)
    · exact Or.inr ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h.1)
  refine ⟨hboundary, ?_⟩
  have hpos : L.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · rw [hform, Matrix.isHermitian_iff_isSymm]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x
      have hcont : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
          star x ⬝ᵥ M *ᵥ x) := by
        unfold dotProduct Matrix.mulVec
        fun_prop
      exact ge_of_tendsto' (hcont.tendsto L |>.comp hlim)
        (fun k => (hcorr k).1.dotProduct_mulVec_nonneg x)
  have hs : (L 0 2) ^ 2 = 1 ∨ (L 0 3) ^ 2 = 1 := by
    rcases hboundary with (h | h) | (h | h)
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr (by rw [h]; norm_num)
    · exact Or.inr (by rw [h]; norm_num)
  rw [hform] at hpos ⊢
  exact boundary_rank _ _ _ hpos hs

end FixedPoints.Proofs.GC4.antipodal_boundary_m_one
