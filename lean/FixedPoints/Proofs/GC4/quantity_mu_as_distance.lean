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
import FixedPoints.Cards.GC4.gram_representation_correlation_matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.quantity_mu_as_distance

open Matrix

lemma hull_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin 4 → E) {z : E} (hz : z ∈ convexHull ℝ (Set.range v)) :
    ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
      ∑ i, α i • v i = z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, w, hw, hsum, hz⟩ := hz
  refine ⟨fun i => if i ∈ s then w i else 0, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ if i ∈ s then w i else 0
    split_ifs with hi
    · exact hw i hi
    · exact le_rfl
  · simpa using hsum
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hz
    simpa only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hz

lemma quadratic_eq_norm {n : ℕ} (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin n) ℝ) (hR : R = Y * Yᵀ) (α : Fin 4 → ℝ) :
    α ⬝ᵥ R *ᵥ α =
      ‖∑ i, α i • (WithLp.toLp 2 (Y i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  have hsum : (∑ i, α i • (WithLp.toLp 2 (Y i) : EuclideanSpace ℝ (Fin n))) =
      WithLp.toLp 2 (α ᵥ* Y) := by
    simp only [Matrix.vecMul_eq_sum, WithLp.toLp_sum, WithLp.toLp_smul]
  rw [hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, hsum, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

theorem solution :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin n) ℝ),
  R ∈ CFP.CorrelationMatrices 4 →
  GC4.AreGramVectors R Y →
  GC4.mu R = Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
    (convexHull ℝ (Set.range (fun i : Fin 4 => WithLp.toLp 2 (Y i)))) := by
  classical
  intro n R Y hR hY
  let v : Fin 4 → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (Y i)
  let K := convexHull ℝ (Set.range v)
  have hcompact : IsCompact K := (Set.finite_range v).isCompact_convexHull ℝ
  have hnonempty : K.Nonempty :=
    ⟨v 0, subset_convexHull ℝ (Set.range v) (Set.mem_range_self 0)⟩
  obtain ⟨z, hz, hdist⟩ := hcompact.exists_infDist_eq_dist hnonempty 0
  obtain ⟨α, hα, hαsum, hαz⟩ := hull_weights v hz
  have hgram := (FixedPoints.GC4.gram_representation_correlation_matrix n R Y hR hY).2
  change R = Y * Yᵀ at hgram
  have hquad (β : Fin 4 → ℝ) : β ⬝ᵥ R *ᵥ β = ‖∑ i, β i • v i‖ ^ 2 :=
    quadratic_eq_norm R Y hgram β
  have hleast : IsLeast
      {t : ℝ | ∃ β : Fin 4 → ℝ, (∀ i, 0 ≤ β i) ∧ ∑ i, β i = 1 ∧
        t = β ⬝ᵥ R *ᵥ β} (‖z‖ ^ 2) := by
    constructor
    · refine ⟨α, hα, hαsum, ?_⟩
      rw [hquad, hαz]
    · rintro t ⟨β, hβ, hβsum, rfl⟩
      rw [hquad]
      have hmem : (∑ i, β i • v i) ∈ K :=
        mem_convexHull_of_exists_fintype β v hβ hβsum
          (fun i => Set.mem_range_self i) rfl
      have hle := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n))) hmem
      rw [hdist, dist_zero_left, dist_zero_left] at hle
      exact pow_le_pow_left₀ (norm_nonneg z) hle 2
  unfold GC4.mu
  rw [hleast.csInf_eq, Real.sqrt_sq (norm_nonneg z)]
  simpa only [dist_zero_left] using hdist.symm

end FixedPoints.Proofs.GC4.quantity_mu_as_distance
