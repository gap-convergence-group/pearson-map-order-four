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
import FixedPoints.Cards.GC4.vanishing_mu
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.vanishing_mu_nonnegative_kernel_vectors

lemma gram_kernel_iff {n : ℕ} (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin n) ℝ) (hY : R = Y * Yᵀ) (a : Fin 4 → ℝ) :
    R *ᵥ a = 0 ↔ ∑ i, a i • Y i = 0 := by
  rw [hY]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_transpose,
    Matrix.vecMul_eq_sum] using Matrix.self_mul_conjTranspose_mulVec_eq_zero Y a

theorem solution :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin n) ℝ),
  R ∈ CFP.CorrelationMatrices 4 →
  GC4.AreGramVectors R Y →
  ((0 : Fin n → ℝ) ∈ convexHull ℝ (Set.range Y) ↔ GC4.mu R = 0) ∧
    (GC4.mu R = 0 ↔ GC4.HasNonnegKernelRelation R) := by
  classical
  intro n R Y hR hY
  have hvan := FixedPoints.GC4.vanishing_mu n R Y hR hY
  refine ⟨hvan.symm, hvan.trans ?_⟩
  constructor
  · intro h
    rw [convexHull_range_eq_exists_affineCombination (R := ℝ) Y] at h
    rcases h with ⟨s, w, hw, hs, hz⟩
    let a : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0
    have hasum : ∑ i, a i = 1 := by
      simpa only [a, Finset.sum_ite_mem_eq] using hs
    refine ⟨a, ?_, ?_, (gram_kernel_iff R Y hY.1 a).2 ?_⟩
    · intro ha
      simp [ha] at hasum
    · intro i
      dsimp [a]
      split_ifs with hi
      · exact hw i hi
      · exact le_rfl
    · rw [Finset.affineCombination_eq_linear_combination s Y w hs] at hz
      simpa only [a, ite_smul, zero_smul, Finset.sum_ite_mem_eq] using hz
  · rintro ⟨a, ha0, ha, hker⟩
    have hsum : 0 < ∑ i, a i := by
      by_contra hpos
      have hz : ∑ i, a i = 0 := le_antisymm (le_of_not_gt hpos)
        (Finset.sum_nonneg fun i _ => ha i)
      apply ha0
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).1 hz i
        (Finset.mem_univ i)
    have hz := (gram_kernel_iff R Y hY.1 a).1 hker
    have hm := Finset.univ.centerMass_mem_convexHull
      (fun i _ => ha i) hsum (fun i _ => Set.mem_range_self (f := Y) i)
    simpa only [Finset.centerMass, hz, smul_zero] using hm

end FixedPoints.Proofs.GC4.vanishing_mu_nonnegative_kernel_vectors
