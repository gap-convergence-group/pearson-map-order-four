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
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.planar_representation_rank_at_most_two

lemma padding {S : Type} [Fintype S] [DecidableEq S] (e : S ↪ Fin 2) :
    let E : Matrix S (Fin 2) ℝ := fun a k => if e a = k then 1 else 0
    E * Eᵀ = 1 := by
  classical
  intro E
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp [E, Matrix.one_apply, e.injective.eq_iff, eq_comm]

lemma spectral_entries (R : Matrix (Fin 4) (Fin 4) ℝ) (hp : R.PosSemidef) :
    ∀ i j, R i j = ∑ k, (hp.1.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) i k *
      hp.1.eigenvalues k * (hp.1.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) j k := by
  intro i j
  conv_lhs => rw [hp.1.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ)
  (hR : R ∈ CFP.CorrelationMatrices 4) (hrank : R.rank ≤ 2),
  ∃ Y : Matrix (Fin 4) (Fin 2) ℝ, GC4.AreGramVectors R Y := by
  intro R hR hrank
  classical
  have hp : R.PosSemidef := hR.1
  let S := {k : Fin 4 // hp.1.eigenvalues k ≠ 0}
  have hc : Fintype.card S ≤ 2 := by
    rw [← hp.1.rank_eq_card_non_zero_eigs]
    exact hrank
  let e : S ↪ Fin 2 := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hc)
  let E : Matrix S (Fin 2) ℝ := fun a k => if e a = k then 1 else 0
  have hE : E * Eᵀ = 1 := padding e
  let U : Matrix (Fin 4) (Fin 4) ℝ := hp.1.eigenvectorUnitary
  let B : Matrix (Fin 4) S ℝ := fun i k => U i k * Real.sqrt (hp.1.eigenvalues k)
  have hB : R = B * Bᵀ := by
    ext i j
    rw [spectral_entries R hp i j]
    have hs := Fintype.sum_subtype_add_sum_subtype
      (fun k : Fin 4 => hp.1.eigenvalues k ≠ 0)
      (fun k => U i k * hp.1.eigenvalues k * U j k)
    have hz : (∑ k : {k : Fin 4 // ¬ hp.1.eigenvalues k ≠ 0},
        U i k * hp.1.eigenvalues k * U j k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [not_not.mp k.property]
    rw [hz, add_zero] at hs
    change (∑ k, U i k * hp.1.eigenvalues k * U j k) = _
    rw [← hs]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    change U i k * hp.1.eigenvalues k * U j k =
      (U i k * Real.sqrt (hp.1.eigenvalues k)) *
        (U j k * Real.sqrt (hp.1.eigenvalues k))
    calc
      U i k * hp.1.eigenvalues k * U j k =
          U i k * (Real.sqrt (hp.1.eigenvalues k)) ^ 2 * U j k := by
        rw [Real.sq_sqrt (hp.eigenvalues_nonneg k)]
      _ = _ := by ring
  have hY : R = (B * E) * (B * E)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E,
      hE, Matrix.one_mul]
    exact hB
  refine ⟨B * E, hY, ?_⟩
  intro i
  have hd := hR.2 i
  rw [hY, Matrix.mul_apply] at hd
  simpa only [Matrix.transpose_apply, pow_two] using hd

end FixedPoints.Proofs.GC4.planar_representation_rank_at_most_two
