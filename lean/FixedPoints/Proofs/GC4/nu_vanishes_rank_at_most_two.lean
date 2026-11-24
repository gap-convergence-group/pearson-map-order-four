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
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.nu_vanishes_rank_at_most_two

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ),
  R ∈ CFP.CorrelationMatrices 4 → R.rank ≤ 2 → GC4.nu R = 0 := by
  classical
  intro R hR hrank
  have hpos : R.PosSemidef := hR.1
  have hH : R.IsHermitian := hpos.isHermitian
  rw [GC4.nu, dite_eq_left hH]
  let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (i : Fin (Fintype.card (Fin 4))) :
      hH.eigenvalues (e i) = hH.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hnonneg : 0 ≤ hH.eigenvalues₀ 2 := by
    rw [← he]
    exact hpos.eigenvalues_nonneg _
  apply le_antisymm _ hnonneg
  by_contra h
  have hthird : 0 < hH.eigenvalues₀ 2 := lt_of_not_ge h
  let f : Fin 3 → {i : Fin 4 // hH.eigenvalues i ≠ 0} := fun i =>
    ⟨e ⟨i.val, by simpa using (Nat.lt_trans i.isLt (by decide : 3 < 4))⟩, by
      rw [he]
      apply ne_of_gt
      exact lt_of_lt_of_le hthird (hH.eigenvalues₀_antitone (by
        change i.val ≤ 2
        omega))⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card (Fin 4)) => k.val)
      (e.injective (congrArg Subtype.val hij)))
  have hcard := Fintype.card_le_of_injective f hf
  rw [← hH.rank_eq_card_non_zero_eigs] at hcard
  norm_num only [Fintype.card_fin] at hcard
  omega

end FixedPoints.Proofs.GC4.nu_vanishes_rank_at_most_two
