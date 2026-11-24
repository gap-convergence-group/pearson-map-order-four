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
import FixedPoints.Cards.GC4.no_nonstationary_return_c
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
import FixedPoints.Helpers.N4.Spectra
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.limit_in_c_iff_start_in_c

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
  (L : Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, (R k).rank ≤ 2) →
  Filter.Tendsto R Filter.atTop (nhds L) →
  (L ∈ FPC.A ↔ R 0 ∈ FPC.A) ∧
    (R 0 ∈ FPC.A → ∀ k : ℕ, R k = R 0) := by
  intro R L hR hrank hlim
  have hconstant (hfixed : pearson (R 0) = R 0) : ∀ k : ℕ, R k = R 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      calc
        R (k + 1) = pearson (R k) := hR.2 k
        _ = R 0 := by rw [ih, hfixed]
  have hlimit (hfixed : pearson (R 0) = R 0) : L = R 0 :=
    tendsto_nhds_unique_of_forall hlim tendsto_const_nhds (hconstant hfixed)
  have hstationary (hA : R 0 ∈ FPC.A) : ∀ k : ℕ, R k = R 0 :=
    hconstant ((FixedPoints.GC4.other_fixed_points_rank_at_most_two (R 0)).1 hA).2.1
  refine ⟨⟨?_, ?_⟩, hstationary⟩
  · intro hA
    have hfixed := FixedPoints.GC4.no_nonstationary_return_c R L hR hrank hlim hA
    have heq := hlimit (FixedPoints.Helpers.N4Spectra.fixed_pearson (R 0) hfixed)
    exact heq ▸ hA
  · intro hA
    have heq := hlimit
      ((FixedPoints.GC4.other_fixed_points_rank_at_most_two (R 0)).1 hA).2.1
    exact heq.symm ▸ hA

end FixedPoints.Proofs.GC4.limit_in_c_iff_start_in_c
