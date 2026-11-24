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
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Coords
import FixedPoints.Cards.GC4.boundary_null
import FixedPoints.Cards.GC4.iterate_analytic_rank_three
import FixedPoints.Cards.GC4.iterate_rank_drop_null
import FixedPoints.Cards.GC4.rank_three_each_iteration_interior
import FixedPoints.Cards.GC4.rank_three_stratum_regular_level_set
import FixedPoints.Helpers.N4.TransferNullTeacher

/-!
# Transfer of null sets (the manuscript's route)

Proof of Theorem `generic`, paragraphs "Analytic iterates and the rank of their derivatives",
"Rank three at every finite iteration" and "Pulling back the local null sets".

For `k ≥ 1` write `Φ_k = F^k`, in coordinates `coordMap^[k]`. It is real analytic on the positive
definite interior `𝓔₄°` and `rank Φ_k(R) ≤ 3`, so `Φ_k` maps `𝓔₄°` into the level set
`det = 0` (`GC4.iterate_analytic_rank_three`). Off a null set of starting points,
`rank Φ_k(R) = 3` (`GC4.rank_three_each_iteration_interior`) and `rank DΦ_k(R) ≥ 5`
(`GC4.iterate_rank_drop_null`). At such a point `Φ_k(R)` lies in the rank-three stratum `𝒱₃`,
which near `Φ_k(R)` is the regular level set `det = 0` (`GC4.rank_three_stratum_regular_level_set`),
so `Φ_k` is a submersion into `𝒱₃` there. In a submersion chart `Φ_k` is the projection from six
coordinates onto five, and the inverse image of a set of zero five-dimensional measure is null by
the product formula; the regular set is covered by countably many charts
(`measure_null_of_locally_null`). The remaining starting points lie on the boundary of `𝓔₄`,
a null set (`GC4.boundary_null`). For `k = 0` the set is contained in `S`, which is Lebesgue null.
-/

open Matrix
open MeasureTheory Filter Set
open scoped Topology

namespace FixedPoints.Proofs.GC4.transfer_null_sets

open FixedPoints.Helpers.N4TransferNullTeacher

theorem solution :
    ∀ (S : Set (Fin 6 → ℝ)) (k : ℕ),
  MeasureTheory.Measure.hausdorffMeasure (5 : ℝ) ((EuclideanSpace.equiv (Fin 6) ℝ).symm '' S) = 0 →
    MeasureTheory.volume
      {v : Fin 6 → ℝ |
        NaturalDomain (GC4.corrOfVec v) ∧
        (∀ j : ℕ, j ≤ k → NaturalDomain (pearson^[j] (GC4.corrOfVec v))) ∧
        ∃ z ∈ S, pearson^[k] (GC4.corrOfVec v) = GC4.corrOfVec z} = 0 := by
  classical
  intro S k hS
  -- Five-dimensional null in `𝒱₃ ⊆ ℝ⁶`, read in the coordinates `Fin 6 → ℝ`.
  have hS5 : Measure.hausdorffMeasure (5 : ℝ) S = 0 := hausdorff_five_of_euclidean hS
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `k = 0`: the set lies in `S`, and `S` is null in dimension six.
    have hS6 : volume S = 0 := by
      have h6 : Measure.hausdorffMeasure ((Fintype.card (Fin 6) : ℕ) : ℝ) S = 0 :=
        le_antisymm ((Measure.hausdorffMeasure_mono (by norm_num) S).trans hS5.le) bot_le
      rwa [MeasureTheory.hausdorffMeasure_pi_real] at h6
    refine measure_mono_null ?_ hS6
    rintro v ⟨-, -, z, hz, heq⟩
    rw [Function.iterate_zero, id] at heq
    exact (corrOfVec_injective heq) ▸ hz
  · have hΦ := GC4.iterate_analytic_rank_three k hk
    -- The regular set: `Φ_k(R)` of rank three and `DΦ_k(R)` of rank at least five.
    have hReg : volume {v : Fin 6 → ℝ | (GC4.corrOfVec v).PosDef ∧
        (pearson^[k] (GC4.corrOfVec v)).rank = 3 ∧
        5 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (GC4.coordMap^[k]) v).toLinearMap) ∧
        GC4.coordMap^[k] v ∈ S ∧ (pearson^[k] (GC4.corrOfVec v)).PosSemidef} = 0 := by
      apply measure_null_of_locally_null
      rintro a ⟨hpd, hr3, hr5, -, hpsd⟩
      -- `Φ_k` is analytic at `a`, hence has a strict derivative there.
      have hda : HasStrictFDerivAt (GC4.coordMap^[k]) (fderiv ℝ (GC4.coordMap^[k]) a) a :=
        ((hΦ.1 a hpd).contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero
      have hcorr := (hΦ.2 a hpd).1
      -- `Φ_k(a) ∈ 𝒱₃`, where the stratum is the regular level set `det = 0`.
      obtain ⟨hgan, hg0, -⟩ := GC4.rank_three_stratum_regular_level_set (GC4.coordMap^[k] a)
        (hcorr ▸ hpsd) (hcorr ▸ hr3)
      -- `Φ_k` maps a neighborhood of `a` into `det = 0`, since `rank Φ_k ≤ 3` on `𝓔₄°`.
      have hgΦ : ∀ᶠ v in 𝓝 a, (GC4.corrOfVec (GC4.coordMap^[k] v)).det = 0 := by
        filter_upwards [isOpen_posDef_coords.mem_nhds hpd] with v hv
        rw [(hΦ.2 v hv).1]
        exact det_eq_zero_of_rank_le_three (hΦ.2 v hv).2
      -- A submersion chart at `a`.
      obtain ⟨U, hU, hnull⟩ :=
        submersion_chart_null hda hr5 hgan.differentiableAt hg0 hgΦ
      refine ⟨_ ∩ U, inter_mem_nhdsWithin _ hU, measure_mono_null ?_ (hnull S hS5)⟩
      rintro v ⟨⟨-, -, -, hvS, -⟩, hvU⟩
      exact ⟨hvU, hvS⟩
    refine measure_mono_null ?_
      (measure_union_null (GC4.boundary_null ())
        (measure_union_null (GC4.rank_three_each_iteration_interior k hk)
          (measure_union_null (GC4.iterate_rank_drop_null k hk) hReg)))
    rintro v ⟨hnd, hall, z, hz, heq⟩
    by_cases hpd : (GC4.corrOfVec v).PosDef
    · by_cases h3 : (pearson^[k] (GC4.corrOfVec v)).rank = 3
      · by_cases h5 : Module.finrank ℝ
            (LinearMap.range (fderiv ℝ (GC4.coordMap^[k]) v).toLinearMap) < 5
        · exact Or.inr (Or.inr (Or.inl ⟨hpd, h5⟩))
        · have hz' : GC4.coordMap^[k] v = z :=
            corrOfVec_injective ((hΦ.2 v hpd).1.trans heq)
          exact Or.inr (Or.inr (Or.inr
            ⟨hpd, h3, not_lt.mp h5, hz' ▸ hz, (hall k le_rfl).1⟩))
      · exact Or.inr (Or.inl ⟨hpd, h3⟩)
    · exact Or.inl ⟨⟨hnd.1, hnd.2.1⟩, hpd⟩

end FixedPoints.Proofs.GC4.transfer_null_sets
