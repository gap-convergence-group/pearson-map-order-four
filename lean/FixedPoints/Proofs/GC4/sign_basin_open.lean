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
import FixedPoints.Cards.GC4.neighborhood_s_captures_legal_orbits
import FixedPoints.Cards.CFP.natural_domain_rank_forward_invariance
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.sign_basin_open

lemma iterates_legal (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : NaturalDomain A) :
    GC4.IsLegalOrbit (fun n : ℕ => (pearson^[n]) A) := by
  refine ⟨fun n => ?_, fun n => Function.iterate_succ_apply' pearson n A⟩
  exact (CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.2.2.2 A hA n |>.1

lemma orbit_eq_iterates (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : R 0 = A) (n : ℕ) : R n = (pearson^[n]) A := by
  induction n with
  | zero => exact hA
  | succ n ih => rw [hR.2 n, ih, Function.iterate_succ_apply']

lemma pearson_continuous_on :
    ContinuousOn (@pearson 4) {A | NaturalDomain A} := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun A : {A : Matrix (Fin 4) (Fin 4) ℝ // NaturalDomain A} =>
    pearson A.val)
  have hmul : Continuous
      (fun A : {A : Matrix (Fin 4) (Fin 4) ℝ // NaturalDomain A} =>
        A.val * H 4 * A.val) :=
    (continuous_subtype_val.matrix_mul continuous_const).matrix_mul continuous_subtype_val
  have hlen (i : Fin 4) : Continuous
      (fun A : {A : Matrix (Fin 4) (Fin 4) ℝ // NaturalDomain A} => rowLen A.val i) :=
    Real.continuous_sqrt.comp (hmul.matrix_elem i i)
  have hdiag : Continuous
      (fun A : {A : Matrix (Fin 4) (Fin 4) ℝ // NaturalDomain A} =>
        diagonal (fun i => (rowLen A.val i)⁻¹)) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    apply (hlen i).inv₀
    intro A
    exact ne_of_gt
      (((CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.2.2.2
        A.val A.property 0).2 i)
  exact (hdiag.matrix_mul hmul).matrix_mul hdiag

theorem solution :
    ∀ S : Matrix (Fin 4) (Fin 4) ℝ, S ∈ GC4.SignFixed →
  IsOpen {R₀ : {A : Matrix (Fin 4) (Fin 4) ℝ // NaturalDomain A} |
    ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
      GC4.IsLegalOrbit R → R 0 = R₀.val →
        Filter.Tendsto R Filter.atTop (nhds S)} := by
  intro S hS
  obtain ⟨U, hU, hcapture⟩ := GC4.neighborhood_s_captures_legal_orbits S hS
  obtain ⟨V, hVU, hV, hSV⟩ := mem_nhds_iff.mp hU
  apply isOpen_iff_mem_nhds.mpr
  intro A hA
  have hlim := hA (fun n : ℕ => (pearson^[n]) A.val)
    (iterates_legal A.val A.property) rfl
  obtain ⟨n, hn⟩ := (hlim.eventually_mem (hV.mem_nhds hSV)).exists
  have hmap : Set.MapsTo (@pearson 4) {A | NaturalDomain A}
      {A | NaturalDomain A} := by
    intro B hB
    exact ((CFP.natural_domain_rank_forward_invariance 4 (by norm_num)).2.2.1 B hB).2.2
  have hcont : Continuous
      (fun B : {B : Matrix (Fin 4) (Fin 4) ℝ // NaturalDomain B} =>
        (pearson^[n]) B.val) :=
    (pearson_continuous_on.iterate hmap n).comp_continuous
      continuous_subtype_val (fun B => B.property)
  apply Filter.mem_of_superset ((hV.preimage hcont).mem_nhds hn)
  intro B hB R hR hR0
  apply hcapture R hR
  refine ⟨n, ?_⟩
  rw [orbit_eq_iterates R hR B.val hR0 n]
  exact hVU hB

end FixedPoints.Proofs.GC4.sign_basin_open
