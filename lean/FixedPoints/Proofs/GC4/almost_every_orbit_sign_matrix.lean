import FixedPoints.Defs
import FixedPoints.GC4Defs
import FixedPoints.GC4Coords
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.retained_rank_three_part_few_parameters
import FixedPoints.Helpers.N4.AlmostEveryTeacher

/-!
# Almost every orbit converges to a sign matrix (the manuscript's route)

Proof of Theorem `generic` in `global_convergence_n4`, L3934–L4297 (Steps 6–10). The non-sign
fixed points are covered by countably many retaining neighbourhoods `W j`
(`GC4.countable_cover_retaining_nbhds`). The set `N j = GC4.retainedRankThree (W j)` of rank-three
points whose forward orbit stays in `W j` has zero five-dimensional Hausdorff measure: at `P`, `Q`,
`T` it is a Lipschitz graph over the `5 - u ≤ 2` contracting coordinates
(`GC4.retained_rank_three_lipschitz_graph`, packaged in the cover), and at a rank-two fixed point
it lies in the image of a locally Lipschitz map with `(3 - u) + 2 < 5` parameters
(`GC4.retained_rank_three_part_few_parameters`); in both cases
`GC4.lipschitz_image_hausdorff_null` applies. Its preimages under the iterates are null
(`GC4.transfer_null_sets`). Off the boundary (`GC4.boundary_null`) and off the starts with an
iterate of rank other than three (`GC4.rank_three_each_iteration_interior`), an orbit converging
(`GC4.global_convergence_order_four`) to a non-sign fixed point has its tail in some `N j`, so its
start lies in one of these preimages. The assembly is
`FixedPoints.Helpers.N4AlmostEveryTeacher.almost_every_sign_matrix`.
-/

namespace FixedPoints.Proofs.GC4.almost_every_orbit_sign_matrix

theorem solution :
    ∀ (_ : Unit),
  (0 < MeasureTheory.volume
    {v : Fin 6 → ℝ | NaturalDomain (GC4.corrOfVec v)}) ∧
  MeasureTheory.volume
    {v : Fin 6 → ℝ |
      NaturalDomain (GC4.corrOfVec v) ∧
      ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
        GC4.IsLegalOrbit R → R 0 = GC4.corrOfVec v →
        ¬ (∃ S : Matrix (Fin 4) (Fin 4) ℝ,
          S ∈ GC4.SignFixed ∧ Filter.Tendsto R Filter.atTop (nhds S))} = 0 := by
  intro _
  refine FixedPoints.Helpers.N4AlmostEveryTeacher.almost_every_sign_matrix ?_
  intro v₀ σ w₀ Dc L u Q C A f g r W ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have h := GC4.retained_rank_three_part_few_parameters v₀ σ w₀ Dc L u Q C A f g r W ψ
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  exact ⟨h.2.1, h.2.2.2.1⟩

end FixedPoints.Proofs.GC4.almost_every_orbit_sign_matrix
