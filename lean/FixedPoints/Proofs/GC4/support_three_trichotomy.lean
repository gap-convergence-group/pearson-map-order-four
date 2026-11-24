import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.GC4.rank_three_fixed_points_by_kernel
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.GC4.limits_positive_support_three
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.support_three_trichotomy

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hLegal : GC4.IsLegalOrbit R)
    (hSector : ∀ k, (R k).rank = 3 ∧
      ∃ w : Fin 4 → ℝ, GC4.HasPositiveSupport w 3 ∧ w 3 = 0 ∧
        LinearMap.ker (R k).mulVecLin = Submodule.span ℝ {w}),
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
    Filter.Tendsto R Filter.atTop (nhds L) ∧ L ∈ FixedPointSet 4 ∧
    ∃! i : Fin 3,
      ![(R 0 ∈ FPC.Orb FPC.U ∧ ∀ k, R k = R 0),
        (¬ GC4.IsStationary R ∧ L.rank = 3 ∧ L ∈ FPC.Orb FPC.V),
        (¬ GC4.IsStationary R ∧ L.rank ≤ 2)] i := by
  intro R hLegal hSector
  by_cases hs : GC4.IsStationary R
  · have hconst (k : ℕ) : R k = R 0 := by
      induction k with
      | zero => rfl
      | succ k ih => exact (hs k).trans ih
    obtain ⟨hr, w, hw, _, hker⟩ := hSector 0
    have hf : pearson (R 0) = R 0 := (hLegal.2 0).symm.trans (hs 0)
    have hU := ((FixedPoints.GC4.rank_three_fixed_points_by_kernel (R 0)).1
      (hLegal.1 0) hf hr w hker).2.1 hw
    have hmem := ((FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points
      (by decide)).2 (R 0) hU).2.1
    have hlim : Filter.Tendsto R Filter.atTop (nhds (R 0)) := by
      have heq : R = fun _ => R 0 := funext hconst
      exact heq ▸ tendsto_const_nhds
    refine ⟨R 0, hlim, hmem, 0, ⟨hU, hconst⟩, ?_⟩
    intro i hi
    fin_cases i
    · rfl
    · exact (hi.1 hs).elim
    · exact (hi.1 hs).elim
  · have hnc : ¬ (∀ k, R k = R 0) := by
      intro hc
      exact hs (fun k => (hc (k + 1)).trans (hc k).symm)
    obtain ⟨L, hmem, hlim, hl⟩ :=
      (FixedPoints.GC4.limits_positive_support_three R hLegal hs
        (fun k => (hSector k).1) (by
          intro k
          obtain ⟨w, hw, hz, hk⟩ := (hSector k).2
          exact ⟨w, hk, hw, hz⟩)).2
    refine ⟨L, hlim, hmem, ?_⟩
    rcases hl with hlow | ⟨hr, hV⟩
    · refine ⟨2, ⟨hs, hlow⟩, ?_⟩
      intro i hi
      fin_cases i
      · exact (hnc hi.2).elim
      · have hr : L.rank = 3 := hi.2.1
        omega
      · rfl
    · refine ⟨1, ⟨hs, hr, hV⟩, ?_⟩
      intro i hi
      fin_cases i
      · exact (hnc hi.2).elim
      · rfl
      · have hlow : L.rank ≤ 2 := hi.2
        omega

end FixedPoints.Proofs.GC4.support_three_trichotomy
