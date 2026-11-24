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
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.retained_points_lipschitz_graph

theorem solution :
    ∀ (E₁ : Type*) (E₂ : Type*)
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  (W : Set (E₁ × E₂)) (f : E₁ × E₂ → E₁ × E₂)
  (a b ε : ℝ),
  Bornology.IsBounded W →
  0 ≤ a → 0 < b → 0 ≤ ε →
  1 < b - 2 * ε → a + 2 * ε ≤ b - 2 * ε →
  (∀ x ∈ W, ∀ y ∈ W,
    b * ‖x.2 - y.2‖ - ε * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) ≤
      ‖(f x).2 - (f y).2‖ ∧
    ‖(f x).1 - (f y).1‖ ≤
      a * ‖x.1 - y.1‖ + ε * (‖x.1 - y.1‖ + ‖x.2 - y.2‖)) →
  ∀ p q : E₁ × E₂,
    p ∈ W → q ∈ W →
    (∀ k : ℕ, f^[k] p ∈ W) →
    (∀ k : ℕ, f^[k] q ∈ W) →
    ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖ := by
  intro E₁ E₂ _ _ _ _ W f a b ε hW ha _hb hε hgrowth hsep hf p q _hp _hq hp hq
  by_contra h
  have hlt : ‖p.1 - q.1‖ < ‖p.2 - q.2‖ := lt_of_not_ge h
  have hpos : 0 < ‖p.2 - q.2‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hlam : 0 ≤ b - 2 * ε := by linarith
  have hstep (x y : E₁ × E₂) (hx : x ∈ W) (hy : y ∈ W)
      (hc : ‖x.1 - y.1‖ ≤ ‖x.2 - y.2‖) :
      ‖(f x).1 - (f y).1‖ ≤ ‖(f x).2 - (f y).2‖ ∧
      (b - 2 * ε) * ‖x.2 - y.2‖ ≤ ‖(f x).2 - (f y).2‖ := by
    obtain ⟨hlower, hupper⟩ := hf x hx y hy
    have he := mul_nonneg hε (sub_nonneg.mpr hc)
    have ha' := mul_nonneg ha (sub_nonneg.mpr hc)
    have hs := mul_nonneg (sub_nonneg.mpr hsep) (norm_nonneg (x.2 - y.2))
    constructor <;> nlinarith
  have horbit (n : ℕ) :
      ‖(f^[n] p).1 - (f^[n] q).1‖ ≤ ‖(f^[n] p).2 - (f^[n] q).2‖ ∧
      (b - 2 * ε) ^ n * ‖p.2 - q.2‖ ≤ ‖(f^[n] p).2 - (f^[n] q).2‖ := by
    induction n with
    | zero => simpa using And.intro hlt.le (le_refl ‖p.2 - q.2‖)
    | succ n ih =>
      obtain ⟨hc, hg⟩ := hstep (f^[n] p) (f^[n] q) (hp n) (hq n) ih.1
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨hc, ?_⟩
      calc
        (b - 2 * ε) ^ (n + 1) * ‖p.2 - q.2‖ =
            (b - 2 * ε) * ((b - 2 * ε) ^ n * ‖p.2 - q.2‖) := by ring
        _ ≤ (b - 2 * ε) * ‖(f^[n] p).2 - (f^[n] q).2‖ :=
          mul_le_mul_of_nonneg_left ih.2 hlam
        _ ≤ ‖(f (f^[n] p)).2 - (f (f^[n] q)).2‖ := hg
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hW
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖p.2 - q.2‖) hgrowth
  have hlarge : C < (b - 2 * ε) ^ n * ‖p.2 - q.2‖ :=
    (div_lt_iff₀ hpos).mp hn
  have hbound : ‖(f^[n] p).2 - (f^[n] q).2‖ ≤ C := by
    calc
      ‖(f^[n] p).2 - (f^[n] q).2‖ ≤ ‖f^[n] p - f^[n] q‖ :=
        norm_snd_le (f^[n] p - f^[n] q)
      _ = dist (f^[n] p) (f^[n] q) := (dist_eq_norm _ _).symm
      _ ≤ C := hC (hp n) (hq n)
  exact (not_lt_of_ge ((horbit n).2.trans hbound)) hlarge

end FixedPoints.Proofs.GC4.retained_points_lipschitz_graph
