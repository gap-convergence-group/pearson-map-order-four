-- generated from card 01a0e698-bfbd-7280-97ca-f898d3cf7961
-- statement-hash: sha256v2:3a0dc96625ac21d4828d488a9f2dbd742f13bc6fc1415a814f9194c3953c9f36
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.PartialCoreFinite.finiteness_of_core_roots_under_partial

open scoped BigOperators

namespace FixedPoints.PartialCoreFinite

theorem finiteness_of_core_roots_under_partial :
    ∀ (p k : ℕ) (t : Fin k → ℝ) (r : Fin k → ℕ),
      (∀ i, 0 < t i) →
      (∑ i, t i) < (p : ℝ) →
      ({i : Fin k |
        (r i : ℝ) - 1 ≤
          ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
            (1 + t i / ((p : ℝ) - ∑ j, t j))} : Set (Fin k)).Subsingleton →
      ∀ n : Fin k → ℝ, (∀ i, 0 < n i) →
        {α : Fin k → ℝ |
          Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) α}.Finite := by exact_reverting @Proofs.PartialCoreFinite.finiteness_of_core_roots_under_partial.solution

end FixedPoints.PartialCoreFinite
