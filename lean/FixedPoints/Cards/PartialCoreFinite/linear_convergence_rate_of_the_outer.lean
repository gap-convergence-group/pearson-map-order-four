-- generated from card 01a0e698-bfbc-7eac-8f94-ef1eaf426c67
-- statement-hash: sha256v2:256acfa6681bc7de0b05a3704dd01b7674ad22b8eaf931e4e42e1b08adb87922
-- Do not edit. Change the card and regenerate.
import FixedPoints.Defs
import LeanistCards
import FixedPoints.Proofs.PartialCoreFinite.linear_convergence_rate_of_the_outer

open Filter
open scoped Topology

namespace FixedPoints.PartialCoreFinite

theorem linear_convergence_rate_of_the_outer :
    ∀ (p k : ℕ) (t n : Fin (k + 1) → ℝ) (r : Fin (k + 1) → ℕ)
      (ht : ∀ i, 0 < t i)
      (htsum : (∑ i, t i) < (p : ℝ))
      (hn : ∀ i, 0 < n i)
      (hfull : ∀ i,
        ((1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) *
          (1 + t i / ((p : ℝ) - ∑ j, t j)) < (r i : ℝ) - 1),
      sSup (Set.range (fun i : Fin (k + 1) =>
        (1 + t i / ((p : ℝ) - ∑ j, t j)) *
          (1 + (1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) /
          ((r i : ℝ) - 1 + (1 + t i / ((p : ℝ) - ∑ j, t j))))) < 1 ∧
      ∀ (α₀ : Fin (k + 1) → ℝ), (∀ i, 0 < α₀ i) →
        ∃ αstar : Fin (k + 1) → ℝ,
          Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ)) αstar ∧
          (∀ (j : ℕ) (i : Fin (k + 1)),
            0 < ((Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j] α₀) i) ∧
          Tendsto (fun j : ℕ => (Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j] α₀)
            atTop (𝓝 αstar) ∧
          ∀ j : ℕ,
            ‖(fun i => Real.log (((Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j + 1] α₀) i) -
              Real.log (αstar i))‖ ≤
            sSup (Set.range (fun i : Fin (k + 1) =>
              (1 + t i / ((p : ℝ) - ∑ l, t l)) *
                (1 + (1 + Core.eps p t) / (2 * Real.sqrt (Core.eps p t))) /
                ((r i : ℝ) - 1 + (1 + t i / ((p : ℝ) - ∑ l, t l))))) *
              ‖(fun i => Real.log (((Core.T (Core.K0 p t) n (fun i => (r i : ℝ)))^[j] α₀) i) -
                Real.log (αstar i))‖ := by exact_reverting @Proofs.PartialCoreFinite.linear_convergence_rate_of_the_outer.solution

end FixedPoints.PartialCoreFinite
