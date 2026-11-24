-- generated from card 01a20791-1598-7526-a343-709bf10dfd7f
-- statement-hash: sha256v2:172ed029d7bba5b2ae91802dd5afb3d962bad2479f0dcb04a3caf7e0e9cb366f
-- Do not edit. Change the card and regenerate.
import FixedPoints.GC4Angular
import FixedPoints.Cards.GC4.angChart
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def normalCoordInv :
    ∀ (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) {u : ℕ}
      (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
      (p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)), Fin 6 → ℝ :=
    fun σ w₀ L {u} Q p =>
      angChart σ (normalParam w₀ L Q p)

end FixedPoints.GC4
