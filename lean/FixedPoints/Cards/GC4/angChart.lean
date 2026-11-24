-- generated from card 01a20791-1596-7e0a-bf8d-65b7c23e62ae
-- statement-hash: sha256v2:7f56cf537a25d2f3ca8c190eddd5bd7790bbbb0a9e23f372f35db6bc897e102c
-- Do not edit. Change the card and regenerate.
import FixedPoints.Cards.GC4.angR
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def angChart :
    ∀ (σ : Equiv.Perm (Fin 4)) (w : Fin 6 → ℝ), Fin 6 → ℝ :=
    fun σ w =>
      ![angR w (σ.symm 0) (σ.symm 1), angR w (σ.symm 0) (σ.symm 2), angR w (σ.symm 0) (σ.symm 3),
        angR w (σ.symm 1) (σ.symm 2), angR w (σ.symm 1) (σ.symm 3), angR w (σ.symm 2) (σ.symm 3)]

end FixedPoints.GC4
