-- generated from card 01a0dd3e-1fd1-7385-a0cd-562d32c42628
-- statement-hash: sha256v2:fab8985cfb73c53f9a299813a0fadcf119c7719bb031bbc8a0b7fcdb841f5f61
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import FixedPoints.Cards.P5.s
import LeanistCards

open Matrix

namespace FixedPoints.P5

noncomputable def v :
    ∀ (t c : ℝ), ℝ :=
    fun t c =>
      (s t c - t) / 2

end FixedPoints.P5
