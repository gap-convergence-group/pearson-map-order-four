-- generated from card 01a1a024-34ab-7977-aa7f-35e15c074eb8
-- statement-hash: sha256v2:3da8dc350ae9ffb5d59cd7d5bea6b6a1178499e7f07ac7a9be2d73bf2945f0f5
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def antipodalMax :
    ℝ → ℝ → ℝ :=
    fun a b => max |a| |b|

end FixedPoints.GC4
