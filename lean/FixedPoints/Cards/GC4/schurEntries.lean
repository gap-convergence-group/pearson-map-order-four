-- generated from card 01a1d5d9-cf1a-739d-9775-10abe2b07946
-- statement-hash: sha256v2:2a298952557453569258ea65b07895e3b2c1f79162d1c642380bc74e435b8fa0
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

noncomputable def schurEntries :
    (Fin 6 → ℝ) → (Fin 3 → ℝ) :=
    fun v =>
      ![1 - (v 0 ^ 2 - 2 * v 1 * v 0 * v 3 + v 3 ^ 2) / (1 - v 1 ^ 2),
        v 4 - (v 0 * v 2 - v 1 * (v 0 * v 5 + v 2 * v 3) + v 3 * v 5) / (1 - v 1 ^ 2),
        1 - (v 2 ^ 2 - 2 * v 1 * v 2 * v 5 + v 5 ^ 2) / (1 - v 1 ^ 2)]

end FixedPoints.GC4
