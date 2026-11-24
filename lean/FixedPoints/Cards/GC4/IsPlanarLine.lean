-- generated from card 01a1a024-34d5-78b2-9b06-940b531d8524
-- statement-hash: sha256v2:c8a980250429e836f326247375ea0d3b649b784a47cc537846a94c967494896b
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.GC4

def IsPlanarLine :
    Submodule ℝ (Fin 2 → ℝ) → Prop :=
    fun L => Module.finrank ℝ L = 1

end FixedPoints.GC4
