-- generated from card 01a12a3b-23f7-7578-baf0-57aea98ee92c
-- statement-hash: sha256v2:e2060743ebb2bc6ba6c694bcf3f071cc7aa560263202cd63c1aa9291d53ed390
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.FPC

noncomputable def cStar :
    ℝ :=
    by
      classical
      exact if h : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
          33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0
        then Classical.choose h.exists else 0

end FixedPoints.FPC
