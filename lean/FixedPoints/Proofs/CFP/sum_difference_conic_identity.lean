import FixedPoints.Defs
import FixedPoints.Group
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.sum_difference_conic_identity

theorem solution :
    ∀ (u v s t : ℝ), u ∈ Set.Icc (1 / 3 : ℝ) 1 →
  v = (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3 →
  s = u + v →
  t = u - v →
  2 * s ^ 2 + t ^ 2 = 4 := by
  intro u v s t hu hv hs ht
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu2 : u ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu.2)]
  have hrad : 0 ≤ 12 - 8 * u ^ 2 := by linarith
  rw [hs, ht, hv]
  nlinarith [Real.sq_sqrt hrad]

end FixedPoints.Proofs.CFP.sum_difference_conic_identity
