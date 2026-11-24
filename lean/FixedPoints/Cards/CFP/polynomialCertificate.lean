-- generated from card 01a12a3b-24f1-7783-9987-adc88a4e7ad2
-- statement-hash: sha256v2:a66be0b1f1970cfbc09f9448afdb57b5497ec041a3ed4f10904be27a08a02403
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix MvPolynomial

namespace FixedPoints.CFP

noncomputable def polynomialCertificate :
    Fin 4 → Fin 4 → MvPolynomial (Fin 3) ℚ :=
    by
      classical
      let w : MvPolynomial (Fin 3) ℚ := X 0
      let v : MvPolynomial (Fin 3) ℚ := X 1
      let u : MvPolynomial (Fin 3) ℚ := X 2
      let f₁ := 3 * u ^ 2 + 2 * u * v + 3 * v ^ 2 - MvPolynomial.C (4 : ℚ)
      let f₂ := w ^ 2 - (1 - u ^ 2) * (1 - v ^ 2)
      let basis : Fin 2 → MvPolynomial (Fin 3) ℚ :=
        ![3 * f₂ - (1 - u ^ 2) * f₁, f₁]
      let order : MonomialOrder (Fin 3) := MonomialOrder.lex
      have hb : ∀ i, IsUnit (order.leadingCoeff (basis i)) := by
        intro i
        apply order.isUnit_leadingCoeff.mpr
        intro hz
        have hc := congrArg MvPolynomial.constantCoeff hz
        fin_cases i <;> norm_num [basis, f₁, f₂, u, v, w] at hc
        norm_num only [map_ofNat] at hc
      let A := 2 * u ^ 2 - 1
      let B := 2 * v ^ 2 - 1
      let C := -u * v + w
      let D := -u * v - w
      let entries : Fin 4 → Fin 4 → MvPolynomial (Fin 3) ℚ :=
        ![![1, A, C, D], ![A, 1, D, C], ![C, D, 1, B], ![D, C, B, 1]]
      exact fun i j =>
        let f := (∑ k, entries i k * entries k j)
          - MvPolynomial.C (1 / 4 : ℚ) * (∑ k, entries i k) * (∑ k, entries k j)
          - (u + v) ^ 2 * entries i j
        Classical.choose (Classical.choose_spec (order.div hb f))

end FixedPoints.CFP
