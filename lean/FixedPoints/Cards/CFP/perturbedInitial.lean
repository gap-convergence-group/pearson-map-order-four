-- generated from card 01a12a3b-252f-7743-bb2d-67b9bf42fb5b
-- statement-hash: sha256v2:0a7ac6a688840761f2b3acbd1b0ff232bbe44292a8c6fe43663fe754de45b420
-- Do not edit. Change the card and regenerate.
import FixedPoints.Base
import LeanistCards

open Matrix

namespace FixedPoints.CFP

noncomputable def perturbedInitial :
    ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun u ε =>
      let v := (-u + Real.sqrt (12 - 8 * u ^ 2)) / 3
      let X : Matrix (Fin 4) (Fin 2) ℝ :=
        !![u, Real.sqrt (1 - u ^ 2); u, -Real.sqrt (1 - u ^ 2);
           -v, Real.sqrt (1 - v ^ 2); -v, -Real.sqrt (1 - v ^ 2)]
      let h : Fin 4 → ℝ := ![1, 2, -1, 3]
      let θ : Fin 4 → ℝ := fun i => Complex.arg ⟨X i 0, X i 1⟩
      let Xtilde : Matrix (Fin 4) (Fin 2) ℝ := fun i =>
        ![Real.cos (θ i + ε * h i), Real.sin (θ i + ε * h i)]
      (1 - ε) • (Xtilde * Xtildeᵀ) + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)

end FixedPoints.CFP
