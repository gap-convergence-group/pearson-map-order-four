import Mathlib

/-!
# Fixed points of the Pearson map: helper definitions without cards

Definitions the manuscript does not define in a definition sentence, and that depend on no
definition card. Article definitions live in theorem cards (`cards/`) and are generated into
`FixedPoints/Cards/`; see `FixedPoints.Defs` for the helpers that build on them.
-/

open Matrix

namespace FixedPoints

/-- The all-ones vector `𝟙` in `ℝ^p`. -/
def ones (p : ℕ) : Fin p → ℝ := fun _ => 1

/-- The all-ones matrix `𝟙𝟙ᵀ`. -/
def onesMat (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ => 1

/-- The range of a matrix, as a subspace of `ℝ^p`. -/
def range {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin m → ℝ) :=
  LinearMap.range M.mulVecLin

/-- `P` is an orthogonal projection: `P² = P` and `Pᵀ = P`. -/
def IsOrthProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P * P = P ∧ Pᵀ = P

namespace PosEq

open scoped MatrixOrder

variable {m : ℕ}

/-- `B = K^{1/2} E K^{-1/2}`. Ledger `01a0d5c8-710a-7ea4-8778-b4cce6088094`. -/
noncomputable def Bmat (K E : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  CFC.sqrt K * E * (CFC.sqrt K)⁻¹

/-- The iteration `Y₀ = I`, `Y_{n+1} = (B Yₙ Bᵀ)^{1/2}`.
Ledger `01a0d5c8-710a-7ea4-8778-b4cce6088094`. -/
noncomputable def Y (K E : Matrix (Fin m) (Fin m) ℝ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | n + 1 => CFC.sqrt (Bmat K E * Y K E n * (Bmat K E)ᵀ)

/-- `G = K^{-1/2} Y K^{-1/2}`. -/
noncomputable def G (K Yst : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (CFC.sqrt K)⁻¹ * Yst * (CFC.sqrt K)⁻¹

end PosEq

namespace EqualLength

/-- `q = diag Q`. -/
def qd {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) : Fin p → ℝ := fun i => Q i i

/-- The admissible projections: orthogonal projection `Q` of rank `k - 1` with
`Q𝟙 = 0`, `Qq = 0`, `q = diag Q`. Ledger `01a0d5c8-713c-7f6a-b4bf-a6c2b3c11602`. -/
def Admissible {p : ℕ} (k : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsOrthProj Q ∧ Q.rank = k - 1 ∧ Q *ᵥ ones p = 0 ∧ Q *ᵥ qd Q = 0

end EqualLength

namespace ThreeCore

open Polynomial

/-- The quintic `Q(z)` whose two positive roots give the other two core ratios.
Ledger `01a0d5c8-711f-7685-94af-1e1b95541e0e`. -/
noncomputable def Qpoly : ℝ[X] :=
  C 15754035361789987432285620 * X ^ 5 + C 49669394208723150685789502 * X ^ 4
    + C 71796232607741822447277582 * X ^ 3 - C 25236022894291867652659817 * X ^ 2
    - C 784960138316558737684878220 * X + C 689599842761801193573672035

end ThreeCore

end FixedPoints
