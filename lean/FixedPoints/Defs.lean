import FixedPoints.Namespaces
import FixedPoints.Base
import FixedPoints.Cards.CorankTwo.R
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLenSq
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.D
import FixedPoints.Cards.FixedPointSet
import FixedPoints.Cards.P5.ell
import FixedPoints.Cards.P5.s
import FixedPoints.Cards.P5.u
import FixedPoints.Cards.P5.v
import FixedPoints.Cards.P5.X
import FixedPoints.Cards.P5.A
import FixedPoints.Cards.P5.B
import FixedPoints.Cards.P5.γ
import FixedPoints.Cards.P5.α
import FixedPoints.Cards.P5.η
import FixedPoints.Cards.P5.N
import FixedPoints.Cards.P5.Φ
import FixedPoints.Cards.CorankTwo.Admissible
import FixedPoints.Cards.CorankTwo.μ4
import FixedPoints.Cards.CorankTwo.α
import FixedPoints.Cards.Quintic.q
import FixedPoints.Cards.Quintic.a
import FixedPoints.Cards.Quintic.b
import FixedPoints.Cards.EqualLength.μ
import FixedPoints.Cards.EqualLength.α
import FixedPoints.Cards.EqualLength.R

/-!
# Fixed points of the Pearson map: helper definitions built on definition cards

Every article definition is a definition card (`cards/`, generated into `FixedPoints/Cards/`).
This file keeps the helpers the statements need that the manuscript does not define in a
definition sentence: the Pearson map, equal row lengths, `R(t, c)`, the corank-two `R(v)`,
the quintic bounds, and `IsBranch`. Theorem cards import this module.
-/

open Matrix

namespace FixedPoints

/-- The Pearson map `R ↦ D⁻¹ R H_p R D⁻¹`. -/
noncomputable def pearson {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal (fun i => (rowLen R i)⁻¹) * (R * H p * R) * diagonal (fun i => (rowLen R i)⁻¹)

/-- All centered row lengths are equal. -/
def EqualRowLengths {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ i j, rowLen R i = rowLen R j

namespace P5

/-- `R(t, c) = X Xᵀ`. -/
noncomputable def R (t c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := X t c * (X t c)ᵀ

/-- `c` is a local branch on `|t| < ε`: `c(0) = 0`, real-analytic, and `Φ(c(t), t) = 0`. -/
def IsBranch (ε : ℝ) (cf : ℝ → ℝ) : Prop :=
  cf 0 = 0 ∧ ∀ t, |t| < ε → AnalyticAt ℝ cf t ∧ Φ (cf t) t = 0

end P5

namespace CorankTwo

-- `R(v)` is the card `FixedPoints.Cards.CorankTwo.R` (#46).

end CorankTwo

namespace Quintic

open Polynomial

/-- `A(c) = a(c)³[1 - 4a(c)²]`. -/
noncomputable def A (c : ℝ) : ℝ := a c ^ 3 * (1 - 4 * a c ^ 2)

/-- `B(c) = b(c)³[4b(c)² - 1]`. -/
noncomputable def B (c : ℝ) : ℝ := b c ^ 3 * (4 * b c ^ 2 - 1)

/-- The coefficient domain `0 ≤ c ≤ 1/16`, `|d| ≤ min{A(c), B(c)}`. -/
def Domain (c d : ℝ) : Prop := 0 ≤ c ∧ c ≤ 1 / 16 ∧ |d| ≤ min (A c) (B c)

end Quintic

namespace Core

variable {m : ℕ}

/-- The vector `q` with `q_a = √t_a` (manuscript `thm:weakunique`). -/
noncomputable def q (t : Fin m → ℝ) : Fin m → ℝ := fun a => Real.sqrt (t a)

/-- The weak-coupling kernel `K(τ) = I - τ q qᵀ / p` (manuscript `thm:weakunique`). -/
noncomputable def K (p : ℕ) (t : Fin m → ℝ) (τ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (τ / p) • vecMulVec (q t) (q t)

/-- The core kernel `K₀ = I - q qᵀ / p`, that is `K(1)` (manuscript `sec:weights`). -/
noncomputable def K0 (p : ℕ) (t : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := K p t 1

/-- `ε = 1 - (1/p) Σₐ tₐ` (manuscript `sec:weights`). -/
noncomputable def eps (p : ℕ) (t : Fin m → ℝ) : ℝ := 1 - (∑ a, t a) / p

/-- `E₀ = diag(√αₐ)` (manuscript `sec:weights`). -/
noncomputable def E (α : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun a => Real.sqrt (α a)

open Classical in
/-- `G(K, α)`, the unique positive-definite solution of `G K G = E₀ G E₀` when there is exactly
one (it is, for `K ≻ 0` and `α > 0`, by `posEq_existsUnique`), and `0` otherwise.

The value `0` is a placeholder, not a manuscript value: it is reached only when `K` is not positive
definite or some `αₐ ≤ 0`. Every statement that uses `G`, `Normalized`, `T` or `eta` must therefore
carry `K ≻ 0` (for `K₀`: `tₐ > 0` and `∑ tₐ < p`) and `αₐ > 0` as hypotheses, or it says something
the manuscript does not. -/
noncomputable def G (K : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  if h : ∃! X : Matrix (Fin m) (Fin m) ℝ, X.PosDef ∧ X * K * X = E α * X * E α
  then Classical.choose h.exists else 0

/-- The core-trace (normalization) equation `(rₐ - 1) αₐ + G_aa(α) = nₐ` for positive `α`
(manuscript `eq:coretrace`). Meaningful only for `K ≻ 0`, see `G`; for `K` not positive definite it
reads `(rₐ - 1) αₐ = nₐ`, which the manuscript never asserts. -/
def Normalized (K : Matrix (Fin m) (Fin m) ℝ) (n r α : Fin m → ℝ) : Prop :=
  (∀ a, 0 < α a) ∧ ∀ a, (r a - 1) * α a + G K α a a = n a

/-- The outer map `𝒯ₐ(α) = nₐ αₐ / ((rₐ - 1) αₐ + G_aa(α))` (manuscript `eq:outermap`). -/
noncomputable def T (K : Matrix (Fin m) (Fin m) ℝ) (n r α : Fin m → ℝ) : Fin m → ℝ :=
  fun a => n a * α a / ((r a - 1) * α a + G K α a a)

/-- `ηᵢ = (dᵢ D⁻¹ - I) G eᵢ` with `D = diag(d)` and `G = G(K, d²)`
(manuscript `prop:diagonal-deficit`). -/
noncomputable def eta (K : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) (i : Fin m) : Fin m → ℝ :=
  ((d i) • (diagonal d)⁻¹ - 1) *ᵥ (G K (fun a => d a ^ 2)).col i

end Core

end FixedPoints
