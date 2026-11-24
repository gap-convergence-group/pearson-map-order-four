import Mathlib

/-! Helper for the definition cards of `global_convergence_n4` in Steps 3–6 of the proof of Theorem
`generic` (L3934–L4221): the angular parameters of a rank-two fixed point, the Schur complement of a
leading block, the blocks `A₂`, `B₀` of a linear map, and the normal-form parameters. They have no
card of their own; the definition cards `GC4.angR`, `GC4.angChart` and `GC4.normalCoordInv` and the
theorem cards of these steps use them.

The angular parameters are `w : Fin 6 → ℝ` with `w = (θ₂, θ₃, θ₄, E₁₁, E₁₂, E₂₂)`, ordered as in
L4033.

Card bodies cannot carry comments, so the conditions under which the values of these definition
cards mean what the draft says are recorded here. Each statement that uses one of these has to
carry its condition.

* `GC4.stratumV3`: no condition. Unit diagonal is built into `GC4.corrOfVec`.
* `GC4.angR w`: `w 3 ≤ 1` and `w 5 ≤ 1`, so that the square roots `√(1 - E₁₁)`, `√(1 - E₂₂)` are of
  nonnegative numbers; only then does `GC4.angR w` have unit diagonal. Otherwise Lean's square root
  of a negative number is `0` and the value means nothing. It gives coordinates only where moreover
  `sin θ₂ ≠ 0`; `GC4.angDomain` (`0 < θ₂ < π`, `E₁₁ < 1`, `E₂₂ < 1`) is the set the cards use.
* `GC4.angChart σ w`: as for `GC4.angR w`. It is the off-diagonal vector of the matrix whose
  relabelling by `σ` is `GC4.angR w`, i.e.
  `(GC4.corrOfVec (GC4.angChart σ w)).submatrix σ σ = GC4.angR w` when `GC4.angR w` has unit
  diagonal.
* `GC4.normalCoordInv σ w₀ L Q p`: `(GC4.blockA2 L).det ≠ 0` (it uses `(GC4.blockA2 L)⁻¹`, and
  Lean's inverse of a singular matrix is `0`), and `GC4.normalParam w₀ L Q p ∈ GC4.angDomain`, the
  set on which `GC4.angChart` gives coordinates. It sets `E = E_* + e` with `E_* = GC4.eCoord w₀`;
  this is the draft's `E = e` (L4091) exactly when `GC4.eCoord w₀ = 0`, which every statement using
  it assumes.
* `GC4.retainedRankThree W`: `W ⊆ GC4.coordDomain`, where `GC4.coordMap` is the Pearson map, so
  that every iterate is the Pearson iterate.
-/

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

/-- `e = (E₁₁, E₁₂, E₂₂)`: the transverse part of the angular parameters (L4058). -/
def eCoord (w : Fin 6 → ℝ) : Fin 3 → ℝ := ![w 3, w 4, w 5]

/-- The symmetric `2 × 2` matrix with entries `(e₁, e₂, e₃) = (E₁₁, E₁₂, E₂₂)`. -/
def symTwo (e : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![e 0, e 1; e 1, e 2]

/-- `(M₁₁, M₁₂, M₂₂)` for a `2 × 2` matrix; inverse of `symTwo` on symmetric matrices. -/
def symVec (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ := ![M 0 0, M 0 1, M 1 1]

/-- The matrix `E` of the angular parameters. -/
def angE (w : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := symTwo (eCoord w)

/-- `X(ξ, E)` of L3988–L3999. Meaningful for `w 3 ≤ 1`, `w 5 ≤ 1`. -/
noncomputable def angX (w : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0;
     Real.cos (w 0), Real.sin (w 0);
     Real.sqrt (1 - w 3) * Real.cos (w 1), Real.sqrt (1 - w 3) * Real.sin (w 1);
     Real.sqrt (1 - w 5) * Real.cos (w 2), Real.sqrt (1 - w 5) * Real.sin (w 2)]

/-- `Z = (0_{2×2}; I₂)` of L3999–L4002. -/
def angZ : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 0, 0; 1, 0; 0, 1]

/-- Where the angular parameters are used: `0 < θ₂ < π` (L3981) and `E₁₁, E₂₂ < 1`. -/
def angDomain : Set (Fin 6 → ℝ) :=
  {w | 0 < w 0 ∧ w 0 < Real.pi ∧ w 3 < 1 ∧ w 5 < 1}

/-- The Schur complement of the leading `2 × 2` block of a `4 × 4` matrix (L4012, appendix
L2980–L2987). Meaningful when the leading block is invertible. -/
noncomputable def schurTail (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (M.submatrix finSumFinEquiv finSumFinEquiv :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toBlocks₂₂ -
    (M.submatrix finSumFinEquiv finSumFinEquiv :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toBlocks₂₁ *
    ((M.submatrix finSumFinEquiv finSumFinEquiv :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toBlocks₁₁)⁻¹ *
    (M.submatrix finSumFinEquiv finSumFinEquiv :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toBlocks₁₂

/-- `A₂`: the `ξ`-to-`ξ` block of a linear map of the angular parameters (L4033–L4040). -/
noncomputable def blockA2 (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => L (Pi.single (Fin.castAdd 3 j) 1) (Fin.castAdd 3 i)

/-- `B₀`: the `E`-to-`ξ` block of a linear map of the angular parameters (L4040). -/
noncomputable def blockB0 (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => L (Pi.single (Fin.natAdd 3 j) 1) (Fin.castAdd 3 i)

/-- The angular parameters `(ξ, E)` of the normal-form point `((s, e), y)` (L4055–L4091):
`x̂ = Q⁻¹ (s, y)` undoes the splitting along the generalized eigenspaces, `x = x̂ - A₂⁻¹ B₀ e`
undoes the shear `x̂ = x + A₂⁻¹ B₀ e`, `ξ = ξ_* + x`, and `E = E_* + e`, where `E_* = eCoord w₀`;
this is `E = e` (E unchanged, as at L4091) exactly when `eCoord w₀ = 0`, which every statement using it
assumes. Meaningful when `(blockA2 L).det ≠ 0`. -/
noncomputable def normalParam (w₀ : Fin 6 → ℝ)
    (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) {u : ℕ}
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
    (p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) : Fin 6 → ℝ :=
  w₀ + Fin.append (Q.symm (p.1.1, p.2) - (blockA2 L)⁻¹ *ᵥ (blockB0 L *ᵥ p.1.2)) p.1.2

end FixedPoints.GC4
