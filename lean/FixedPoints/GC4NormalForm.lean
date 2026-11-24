import FixedPoints.GC4Angular
import FixedPoints.Cards.H
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.angR
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.normalCoordInv
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.T

/-! Helper for the theorem cards of `global_convergence_n4` in Steps 3–6 of the proof of Theorem
`generic` (L3934–L4221): the matrices `W` and `D_tail⁻¹` of the transverse update, the normal form
of the Pearson map near a rank-two fixed point, the retained-orbit property, and the two kinds of
retaining neighbourhood. They have no card of their own. The last four package the conclusions of
the cards on the normal form (72d6), the center-stable graph (72da) and the retaining
neighbourhoods at `P`, `Q`, `T` (2fa9), so that the statements of later cards can name them.

Conditions under which the values mean what the draft says (each statement using one of these
carries its condition):

* `GC4.schurW w`: `(GC4.angX w)ᵀ H (GC4.angX w)` invertible, under the conditions of `GC4.angX`
  (`w 3 ≤ 1`, `w 5 ≤ 1`).
* `GC4.dTailInv w`: the centered row lengths of rows `2`, `3` of `GC4.angR w` positive.
* `GC4.IsNormalForm`, `GC4.RetainsOnGraph`, `GC4.RankThreeRetainingNbhd` and
  `GC4.RankTwoRetainingNbhd`: propositions; their conditions are part of their statements.
-/

open Matrix
open scoped ContDiff

namespace FixedPoints.GC4

/-- `W = Zᵀ (H - H X S⁻¹ Xᵀ H) Z` with `S = Xᵀ H X` (L4023–L4027, appendix L2975–L2980), at the
angular parameters `w`. Meaningful when `S` is invertible, under the conditions of `angX`. -/
noncomputable def schurW (w : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  angZᵀ * (H 4 - H 4 * angX w * ((angX w)ᵀ * H 4 * angX w)⁻¹ * (angX w)ᵀ * H 4) * angZ

/-- `D_tail⁻¹`: the inverse of the lower `2 × 2` block of the normalizing matrix
`D = diag((RHR)₁₁^{1/2}, …, (RHR)₄₄^{1/2})` of `R = angR w` (L4025). Meaningful when the two
centered row lengths are positive. -/
noncomputable def dTailInv (w : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(rowLen (angR w) 2)⁻¹, (rowLen (angR w) 3)⁻¹]

/-- The normal form of the Pearson map near a rank-two fixed point (card 72d6, L4061–L4091),
for the data `u, Q, C, A, f, g, r`:
`u ≥ 1`; `A₂` is invertible; `Q` block-diagonalizes `A₂` into `Cₛ ⊕ A` with `C (s, e) = (Cₛ s, 0)`
(so `Q` splits `x̂` along the generalized eigenspaces for eigenvalues of modulus at most one and
greater than one); `ρ(C) ≤ 1`, `ρ(A⁻¹) < 1`; `f, g` are smooth on the ball of radius `r`, vanish
with their derivative at `0`; on that ball the angular parameters stay in `angDomain`,
`normalCoordInv` is injective, and the Pearson
map reads `(v, y) ↦ (C v + f(v, y), A y + g(v, y))`. -/
def IsNormalForm (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
    (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (u : ℕ)
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
    (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
    (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
    (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
    (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ))
    (r : ℝ) : Prop :=
  1 ≤ u ∧ IsUnit (blockA2 L).det ∧
  (∃ Cs : (Fin (3 - u) → ℝ) →L[ℝ] (Fin (3 - u) → ℝ),
    (∀ x : Fin 3 → ℝ, Q (blockA2 L *ᵥ x) = (Cs (Q x).1, A (Q x).2)) ∧
    ∀ v, C v = (Cs v.1, 0)) ∧
  spectralRadius ℂ (LinearMap.baseChange ℂ (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))) ≤ 1 ∧
  spectralRadius ℂ
      (LinearMap.baseChange ℂ ((A.symm : (Fin u → ℝ) →L[ℝ] (Fin u → ℝ)) : (Fin u → ℝ) →ₗ[ℝ] (Fin u → ℝ))) < 1 ∧
  0 < r ∧
  ContDiffOn ℝ ∞ f (Metric.ball 0 r) ∧ ContDiffOn ℝ ∞ g (Metric.ball 0 r) ∧
  f 0 = 0 ∧ g 0 = 0 ∧
  HasFDerivAt f (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) 0 ∧
  HasFDerivAt g (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) →L[ℝ] (Fin u → ℝ)) 0 ∧
  Set.InjOn (normalCoordInv σ w₀ L Q) (Metric.ball 0 r) ∧
  ∀ p ∈ Metric.ball (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) r,
    normalParam w₀ L Q p ∈ angDomain ∧
    normalCoordInv σ w₀ L Q p ∈ coordDomain ∧
    coordMap (normalCoordInv σ w₀ L Q p) =
      normalCoordInv σ w₀ L Q (C p.1 + f p, A p.2 + g p)

/-- The retained-orbit property of card 72da: every point of `W` whose forward orbit stays in `W`
has, at every time `k`, normal-form coordinates `(v_k, y_k)` (in the ball of radius `r`) with
`y_k = ψ(v_k)`. -/
def RetainsOnGraph (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
    (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) {u : ℕ}
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ)) (r : ℝ)
    (W : Set (Fin 6 → ℝ)) (ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ)) : Prop :=
  ∀ p ∈ W, (∀ k : ℕ, coordMap^[k] p ∈ W) →
    ∀ z : ℕ → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ),
      (∀ k, z k ∈ Metric.ball 0 r ∧ normalCoordInv σ w₀ L Q (z k) = coordMap^[k] p) →
      ∀ k, (z k).2 = ψ (z k).1

/-- A retaining neighbourhood of the kind given at `P`, `Q`, `T` by card 2fa9
(`retained_rank_three_lipschitz_graph`): its conclusion, for the fixed point `corrOfVec v₀`
and the neighbourhood `W`. -/
def RankThreeRetainingNbhd (v₀ : Fin 6 → ℝ) (W : Set (Fin 6 → ℝ)) : Prop :=
  ∃ (u : ℕ) (B : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ)) (lam : Fin 6 → ℝ) (I J : Finset (Fin 6))
    (K : ℝ),
    ((corrOfVec v₀ ∈ FPC.Orb FPC.V ∧ u = 3) ∨
      (corrOfVec v₀ ∈ FPC.Orb FPC.U ∧ u = 4) ∨
      (corrOfVec v₀ = FPC.T ∧ u = 5)) ∧
    IsOpen W ∧
    W ⊆ coordDomain ∧
    v₀ ∈ W ∧
    (∀ (z : Fin 6 → ℝ) (i : Fin 6),
      B (fderiv ℝ coordMap v₀ z) i = lam i * B z i) ∧
    I.card = u ∧
    (∀ i : Fin 6, i ∈ I ↔ 1 < |lam i|) ∧
    J.card = 5 - u ∧
    (∀ j ∈ J, 0 < |lam j| ∧ |lam j| < 1) ∧
    ∀ p ∈ W, ∀ q ∈ W,
      (corrOfVec p).det = 0 →
      (corrOfVec q).det = 0 →
      (∀ k : ℕ, coordMap^[k] p ∈ W) →
      (∀ k : ℕ, coordMap^[k] q ∈ W) →
      ∀ i : Fin 6, |p i - q i| ≤ K * ∑ j ∈ J, |B p j - B q j|

/-- A retaining neighbourhood of the kind given at a rank-two fixed point by card 72da: there
are angular coordinates (`σ`, `w₀`), the derivative `L` of the Pearson map in them, normal-form
data, and a Lipschitz `ψ` with `ψ 0 = 0`, such that `W` is an open neighbourhood of `v₀` inside
`coordDomain` and inside the coordinate patch, and orbits retained in `W` lie on `y = ψ(v)`. -/
def RankTwoRetainingNbhd (v₀ : Fin 6 → ℝ) (W : Set (Fin 6 → ℝ)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ) (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (u : ℕ)
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
    (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
    (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
    (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)))
    (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ)) (r : ℝ)
    (ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ)),
    0 < w₀ 0 ∧ w₀ 0 < Real.pi ∧ eCoord w₀ = 0 ∧ angChart σ w₀ = v₀ ∧
    HasFDerivAt (angChart σ) Dc w₀ ∧
    HasFDerivAt (fun w => coordMap (angChart σ w)) (Dc.comp L) w₀ ∧
    IsNormalForm σ w₀ L u Q C A f g r ∧
    IsOpen W ∧ v₀ ∈ W ∧ W ⊆ coordDomain ∧
    W ⊆ normalCoordInv σ w₀ L Q '' Metric.ball 0 r ∧
    (∃ K : NNReal, LipschitzWith K ψ) ∧ ψ 0 = 0 ∧
    RetainsOnGraph σ w₀ L Q r W ψ

/-- `e(z) = (z₁², z₁z₂, z₂²)` (L4204): the coordinates `(E₁₁, E₁₂, E₂₂)` of `E = z zᵀ`. -/
def eOfZ (z : Fin 2 → ℝ) : Fin 3 → ℝ := ![z 0 ^ 2, z 0 * z 1, z 1 ^ 2]

/-- The parametrization of the rank-three part of the graph `y = ψ(v)` (L4198–L4207):
`(s, z) ↦ ((s, e(z)), ψ(s, e(z)))` followed by the inverse coordinate map `normalCoordInv`. -/
noncomputable def rankThreeParam (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
    (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) {u : ℕ}
    (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
    (ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ)) :
    (Fin (3 - u) → ℝ) × (Fin 2 → ℝ) → (Fin 6 → ℝ) := fun q =>
  normalCoordInv σ w₀ L Q ((q.1, eOfZ q.2), ψ (q.1, eOfZ q.2))

/-- The parameter domain of `rankThreeParam`: `z ≠ 0` and the normal-form point in the ball of
radius `r` (the coordinate neighbourhood). -/
def rankThreeParamDom {u : ℕ} (ψ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) → (Fin u → ℝ)) (r : ℝ) :
    Set ((Fin (3 - u) → ℝ) × (Fin 2 → ℝ)) :=
  {q | q.2 ≠ 0 ∧ ((q.1, eOfZ q.2), ψ (q.1, eOfZ q.2)) ∈ Metric.ball 0 r}

end FixedPoints.GC4
