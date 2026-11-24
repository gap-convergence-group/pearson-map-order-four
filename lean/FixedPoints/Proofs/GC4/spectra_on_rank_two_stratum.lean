import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Coords
import Mathlib
import FixedPoints.Helpers.N4.Spectra
import FixedPoints.Helpers.N4.Schur
import FixedPoints.Helpers.N4.CurveCover
import FixedPoints.Cards.GC4.spectra_at_fixed_points
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.spectra_on_rank_two_stratum

open Helpers.N4Spectra

/-! ### The three kinds are legal fixed points of rank two -/

/-- For `0 ≤ t ≤ 1/3` the matrix `curveC t` is the matrix `CFP.R u` of the fixed curve at
`u = t + √((1 - t²)/2)`, and this `u` lies in `[1/3, 1]`. -/
lemma curveC_eq_R (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) :
    ∃ u ∈ Set.Icc (1 / 3 : ℝ) 1, CFP.R u = GC4.curveC t := by
  have hrad : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith
  have hs0 : 0 ≤ Real.sqrt ((1 - t ^ 2) / 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt ((1 - t ^ 2) / 2) ^ 2 = (1 - t ^ 2) / 2 := Real.sq_sqrt hrad
  generalize Real.sqrt ((1 - t ^ 2) / 2) = s at hs0 hs2
  have hconic : 2 * s ^ 2 + t ^ 2 = 1 := by linarith
  have hslo : 2 / 3 ≤ s := by nlinarith
  have hshi : s ≤ 1 - t := by nlinarith
  refine ⟨t + s, ⟨by linarith, by linarith⟩, ?_⟩
  apply Helpers.N4CurveCover.R_eq_curve_of_parameters (t + s) t s hs0 hconic rfl
  have hroot : Real.sqrt (12 - 8 * (t + s) ^ 2) = 4 * s - 2 * t := by
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by linarith)).mpr
    nlinarith
  rw [hroot]
  ring

/-- A matrix of type A, of type B, or of the family C is positive semidefinite with unit diagonal
and different from the all-ones matrix, is fixed by the Pearson map, and has rank two. -/
lemma legal_fixed_rank_two (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N ∈ FPC.Orb FPC.Q ∨ N ∈ FPC.Orb (FPC.W FPC.cStar) ∨
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 3 ∧ N ∈ FPC.Orb (GC4.curveC t)) :
    NaturalDomain N ∧ pearson N = N ∧ N.rank = 2 := by
  rcases hN with hQ | hW | ⟨t, h0, h1, π, hπ⟩
  · obtain ⟨hnat, hfix, hrank, -⟩ :=
      (GC4.other_fixed_points_rank_at_most_two N).2.1 (Or.inl hQ)
    exact ⟨hnat, hfix, hrank⟩
  · obtain ⟨hnat, hfix, hrank, -⟩ :=
      (GC4.other_fixed_points_rank_at_most_two N).2.1 (Or.inr hW)
    exact ⟨hnat, hfix, hrank⟩
  · obtain ⟨u, hu, hR⟩ := curveC_eq_R t h0 h1
    exact (GC4.other_fixed_points_rank_at_most_two N).1 ⟨u, hu, π, by rw [hπ, hR]⟩

/-! ### The pairing of two vectors through `delta z` -/

/-- The number `xᵀ (delta z) y` written out in the six coordinates of `z`. -/
lemma pairing_expand (x y : Fin 4 → ℝ) (z : Fin 6 → ℝ) :
    x ⬝ᵥ (delta z *ᵥ y) =
      z 0 * (x 0 * y 1 + x 1 * y 0) + z 1 * (x 0 * y 2 + x 2 * y 0) +
        z 2 * (x 0 * y 3 + x 3 * y 0) + z 3 * (x 1 * y 2 + x 2 * y 1) +
        z 4 * (x 1 * y 3 + x 3 * y 1) + z 5 * (x 2 * y 3 + x 3 * y 2) := by
  simp [delta, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

/-- The linear functional `z ↦ xᵀ (delta z) y` on the coordinate space. -/
noncomputable def pairingForm (x y : Fin 4 → ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun z := x ⬝ᵥ (delta z *ᵥ y)
  map_add' z w := by rw [delta_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' a z := by
    rw [delta_smul, Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]

/-- The value of the functional `pairingForm x y` at `z` is `xᵀ (delta z) y`. -/
lemma pairingForm_apply (x y : Fin 4 → ℝ) (z : Fin 6 → ℝ) :
    pairingForm x y z = x ⬝ᵥ (delta z *ᵥ y) := rfl

/-- The subspace of the coordinate vectors `z` for which the symmetric matrix `delta z` pairs
every two kernel vectors of `N` to zero. -/
def kernelPairing (N : Matrix (Fin 4) (Fin 4) ℝ) : Submodule ℝ (Fin 6 → ℝ) where
  carrier := {z | ∀ x y : Fin 4 → ℝ, N *ᵥ x = 0 → N *ᵥ y = 0 → x ⬝ᵥ (delta z *ᵥ y) = 0}
  add_mem' := fun {z w} hz hw x y hx hy => by
    rw [delta_add, Matrix.add_mulVec, dotProduct_add, hz x y hx hy, hw x y hx hy, add_zero]
  zero_mem' := fun x y _ _ => by
    exact (pairingForm x y).map_zero
  smul_mem' := fun a z hz x y hx hy => by
    rw [delta_smul, Matrix.smul_mulVec, dotProduct_smul, hz x y hx hy, smul_zero]

/-- Membership in `kernelPairing N`, with `delta z` written as `corrOfVec z - 1`. -/
lemma mem_kernelPairing_iff (N : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 6 → ℝ) :
    z ∈ kernelPairing N ↔ ∀ x y : Fin 4 → ℝ, N *ᵥ x = 0 → N *ᵥ y = 0 →
      x ⬝ᵥ ((corrOfVec z - 1) *ᵥ y) = 0 := by
  rw [corr_delta, add_sub_cancel_left]
  rfl

/-! ### The subspace has dimension three -/

/-- A real `4 × 4` matrix of rank two has a kernel spanned by two linearly independent
vectors. -/
lemma exists_kernel_basis (N : Matrix (Fin 4) (Fin 4) ℝ) (hrank : N.rank = 2) :
    ∃ a b : Fin 4 → ℝ, N *ᵥ a = 0 ∧ N *ᵥ b = 0 ∧
      (∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) ∧
      ∀ x : Fin 4 → ℝ, N *ᵥ x = 0 → ∃ s t : ℝ, x = s • a + t • b := by
  have hker : Module.finrank ℝ (LinearMap.ker N.mulVecLin) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have hr : Module.finrank ℝ (LinearMap.range N.mulVecLin) = 2 := hrank
    omega
  let B := Module.finBasisOfFinrankEq ℝ (LinearMap.ker N.mulVecLin) hker
  have hmem : ∀ i, N *ᵥ (B i : Fin 4 → ℝ) = 0 := fun i => LinearMap.mem_ker.mp (B i).2
  refine ⟨B 0, B 1, hmem 0, hmem 1, ?_, ?_⟩
  · intro s t hst
    have hli := Fintype.linearIndependent_iff.mp B.linearIndependent ![s, t]
      (Subtype.ext (by simpa [Fin.sum_univ_two] using hst))
    exact ⟨by simpa using hli 0, by simpa using hli 1⟩
  · intro x hx
    have hxk : x ∈ LinearMap.ker N.mulVecLin := LinearMap.mem_ker.mpr hx
    refine ⟨B.repr ⟨x, hxk⟩ 0, B.repr ⟨x, hxk⟩ 1, ?_⟩
    have hsum := congrArg Subtype.val (B.sum_repr ⟨x, hxk⟩)
    rw [Fin.sum_univ_two] at hsum
    exact hsum.symm

/-- If `a`, `b` span the kernel of `N`, membership in `kernelPairing N` is three equations: the
pairings of `a` with `a`, of `a` with `b` and of `b` with `b` vanish. -/
lemma mem_kernelPairing_iff_of_basis (N : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4 → ℝ)
    (ha : N *ᵥ a = 0) (hb : N *ᵥ b = 0)
    (hspan : ∀ x : Fin 4 → ℝ, N *ᵥ x = 0 → ∃ s t : ℝ, x = s • a + t • b) (z : Fin 6 → ℝ) :
    z ∈ kernelPairing N ↔
      pairingForm a a z = 0 ∧ pairingForm a b z = 0 ∧ pairingForm b b z = 0 := by
  constructor
  · intro hz
    exact ⟨hz a a ha ha, hz a b ha hb, hz b b hb hb⟩
  · rintro ⟨haa, hab, hbb⟩ x y hx hy
    obtain ⟨s, t, rfl⟩ := hspan x hx
    obtain ⟨s', t', rfl⟩ := hspan y hy
    simp only [pairingForm_apply, pairing_expand, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at haa hab hbb ⊢
    linear_combination s * s' * haa + (s * t' + t * s') * hab + t * t' * hbb

/-- The heart of the dimension count.  Let `a`, `b` be linearly independent kernel vectors of a
matrix `N` with unit diagonal.  If the symmetric matrix
`s₁ (2 a aᵀ) + s₂ (a bᵀ + b aᵀ) + s₃ (2 b bᵀ)` has all its off-diagonal entries zero, then
`s₁ = s₂ = s₃ = 0`: its columns lie in the kernel of `N`, a diagonal matrix with columns in the
kernel of a matrix with unit diagonal is zero, and `a`, `b` are independent. -/
lemma pairing_coefficients_eq_zero (N : Matrix (Fin 4) (Fin 4) ℝ) (hdiag : ∀ i, N i i = 1)
    (a b : Fin 4 → ℝ) (ha : N *ᵥ a = 0) (hb : N *ᵥ b = 0)
    (hindep : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) (s₁ s₂ s₃ : ℝ)
    (hoff : ∀ i j : Fin 4, i ≠ j →
      s₁ * (2 * (a i * a j)) + s₂ * (a i * b j + a j * b i) + s₃ * (2 * (b i * b j)) = 0) :
    s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 := by
  -- the `j`-th column of the symmetric matrix, as a combination of `a` and `b`, is zero
  have hcol : ∀ j : Fin 4,
      (2 * s₁ * a j + s₂ * b j) • a + (s₂ * a j + 2 * s₃ * b j) • b = 0 := by
    intro j
    set w : Fin 4 → ℝ := (2 * s₁ * a j + s₂ * b j) • a + (s₂ * a j + 2 * s₃ * b j) • b
      with hw
    have hwoff : ∀ i, i ≠ j → w i = 0 := by
      intro i hij
      have h := hoff i j hij
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h
    have hNw : N *ᵥ w = 0 := by
      rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hb, smul_zero,
        smul_zero, add_zero]
    have hjj : w j = 0 := by
      have h := congrFun hNw j
      rw [Matrix.mulVec, dotProduct,
        Finset.sum_eq_single j (fun i _ hij => by rw [hwoff i hij, mul_zero]) (by simp),
        hdiag j, one_mul] at h
      exact h
    funext i
    by_cases hij : i = j
    · rw [hij]
      exact hjj
    · exact hwoff i hij
  have h1 := hindep (2 * s₁) s₂ (by
    funext j
    simpa using (hindep _ _ (hcol j)).1)
  have h2 := hindep s₂ (2 * s₃) (by
    funext j
    simpa using (hindep _ _ (hcol j)).2)
  exact ⟨by linarith [h1.1], h1.2, by linarith [h2.2]⟩

/-- The coefficients, in the six coordinates of `z`, of the functional `z ↦ xᵀ (delta z) y`. -/
def pairingCoeff (x y : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0, x 0 * y 3 + x 3 * y 0,
    x 1 * y 2 + x 2 * y 1, x 1 * y 3 + x 3 * y 1, x 2 * y 3 + x 3 * y 2]

/-- The dot product of the coefficient vector `pairingCoeff x y` with `z` is `xᵀ (delta z) y`. -/
lemma pairingCoeff_dotProduct (x y : Fin 4 → ℝ) (z : Fin 6 → ℝ) :
    pairingCoeff x y ⬝ᵥ z = pairingForm x y z := by
  rw [pairingForm_apply, pairing_expand]
  simp [pairingCoeff, dotProduct, Fin.sum_univ_succ]
  ring

/-- The `3 × 6` matrix whose rows are the coefficient vectors of the pairings of `a` with `a`,
of `a` with `b`, and of `b` with `b`. -/
def pairingMatrix (a b : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of ![pairingCoeff a a, pairingCoeff a b, pairingCoeff b b]

/-- The matrix `pairingMatrix a b` sends `z` to the three pairings of `a` with `a`, of `a` with
`b`, and of `b` with `b` through `delta z`. -/
lemma pairingMatrix_mulVec (a b : Fin 4 → ℝ) (z : Fin 6 → ℝ) :
    pairingMatrix a b *ᵥ z = ![pairingForm a a z, pairingForm a b z, pairingForm b b z] := by
  funext i
  fin_cases i <;> exact pairingCoeff_dotProduct _ _ z

/-- If `a`, `b` span the kernel of `N`, then `kernelPairing N` is the kernel of the matrix
`pairingMatrix a b`. -/
lemma kernelPairing_eq_ker (N : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4 → ℝ)
    (ha : N *ᵥ a = 0) (hb : N *ᵥ b = 0)
    (hspan : ∀ x : Fin 4 → ℝ, N *ᵥ x = 0 → ∃ s t : ℝ, x = s • a + t • b) :
    kernelPairing N = LinearMap.ker (pairingMatrix a b).mulVecLin := by
  ext z
  rw [mem_kernelPairing_iff_of_basis N a b ha hb hspan, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, pairingMatrix_mulVec]
  simp

/-- The three rows of `pairingMatrix a b` are linearly independent when `a`, `b` are linearly
independent kernel vectors of a matrix with unit diagonal, so the matrix has rank three. -/
lemma rank_pairingMatrix (N : Matrix (Fin 4) (Fin 4) ℝ) (hdiag : ∀ i, N i i = 1)
    (a b : Fin 4 → ℝ) (ha : N *ᵥ a = 0) (hb : N *ᵥ b = 0)
    (hindep : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    (pairingMatrix a b).rank = 3 := by
  have hinj : Function.Injective (pairingMatrix a b)ᵀ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    rw [Matrix.mulVecLin_apply] at hs
    have h0 := congrFun hs 0
    have h1 := congrFun hs 1
    have h2 := congrFun hs 2
    have h3 := congrFun hs 3
    have h4 := congrFun hs 4
    have h5 := congrFun hs 5
    simp [pairingMatrix, pairingCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      at h0 h1 h2 h3 h4 h5
    obtain ⟨hs0, hs1, hs2⟩ := pairing_coefficients_eq_zero N hdiag a b ha hb hindep
      (s 0) (s 1) (s 2) (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith))
    funext i
    fin_cases i <;> assumption
  rw [← Matrix.rank_transpose]
  have hrange := LinearMap.finrank_range_of_inj hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrange
  exact hrange

/-- Step 3 of the plan: for a matrix `N` with unit diagonal and rank two, the subspace
`kernelPairing N` of `ℝ⁶` is cut out by three independent linear equations, so it has dimension
three. -/
lemma finrank_kernelPairing (N : Matrix (Fin 4) (Fin 4) ℝ) (hdiag : ∀ i, N i i = 1)
    (hrank : N.rank = 2) : Module.finrank ℝ (kernelPairing N) = 3 := by
  obtain ⟨a, b, ha, hb, hindep, hspan⟩ := exists_kernel_basis N hrank
  rw [kernelPairing_eq_ker N a b ha hb hspan]
  have hsum := LinearMap.finrank_range_add_finrank_ker (pairingMatrix a b).mulVecLin
  have hr : Module.finrank ℝ (LinearMap.range (pairingMatrix a b).mulVecLin) = 3 :=
    rank_pairingMatrix N hdiag a b ha hb hindep
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  omega

/-! ### The derivative maps into the subspace -/

/-- `xᵀ (corrOfVec u) x` is `xᵀ x` plus the pairing form of `x` with itself at `u`. -/
lemma quadratic_corrOfVec (x : Fin 4 → ℝ) (u : Fin 6 → ℝ) :
    x ⬝ᵥ (corrOfVec u *ᵥ x) = x ⬝ᵥ x + pairingForm x x u := by
  rw [pairingForm_apply, corr_delta, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]

/-- At a fixed point `v` of the coordinate domain and a kernel vector `x` of `corrOfVec v`, the
function `w ↦ xᵀ (corrOfVec (coordMap w)) x` is nonnegative near `v` (it is `xᵀ (pearson ·) x`
there) and zero at `v`, so its derivative vanishes: `xᵀ (delta (L z)) x = 0`. -/
lemma pairingForm_self_fderiv_coordMap (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (hfix : pearson (corrOfVec v) = corrOfVec v) (x : Fin 4 → ℝ)
    (hx : corrOfVec v *ᵥ x = 0) (z : Fin 6 → ℝ) :
    pairingForm x x (fderiv ℝ coordMap v z) = 0 := by
  set ℓ : (Fin 6 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (pairingForm x x) with hℓ
  have hnhds : coordDomain ∈ nhds v := coordinate_domain_open.mem_nhds hv
  have hmap : HasFDerivAt coordMap (fderiv ℝ coordMap v) v :=
    (coordinate_map_differentiable.differentiableAt hnhds).hasFDerivAt
  have hg : HasFDerivAt (fun w => x ⬝ᵥ x + ℓ (coordMap w))
      (ℓ.comp (fderiv ℝ coordMap v)) v :=
    (ℓ.hasFDerivAt.comp v hmap).const_add _
  have hval : ∀ u, x ⬝ᵥ x + ℓ u = x ⬝ᵥ (corrOfVec u *ᵥ x) := fun u =>
    (quadratic_corrOfVec x u).symm
  have hmin : IsLocalMin (fun w => x ⬝ᵥ x + ℓ (coordMap w)) v := by
    filter_upwards [hnhds] with w hw
    simp only [hval]
    rw [Helpers.N4Schur.coordMap_corr_domain w hw, Helpers.N4Schur.coordMap_corr_domain v hv,
      hfix, hx, dotProduct_zero]
    simpa using (Helpers.N4Schur.pearson_psd w).dotProduct_mulVec_nonneg x
  simpa [ℓ] using congrArg (fun L => L z) (hmin.hasFDerivAt_eq_zero hg)

/-- Step 4 of the plan: the derivative of the coordinate map at a fixed point maps every vector
into `kernelPairing`; the mixed pairing follows from the three diagonal ones by polarization. -/
lemma fderiv_coordMap_mem_kernelPairing (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (hfix : pearson (corrOfVec v) = corrOfVec v) (z : Fin 6 → ℝ) :
    fderiv ℝ coordMap v z ∈ kernelPairing (corrOfVec v) := by
  intro x y hx hy
  have hxy : corrOfVec v *ᵥ (x + y) = 0 := by rw [Matrix.mulVec_add, hx, hy, add_zero]
  have h1 := pairingForm_self_fderiv_coordMap v hv hfix x hx z
  have h2 := pairingForm_self_fderiv_coordMap v hv hfix y hy z
  have h3 := pairingForm_self_fderiv_coordMap v hv hfix (x + y) hxy z
  simp only [pairingForm_apply, pairing_expand, Pi.add_apply] at h1 h2 h3 ⊢
  linear_combination (h3 - h1 - h2) / 2

/-! ### The characteristic polynomial of the restriction -/

open Polynomial in
/-- If the image of an endomorphism `f` of a finite-dimensional space `E` lies in a subspace `K`,
then `X ^ dim K * charpoly f = X ^ dim E * charpoly (f restricted to K)`.  (Copied and adapted
from the lemma of the same name in the proof module
`FixedPoints/Proofs/GC4/spectra_on_rank_three_stratum.lean`, which may not be imported here; the
proof is `Matrix.charpoly_mul_comm'` applied to the factorization of `f` through `K`.) -/
theorem X_pow_mul_charpoly_eq_of_range_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) (K : Submodule ℝ E) (hrange : ∀ x, f x ∈ K)
    (h : ∀ x ∈ K, f x ∈ K) :
    X ^ Module.finrank ℝ K * f.charpoly =
      X ^ Module.finrank ℝ E * (f.restrict h).charpoly := by
  let bE := Module.finBasis ℝ E
  let bK := Module.finBasis ℝ K
  let g : E →ₗ[ℝ] K := f.codRestrict K hrange
  have hf : f = K.subtype ∘ₗ g := by
    ext x
    rfl
  have hr : f.restrict h = g ∘ₗ K.subtype := by
    ext x
    rfl
  have hcomm := Matrix.charpoly_mul_comm' (LinearMap.toMatrix bK bE K.subtype)
    (LinearMap.toMatrix bE bK g)
  rw [← LinearMap.toMatrix_comp bE bK bE, ← LinearMap.toMatrix_comp bK bE bK, ← hf, ← hr,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, Fintype.card_fin,
    Fintype.card_fin] at hcomm
  exact hcomm

open Polynomial in
/-- If the image of an endomorphism `f` of `ℝ⁶` lies in a three-dimensional subspace `K` and the
characteristic polynomial of `f` is `X ^ 3 * q`, then `q` is the characteristic polynomial of the
restriction of `f` to `K`. -/
lemma charpoly_restrict_eq_of_cubic (f : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (K : Submodule ℝ (Fin 6 → ℝ)) (hdim : Module.finrank ℝ K = 3) (hrange : ∀ x, f x ∈ K)
    (h : ∀ x ∈ K, f x ∈ K) (q : ℝ[X]) (hq : f.charpoly = X ^ 3 * q) :
    (f.restrict h).charpoly = q := by
  have hpow := X_pow_mul_charpoly_eq_of_range_le f K hrange h
  rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hq, ← mul_assoc,
    ← pow_add] at hpow
  exact (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hpow).symm

open Polynomial in
/-- A nonzero root of the characteristic polynomial of `f` is a root of the characteristic
polynomial of the restriction of `f` to a subspace that contains the image of `f`. -/
lemma isRoot_charpoly_restrict {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) (K : Submodule ℝ E) (hrange : ∀ x, f x ∈ K)
    (h : ∀ x ∈ K, f x ∈ K) (r : ℝ) (hr : r ≠ 0) (hroot : f.charpoly.IsRoot r) :
    (f.restrict h).charpoly.IsRoot r := by
  have hpow := congrArg (Polynomial.eval r) (X_pow_mul_charpoly_eq_of_range_le f K hrange h)
  rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X, hroot.eq_zero, mul_zero] at hpow
  exact (mul_eq_zero.mp hpow.symm).resolve_left (pow_ne_zero _ hr)

theorem solution :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → ℝ),
GC4.corrOfVec v = N →
(N ∈ FPC.Orb FPC.Q ∨ N ∈ FPC.Orb (FPC.W FPC.cStar) ∨
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 3 ∧ N ∈ FPC.Orb (GC4.curveC t)) →
  N.PosSemidef ∧ N.rank = 2 ∧ pearson N = N ∧
  ∃ K : Submodule ℝ (Fin 6 → ℝ),
    (∀ z : Fin 6 → ℝ, z ∈ K ↔
      ∀ x y : Fin 4 → ℝ, N *ᵥ x = 0 → N *ᵥ y = 0 →
        x ⬝ᵥ ((GC4.corrOfVec z - 1) *ᵥ y) = 0) ∧
    Module.finrank ℝ K = 3 ∧
    (∀ z : Fin 6 → ℝ, fderiv ℝ GC4.coordMap v z ∈ K) ∧
    ∀ h : ∀ z ∈ K, (fderiv ℝ GC4.coordMap v).toLinearMap z ∈ K,
      (N ∈ FPC.Orb FPC.Q →
        LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
          (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (3 / Real.sqrt 2))) ∧
      (N ∈ FPC.Orb (FPC.W FPC.cStar) →
        LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
          (Polynomial.X - Polynomial.C (Real.sqrt
            ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
              (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)))) ^ 2 *
            (Polynomial.X - Polynomial.C
              (2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
                (14 * FPC.cStar - 1 - FPC.cStar ^ 2))) ∧
        Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
          (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) < 1 ∧
        1 < 2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
          (14 * FPC.cStar - 1 - FPC.cStar ^ 2)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → N ∈ FPC.Orb (GC4.curveC t) →
        LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
          (Polynomial.X - Polynomial.C 1) *
            (Polynomial.X - Polynomial.C 1 - Polynomial.C (6 * t ^ 2)) *
            (Polynomial.X - Polynomial.C 2 + Polynomial.C (6 * t ^ 2))) ∧
      ∃ r : ℝ, 1 < r ∧
        (LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h)).IsRoot r := by
  intro N v hvN hN
  obtain ⟨hnat, hfix, hrank⟩ := legal_fixed_rank_two N hN
  have hv : v ∈ coordDomain := Helpers.N4Spectra.legal_coord v (by rw [hvN]; exact hnat)
  have hrange : ∀ z : Fin 6 → ℝ, fderiv ℝ coordMap v z ∈ kernelPairing N := by
    intro z
    rw [← hvN]
    exact fderiv_coordMap_mem_kernelPairing v hv (by rw [hvN]; exact hfix) z
  have hdim := finrank_kernelPairing N hnat.2.1 hrank
  refine ⟨hnat.1, hrank, hfix, kernelPairing N, mem_kernelPairing_iff N, hdim, hrange,
    fun h => ?_⟩
  obtain ⟨-, hQ, hW, -, -, -, hC⟩ := (GC4.spectra_at_fixed_points N v).2.2 ⟨hnat, hfix⟩ hvN
  have hcubic := charpoly_restrict_eq_of_cubic (fderiv ℝ coordMap v).toLinearMap
    (kernelPairing N) hdim hrange h
  have hroot := isRoot_charpoly_restrict (fderiv ℝ coordMap v).toLinearMap
    (kernelPairing N) hrange h
  refine ⟨fun hmem => hcubic _ (by rw [hQ hmem]; ring),
    fun hmem => ⟨hcubic _ (by rw [(hW hmem).1]; ring), (hW hmem).2.2.1, (hW hmem).2.2.2⟩,
    fun t h0 h1 hmem => hcubic _ (by rw [hC t h0 h1 hmem]; ring), ?_⟩
  rcases hN with hmem | hmem | ⟨t, h0, h1, hmem⟩
  · have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    refine ⟨Real.sqrt 2, hlt, hroot _ (by positivity) ?_⟩
    rw [hQ hmem]
    simp
  · have hlt := (hW hmem).2.2.2
    refine ⟨_, hlt, hroot _ (by linarith) ?_⟩
    rw [(hW hmem).1]
    simp
  · have hlt : (1 : ℝ) < 2 - 6 * t ^ 2 := by nlinarith
    refine ⟨2 - 6 * t ^ 2, hlt, hroot _ (by linarith) ?_⟩
    rw [hC t h0 h1 hmem]
    simp

end FixedPoints.Proofs.GC4.spectra_on_rank_two_stratum
