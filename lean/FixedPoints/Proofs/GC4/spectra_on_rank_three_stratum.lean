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
import FixedPoints.Helpers.N4.Stratum
import FixedPoints.Helpers.N4.RankStart
import FixedPoints.Cards.GC4.spectra_at_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.spectra_on_rank_three_stratum

/-! ### Linear algebra: an endomorphism whose image lies in a hyperplane -/

open Polynomial in
/-- An endomorphism `f` of `E` whose image lies in a submodule `K` is the composition of the
inclusion `K → E` with a map `g : E → K`, and the restriction of `f` to `K` is the composition in
the other order. For rectangular matrices `A`, `B` the characteristic polynomials of `A * B` and
`B * A` differ by a power of `X` (`Matrix.charpoly_mul_comm'`), which gives the statement. -/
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
/-- If a nonzero linear functional `τ` vanishes on the image of `f`, then the characteristic
polynomial of `f` is `X` times that of the restriction of `f` to the hyperplane `ker τ`. -/
theorem charpoly_eq_X_mul_charpoly_restrict_ker {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) (τ : E →ₗ[ℝ] ℝ) (hτ : τ ≠ 0)
    (hrange : ∀ x, τ (f x) = 0)
    (h : ∀ x ∈ LinearMap.ker τ, f x ∈ LinearMap.ker τ) :
    f.charpoly = X * (f.restrict h).charpoly := by
  have hdim : Module.finrank ℝ (LinearMap.ker τ) + 1 = Module.finrank ℝ E :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hτ
  have hpow := X_pow_mul_charpoly_eq_of_range_le f (LinearMap.ker τ)
    (fun x => LinearMap.mem_ker.mpr (hrange x)) h
  rw [← hdim, pow_succ, mul_assoc] at hpow
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hpow

/-! ### The three types are legal fixed points of rank three -/

/-- A matrix of type `V` or of type `U`, or the matrix `T`, is a fixed point of the Pearson map in
its natural domain and has rank three. These are the fixed-point cards of the classification. -/
lemma mem_fixedPointSet_and_rank_eq_three (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N ∈ FPC.Orb FPC.V ∨ N ∈ FPC.Orb FPC.U ∨ N = FPC.T) :
    N ∈ FixedPointSet 4 ∧ N.rank = 3 := by
  rcases hN with hV | hU | rfl
  · obtain ⟨hfix, -, hrank, -⟩ :=
      (FPC.six_antipodal_correlated_pair_fixed_points (by norm_num)).2 N hV
    exact ⟨hfix, hrank⟩
  · obtain ⟨hrank, hfix, -⟩ :=
      (FPC.four_triangle_orthogonal_point_fixed_points (by norm_num)).2 N hU
    exact ⟨hfix, hrank⟩
  · obtain ⟨-, hfix, -, hrank, -⟩ := FPC.tetrahedral_fixed_point (by norm_num)
    exact ⟨hfix, hrank⟩

/-! ### The determinant is constant along the coordinate map -/

/-- The centering matrix of order four is singular: it sends the all-ones vector to zero. -/
lemma det_centering_four : (H 4).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
  ext i
  fin_cases i <;>
    norm_num [H, onesMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

/-- The Pearson image of every `4 × 4` matrix is singular, because it has the factor `H 4`. -/
lemma det_pearson_eq_zero (M : Matrix (Fin 4) (Fin 4) ℝ) : (pearson M).det = 0 := by
  simp [pearson, Matrix.det_mul, det_centering_four]

/-- A point of the coordinate domain whose matrix is fixed by the Pearson map is fixed by the
coordinate map. -/
lemma coordMap_eq_self (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (hfix : pearson (corrOfVec v) = corrOfVec v) : coordMap v = v :=
  Helpers.N4Spectra.corr_injective (by rw [Helpers.N4Schur.coordMap_corr_domain v hv, hfix])

/-- At a fixed point `v` of the coordinate map in the coordinate domain, the derivative of the
determinant vanishes on the image of the derivative of the coordinate map: the determinant of
`corrOfVec (coordMap w)` is zero for every `w` of the domain, an open set, and the chain rule
applies. -/
lemma fderiv_det_comp_fderiv_coordMap (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (hself : coordMap v = v) :
    (fderiv ℝ (fun z : Fin 6 → ℝ => (corrOfVec z).det) v).comp (fderiv ℝ coordMap v) = 0 := by
  have hdet : HasFDerivAt (fun z : Fin 6 → ℝ => (corrOfVec z).det)
      (fderiv ℝ (fun z : Fin 6 → ℝ => (corrOfVec z).det) v) (coordMap v) := by
    rw [hself]
    exact (Helpers.N4RankStart.corrOfVec_det_analytic v
      (Set.mem_univ v)).differentiableAt.hasFDerivAt
  have hnhds : coordDomain ∈ nhds v := Helpers.N4Spectra.coordinate_domain_open.mem_nhds hv
  have hmap : HasFDerivAt coordMap (fderiv ℝ coordMap v) v :=
    (Helpers.N4Spectra.coordinate_map_differentiable.differentiableAt hnhds).hasFDerivAt
  have hzero : HasFDerivAt ((fun z : Fin 6 → ℝ => (corrOfVec z).det) ∘ coordMap)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) v := by
    apply (hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq
    filter_upwards [hnhds] with w hw
    simp only [Function.comp_apply]
    rw [Helpers.N4Schur.coordMap_corr_domain w hw, det_pearson_eq_zero]
  exact (hdet.comp v hmap).unique hzero

theorem solution :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → ℝ),
  GC4.corrOfVec v = N →
  (N ∈ FPC.Orb FPC.V ∨ N ∈ FPC.Orb FPC.U ∨ N = FPC.T) →
    N.PosSemidef ∧ N.rank = 3 ∧ pearson N = N ∧
    (∀ z : Fin 6 → ℝ, fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v (fderiv ℝ GC4.coordMap v z) = 0) ∧
    ∀ h : ∀ z ∈ LinearMap.ker (fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v).toLinearMap,
        (fderiv ℝ GC4.coordMap v).toLinearMap z ∈ LinearMap.ker (fderiv ℝ (fun z : Fin 6 → ℝ => (GC4.corrOfVec z).det) v).toLinearMap,
      (N ∈ FPC.Orb FPC.V →
        LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
          (Polynomial.X - Polynomial.C (1 / Real.sqrt 3)) ^ 2 *
            (Polynomial.X - Polynomial.C (4 / Real.sqrt 3)) ^ 2 *
            (Polynomial.X - Polynomial.C 2)) ∧
      (N ∈ FPC.Orb FPC.U →
        LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
          (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (3 / 2)) ^ 2 *
            (Polynomial.X - Polynomial.C (3 / Real.sqrt 2)) ^ 2) ∧
      (N = FPC.T →
        LinearMap.charpoly ((fderiv ℝ GC4.coordMap v).toLinearMap.restrict h) =
          (Polynomial.X - Polynomial.C (4 / 3)) ^ 3 *
            (Polynomial.X - Polynomial.C 2) ^ 2) := by
  intro N v hvN hN
  -- `N` is a legal fixed point of rank three
  obtain ⟨hfixset, hrank⟩ := mem_fixedPointSet_and_rank_eq_three N hN
  have hnat : NaturalDomain N := hfixset.1
  have hfix : pearson N = N := Helpers.N4Spectra.fixed_pearson N hfixset
  -- `v` is a fixed point of the coordinate map in its domain
  have hv : v ∈ coordDomain := Helpers.N4Spectra.legal_coord v (by rw [hvN]; exact hnat)
  have hself : coordMap v = v := coordMap_eq_self v hv (by rw [hvN]; exact hfix)
  -- the derivative of the determinant vanishes on the image of the derivative of the map
  have hcomp := fderiv_det_comp_fderiv_coordMap v hv hself
  have hrange : ∀ z : Fin 6 → ℝ,
      fderiv ℝ (fun z : Fin 6 → ℝ => (corrOfVec z).det) v (fderiv ℝ coordMap v z) = 0 :=
    fun z => by
      simpa using congrArg (fun T : (Fin 6 → ℝ) →L[ℝ] ℝ => T z) hcomp
  -- the derivative of the determinant is not zero, so its kernel is a hyperplane
  have hne : (fderiv ℝ (fun z : Fin 6 → ℝ => (corrOfVec z).det) v).toLinearMap ≠ 0 := by
    intro h0
    apply (Helpers.N4Stratum.rank_three_regular_level_set v (by rw [hvN]; exact hnat.1)
      (by rw [hvN]; exact hrank)).1
    exact ContinuousLinearMap.ext fun z => LinearMap.congr_fun h0 z
  refine ⟨hnat.1, hrank, hfix, hrange, fun h => ?_⟩
  -- the characteristic polynomial on `ℝ⁶` is `X` times the one on the hyperplane
  have hX := charpoly_eq_X_mul_charpoly_restrict_ker (fderiv ℝ coordMap v).toLinearMap
    (fderiv ℝ (fun z : Fin 6 → ℝ => (corrOfVec z).det) v).toLinearMap hne hrange h
  have hspectra := (GC4.spectra_at_fixed_points N v).2.2 ⟨hnat, hfix⟩ hvN
  refine ⟨fun hV => ?_, fun hU => ?_, fun hT => ?_⟩
  · apply mul_left_cancel₀ Polynomial.X_ne_zero
    rw [← hX, hspectra.2.2.2.1 hV]
    ring
  · apply mul_left_cancel₀ Polynomial.X_ne_zero
    rw [← hX, hspectra.2.2.2.2.1 hU]
    ring
  · apply mul_left_cancel₀ Polynomial.X_ne_zero
    rw [← hX, hspectra.2.2.2.2.2.1 hT]
    ring

end FixedPoints.Proofs.GC4.spectra_on_rank_three_stratum
