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
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.neighborhood_s_captures_legal_orbits
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.Defs
import FixedPoints.GC4Coords
import FixedPoints.GC4Defs
import FixedPoints.Helpers.N4.Delta

/-!
# The Pearson map in the six coordinates: derivative, Jacobian, permutations

Shared lemmas for the order-four outline (`n4_outline`): `GC4.coordDomain` is open, `GC4.coordMap` is
differentiable on it, the derivative is given by `entryDerivative` (`coord_fderiv_apply`), the
characteristic polynomial of the derivative is that of `jacobian (corrOfVec v)` (`coord_charpoly`), the
map commutes with the permutations of the four indices (`coordMap_perm`, `coord_charpoly_orbit`), a
legal matrix has its coordinates in the domain (`legal_coord`), and the Jacobian at `T` is `JT`.

These lemmas were written by Codex inside the proof of `GC4.spectra_at_fixed_points`; they are
collected here so that other proofs can import them. Every lemma is checked by Lean.

The matrix `delta z` of a coordinate vector, the coordinates `offVec` of a matrix and their algebraic
lemmas are in `FixedPoints.Helpers.N4.Delta`, which imports no card, so that a proof can use them without
depending on the cards this module imports.
-/

open Matrix
open FixedPoints.GC4

namespace FixedPoints.Helpers.N4Coord


open Matrix

lemma corr_entry_differentiable (i j : Fin 4) :
    Differentiable ℝ (fun v : Fin 6 → ℝ => corrOfVec v i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [corrOfVec, Matrix.cons_val] <;> fun_prop

lemma scatter_entry_differentiable (i j : Fin 4) :
    Differentiable ℝ (fun v : Fin 6 → ℝ => (corrOfVec v * H 4 * corrOfVec v) i j) := by
  simp only [Matrix.mul_apply]
  apply Differentiable.fun_sum
  intro k _
  apply Differentiable.mul
  · apply Differentiable.fun_sum
    intro l _
    exact (corr_entry_differentiable i l).mul_const _
  · exact corr_entry_differentiable k j

lemma coordinate_domain_open : IsOpen coordDomain := by
  have h : coordDomain = ⋂ i : Fin 4,
      {v : Fin 6 → ℝ | 0 < (corrOfVec v * H 4 * corrOfVec v) i i} := by
    ext v
    simp [coordDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (scatter_entry_differentiable i i).continuous

lemma pearson_coordinate_differentiable (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (i j : Fin 4) :
    DifferentiableAt ℝ (fun w => pearson (corrOfVec w) i j) v := by
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hd (k : Fin 4) :
      DifferentiableAt ℝ (fun w => (rowLen (corrOfVec w) k)⁻¹) v := by
    apply DifferentiableAt.inv
    · exact ((scatter_entry_differentiable k k) v).sqrt (hv k).ne'
    · exact (Real.sqrt_pos.mpr (hv k)).ne'
  exact ((hd i).mul ((scatter_entry_differentiable i j) v)).mul (hd j)

lemma coordinate_map_differentiable : DifferentiableOn ℝ coordMap coordDomain := by
  intro v hv
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro k
  fin_cases k <;> exact pearson_coordinate_differentiable v hv _ _


lemma corr_line (v z : Fin 6 → ℝ) (t : ℝ) :
    corrOfVec (v + t • z) = corrOfVec v + t • delta z := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [corrOfVec, delta, Matrix.cons_val]

lemma scatter_line_derivative (v z : Fin 6 → ℝ) :
    HasDerivAt (fun t : ℝ => corrOfVec (v + t • z) * H 4 * corrOfVec (v + t • z))
      (delta z * H 4 * corrOfVec v + corrOfVec v * H 4 * delta z) 0 := by
  have he (i j : Fin 4) : HasDerivAt
      (fun t : ℝ => corrOfVec (v + t • z) i j) (delta z i j) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).mul_const (delta z i j)).const_add
      (corrOfVec v i j) using 1
    · ext t
      rw [corr_line]
      rfl
    · simp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
      (he i l).mul_const (H 4 l k))).mul (he k j))
  simpa only [zero_smul, add_zero, Matrix.mul_apply, Matrix.add_apply,
    Finset.sum_add_distrib, Pi.mul_apply] using hh

noncomputable def entryDerivative (R Z : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ℝ :=
  let M := Z * H 4 * R + R * H 4 * Z
  M i j / (rowLen R i * rowLen R j) -
    pearson R i j / 2 * (M i i / rowLen R i ^ 2 + M j j / rowLen R j ^ 2)

lemma pearson_line_derivative (v z : Fin 6 → ℝ) (hv : v ∈ coordDomain) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => pearson (corrOfVec (v + t • z)) i j)
      (entryDerivative (corrOfVec v) (delta z) i j) 0 := by
  have hS (a b : Fin 4) :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (scatter_line_derivative v z) a) b
  have hd (a : Fin 4) := ((hS a a).sqrt (by simpa using (hv a).ne')).inv
      (by simpa using (Real.sqrt_pos.mpr (hv a)).ne')
  have hh := ((hd i).mul (hS i j)).mul (hd j)
  simp only [Pi.mul_apply, Pi.inv_apply, zero_smul, add_zero] at hh
  convert hh using 1
  · simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul, rowLen, rowLenSq]
    rfl
  · unfold entryDerivative pearson rowLen rowLenSq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp [(Real.sqrt_pos.mpr (hv i)).ne', (Real.sqrt_pos.mpr (hv j)).ne']
    ring

lemma pearson_fderiv_apply (v z : Fin 6 → ℝ) (hv : v ∈ coordDomain) (i j : Fin 4) :
    fderiv ℝ (fun w => pearson (corrOfVec w) i j) v z =
      entryDerivative (corrOfVec v) (delta z) i j := by
  have hline : HasDerivAt (fun t : ℝ => v + t • z) z 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add v
  exact ((pearson_coordinate_differentiable v hv i j).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)).unique (pearson_line_derivative v z hv i j)


lemma coord_fderiv_apply (v z : Fin 6 → ℝ) (hv : v ∈ coordDomain) :
    fderiv ℝ coordMap v z = offVec (entryDerivative (corrOfVec v) (delta z)) := by
  have hdiff := coordinate_map_differentiable.differentiableAt
    (coordinate_domain_open.mem_nhds hv)
  ext k
  have hh := congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ => L z)
    (hasFDerivAt_pi'.mp hdiff.hasFDerivAt k).fderiv
  fin_cases k <;> exact hh.symm.trans (pearson_fderiv_apply v z hv _ _)

noncomputable def jacobian (R : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => offVec (entryDerivative R (delta (Pi.single j 1))) i

lemma coord_charpoly (v : Fin 6 → ℝ) (hv : v ∈ coordDomain) :
    LinearMap.charpoly (fderiv ℝ coordMap v).toLinearMap =
      (jacobian (corrOfVec v)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 6))]
  congr 1
  ext i j
  simpa [LinearMap.toMatrix_apply, Pi.basisFun_repr, jacobian] using
    congrFun (coord_fderiv_apply v (Pi.single j 1) hv) i


set_option maxRecDepth 2048

noncomputable def permLinear (π : Equiv.Perm (Fin 4)) :
    (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun z := offVec ((delta z).submatrix π π)
  map_add' x y := by
    ext k
    rw [delta_add]
    fin_cases k <;> rfl
  map_smul' a x := by
    ext k
    rw [delta_smul]
    fin_cases k <;> rfl

lemma delta_permLinear (π : Equiv.Perm (Fin 4)) (z : Fin 6 → ℝ) :
    delta (permLinear π z) = (delta z).submatrix π π := by
  apply delta_offVec
  · intro i j; exact delta_symm z (π i) (π j)
  · intro i; exact delta_diag z (π i)

lemma permLinear_inverse (π : Equiv.Perm (Fin 4)) (z : Fin 6 → ℝ) :
    permLinear π.symm (permLinear π z) = z := by
  change offVec ((delta (permLinear π z)).submatrix π.symm π.symm) = z
  rw [delta_permLinear]
  simpa [Matrix.submatrix_submatrix] using offVec_delta z

noncomputable def permEquiv (π : Equiv.Perm (Fin 4)) :
    (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  { permLinear π with
    invFun := permLinear π.symm
    left_inv := permLinear_inverse π
    right_inv := fun z => permLinear_inverse π.symm z }

lemma H_perm (π : Equiv.Perm (Fin 4)) : (H 4).submatrix π π = H 4 := by
  ext i j
  simp [H, Matrix.submatrix_apply, Matrix.one_apply, onesMat, π.injective.eq_iff]

lemma scatter_perm (π : Equiv.Perm (Fin 4)) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    R.submatrix π π * H 4 * R.submatrix π π = (R * H 4 * R).submatrix π π := by
  calc
    _ = R.submatrix π π * (H 4).submatrix π π * R.submatrix π π := by rw [H_perm]
    _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

lemma rowLen_perm (π : Equiv.Perm (Fin 4)) (R : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    rowLen (R.submatrix π π) i = rowLen R (π i) := by
  simp only [rowLen, rowLenSq, scatter_perm, Matrix.submatrix_apply]

lemma pearson_perm (π : Equiv.Perm (Fin 4)) (R : Matrix (Fin 4) (Fin 4) ℝ) :
    pearson (R.submatrix π π) = (pearson R).submatrix π π := by
  ext i j
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul, rowLen_perm,
    scatter_perm, Matrix.submatrix_apply]

lemma corr_symm (v : Fin 6 → ℝ) : (corrOfVec v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma corr_delta (v : Fin 6 → ℝ) : corrOfVec v = 1 + delta v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrOfVec, delta]

lemma corr_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) :
    corrOfVec (permEquiv π v) = (corrOfVec v).submatrix π π := by
  change corrOfVec (permLinear π v) = _
  rw [corr_delta, delta_permLinear, corr_delta]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, π.injective.eq_iff]

lemma pearson_symm (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm) :
    (pearson R).IsSymm := by
  have hH : (H 4).IsSymm := by
    ext i j
    simp [H, onesMat, Matrix.one_apply, eq_comm]
  change (pearson R)ᵀ = pearson R
  simp only [pearson, Matrix.transpose_mul, Matrix.diagonal_transpose, hR.eq, hH.eq]
  simp only [Matrix.mul_assoc]

lemma permLinear_offVec (π : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.IsSymm) : permLinear π (offVec A) = offVec (A.submatrix π π) := by
  have hs : ∀ i j, A i j = A j i := fun i j => by
    simpa using congrFun (congrFun hA.eq j) i
  change offVec ((delta (offVec A)).submatrix π π) = _
  ext k
  fin_cases k <;> simp only [offVec, Matrix.submatrix_apply] <;>
    apply delta_offVec_entry A hs <;> exact π.injective.ne (by decide)

lemma coordMap_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) :
    coordMap (permEquiv π v) = permEquiv π (coordMap v) := by
  change offVec (pearson (corrOfVec (permEquiv π v))) =
    permLinear π (offVec (pearson (corrOfVec v)))
  rw [corr_perm, pearson_perm, permLinear_offVec π _ (pearson_symm _ (corr_symm v))]


lemma fderiv_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) :
    (fderiv ℝ coordMap (permEquiv π v)).toLinearMap =
      (permEquiv π).conj ((fderiv ℝ coordMap v).toLinearMap) := by
  let e := (permEquiv π).toContinuousLinearEquiv
  have heq : coordMap = e ∘ coordMap ∘ e.symm := by
    funext x
    change coordMap x = permEquiv π (coordMap (e.symm x))
    rw [← coordMap_perm]
    exact congrArg coordMap (e.apply_symm_apply x).symm
  have hd : fderiv ℝ coordMap (e v) =
      (e : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)).comp
        ((fderiv ℝ coordMap v).comp
          (e.symm : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))) := by
    calc
      fderiv ℝ coordMap (e v) = fderiv ℝ (e ∘ coordMap ∘ e.symm) (e v) := by
        conv_lhs => rw [heq]
      _ = _ := by rw [e.comp_fderiv, e.symm.comp_right_fderiv, e.symm_apply_apply]
  apply LinearMap.ext
  intro z
  funext k
  exact congrFun (congrArg (fun f : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) => f z) hd) k

lemma coord_charpoly_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) :
    LinearMap.charpoly (fderiv ℝ coordMap (permEquiv π v)).toLinearMap =
      LinearMap.charpoly (fderiv ℝ coordMap v).toLinearMap := by
  rw [fderiv_perm, LinearEquiv.charpoly_conj]

lemma corr_injective : Function.Injective corrOfVec := by
  intro v w h
  have hh := congrArg offVec h
  simpa [offVec, corrOfVec, funext_iff, Fin.forall_fin_succ] using hh

lemma coord_charpoly_orbit (A N : Matrix (Fin 4) (Fin 4) ℝ)
    (v w : Fin 6 → ℝ) (hv : corrOfVec v = N) (hw : corrOfVec w = A)
    (horb : N ∈ FPC.Orb A) :
    LinearMap.charpoly (fderiv ℝ coordMap v).toLinearMap =
      LinearMap.charpoly (fderiv ℝ coordMap w).toLinearMap := by
  obtain ⟨π, hπ⟩ := horb
  have h : v = permEquiv π w := corr_injective (by rw [hv, corr_perm, hw, hπ])
  rw [h]
  exact coord_charpoly_perm π w

lemma coordDomain_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ)
    (hv : v ∈ coordDomain) : permEquiv π v ∈ coordDomain := by
  intro i
  rw [corr_perm, scatter_perm]
  exact hv (π i)

lemma jacobian_charpoly_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ)
    (hv : v ∈ coordDomain) :
    (jacobian ((corrOfVec v).submatrix π π)).charpoly = (jacobian (corrOfVec v)).charpoly := by
  rw [← corr_perm, ← coord_charpoly _ (coordDomain_perm π v hv), ← coord_charpoly _ hv]
  exact coord_charpoly_perm π v


lemma corr_offVec (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm)
    (hd : ∀ i, R i i = 1) : corrOfVec (offVec R) = R := by
  have hs : ∀ i j, R i j = R j i := fun i j => hR.apply j i
  rw [corr_delta]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [delta_diag, hd]
  · simp [Matrix.one_apply, hij, delta_offVec_entry R hs i j hij]

lemma jacobian_charpoly_submatrix (π : Equiv.Perm (Fin 4))
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm) (hd : ∀ i, R i i = 1)
    (hp : ∀ i, 0 < (R * H 4 * R) i i) :
    (jacobian (R.submatrix π π)).charpoly = (jacobian R).charpoly := by
  have hv : offVec R ∈ coordDomain := by
    change ∀ i, 0 < (corrOfVec (offVec R) * H 4 * corrOfVec (offVec R)) i i
    rwa [corr_offVec R hR hd]
  simpa only [corr_offVec R hR hd] using jacobian_charpoly_perm π (offVec R) hv

lemma legal_coord (v : Fin 6 → ℝ) (hv : NaturalDomain (corrOfVec v)) :
    v ∈ coordDomain := by
  intro i
  exact Real.sqrt_pos.mp (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num)
    (corrOfVec v) hv i)

lemma rowLen_T (i : Fin 4) : rowLen FPC.T i = 2 / Real.sqrt 3 := by
  fin_cases i <;> norm_num [rowLen, rowLenSq, FPC.T, H, onesMat,
    Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

lemma rowLen_T_mul (i j : Fin 4) : rowLen FPC.T i * rowLen FPC.T j = 4 / 3 := by
  rw [rowLen_T, rowLen_T]
  have h : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  nlinarith

lemma pearson_entry (R : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    pearson R i j = (R * H 4 * R) i j / (rowLen R i * rowLen R j) := by
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv,
    _root_.mul_inv_rev]
  ring

lemma pearson_T : pearson FPC.T = FPC.T := by
  ext i j
  rw [pearson_entry, rowLen_T_mul]
  fin_cases i <;> fin_cases j <;> norm_num [FPC.T, H, onesMat,
    Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

noncomputable def JT : Matrix (Fin 6) (Fin 6) ℝ :=
  !![4/3, -1/3, -1/3, -1/3, -1/3, 0;
     -1/3, 4/3, -1/3, -1/3, 0, -1/3;
     -1/3, -1/3, 4/3, 0, -1/3, -1/3;
     -1/3, -1/3, 0, 4/3, -1/3, -1/3;
     -1/3, 0, -1/3, -1/3, 4/3, -1/3;
     0, -1/3, -1/3, -1/3, -1/3, 4/3]

set_option maxHeartbeats 1000000 in
lemma derivative_T (z : Fin 6 → ℝ) :
    offVec (entryDerivative FPC.T (delta z)) = JT *ᵥ z := by
  ext i
  fin_cases i <;>
    simp only [offVec, entryDerivative, pow_two, rowLen_T_mul, pearson_T] <;>
    norm_num [delta, FPC.T, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Pi.single_apply, Matrix.cons_val, JT,
      Matrix.vecMul, Matrix.mulVec, dotProduct] <;> ring

lemma jacobian_T : jacobian FPC.T = JT := by
  ext i j
  change offVec (entryDerivative FPC.T (delta (Pi.single j 1))) i = JT i j
  rw [derivative_T]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma charpoly_JT : JT.charpoly = Polynomial.X *
    (Polynomial.X - Polynomial.C (4/3 : ℝ)) ^ 3 *
    (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2 := by
  let P : Matrix (Fin 6) (Fin 6) ℝ :=
    !![1, 0, 0, -1, 0, 1;
       1, 0, -1, 0, 1, 0;
       1, -1, 0, 0, -1, -1;
       1, 1, 0, 0, -1, -1;
       1, 0, 1, 0, 1, 0;
       1, 0, 0, 1, 0, 1]
  let Q : Matrix (Fin 6) (Fin 6) ℝ :=
    !![1/6, 1/6, 1/6, 1/6, 1/6, 1/6;
       0, 0, -1/2, 1/2, 0, 0;
       0, -1/2, 0, 0, 1/2, 0;
       -1/2, 0, 0, 0, 0, 1/2;
       -1/6, 1/3, -1/6, -1/6, 1/3, -1/6;
       1/3, -1/6, -1/6, -1/6, -1/6, 1/3]
  let d : Fin 6 → ℝ := ![0, 4/3, 4/3, 4/3, 2, 2]
  have hJ : JT = (P * diagonal d) * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [JT, P, Q, d, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val,
        Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val]
  rw [hJ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
    Matrix.charpoly_diagonal]
  simp [d, Fin.prod_univ_succ]
  ring

end FixedPoints.Helpers.N4Coord
