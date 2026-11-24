import FixedPoints.Defs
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
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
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
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.GC4Coords
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.GC4.neighborhood_s_captures_legal_orbits
import FixedPoints.Cards.FPC.six_orthogonal_repeated_point_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.FPC.twelve_nonorthogonal_two_line_fixed_points
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.spectra_at_fixed_points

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


noncomputable def delta (z : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, z 0, z 1, z 2; z 0, 0, z 3, z 4;
     z 1, z 3, 0, z 5; z 2, z 4, z 5, 0]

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


noncomputable def offVec (R : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![R 0 1, R 0 2, R 0 3, R 1 2, R 1 3, R 2 3]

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


set_option maxRecDepth 2048

lemma delta_symm (z : Fin 6 → ℝ) (i j : Fin 4) : delta z i j = delta z j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma delta_diag (z : Fin 6 → ℝ) (i : Fin 4) : delta z i i = 0 := by
  fin_cases i <;> rfl

lemma delta_offVec (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) : delta (offVec A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [delta, offVec]
  all_goals exact hs _ _

lemma delta_offVec_entry (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : ∀ i j, A i j = A j i) (i j : Fin 4) (hij : i ≠ j) :
    delta (offVec A) i j = A i j := by
  fin_cases i <;> fin_cases j <;> simp_all [delta, offVec]
  all_goals exact hs _ _

lemma offVec_delta (z : Fin 6 → ℝ) : offVec (delta z) = z := by
  ext k
  fin_cases k <;> rfl

lemma delta_add (x y : Fin 6 → ℝ) : delta (x + y) = delta x + delta y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [delta]

lemma delta_smul (a : ℝ) (x : Fin 6 → ℝ) : delta (a • x) = a • delta x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [delta]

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
  · simp [hij, delta_offVec_entry R hs i j hij]

lemma jacobian_charpoly_submatrix (π : Equiv.Perm (Fin 4))
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm) (hd : ∀ i, R i i = 1)
    (hp : ∀ i, 0 < (R * H 4 * R) i i) :
    (jacobian (R.submatrix π π)).charpoly = (jacobian R).charpoly := by
  have hv : offVec R ∈ coordDomain := by
    change ∀ i, 0 < (corrOfVec (offVec R) * H 4 * corrOfVec (offVec R)) i i
    rwa [corr_offVec R hR hd]
  simpa only [corr_offVec R hR hd] using jacobian_charpoly_perm π (offVec R) hv

lemma charpoly_reduce_orbit (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsSymm) (hd : ∀ i, A i i = 1)
    (horb : corrOfVec v ∈ FPC.Orb A) :
    LinearMap.charpoly (fderiv ℝ coordMap v).toLinearMap = (jacobian A).charpoly := by
  obtain ⟨π, hπ⟩ := horb
  have he : v = permEquiv π (offVec A) := by
    apply corr_injective
    rw [corr_perm, corr_offVec A hA hd]
    exact hπ
  have hp : offVec A ∈ coordDomain := by
    have hh := coordDomain_perm π.symm v hv
    rw [he] at hh
    change permLinear π.symm (permLinear π (offVec A)) ∈ coordDomain at hh
    rwa [permLinear_inverse] at hh
  rw [he, coord_charpoly_perm, coord_charpoly _ hp, corr_offVec A hA hd]

lemma charpoly_reduce_legal_orbit (N : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 6 → ℝ) (hN : NaturalDomain N) (hvN : corrOfVec v = N)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (horb : N ∈ FPC.Orb A) :
    LinearMap.charpoly (fderiv ℝ coordMap v).toLinearMap = (jacobian A).charpoly := by
  have hv : v ∈ coordDomain := by
    intro i
    rw [hvN]
    exact Real.sqrt_pos.mp
      (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) N hN i)
  have hs : A.IsSymm := by
    obtain ⟨π, hπ⟩ := horb
    have hh := hN.1.isHermitian.isSymm
    rw [hπ] at hh
    apply Matrix.IsSymm.ext
    intro i j
    simpa only [Matrix.submatrix_apply, π.apply_symm_apply] using
      hh.apply (π.symm i) (π.symm j)
  have hd : ∀ i, A i i = 1 := by
    obtain ⟨π, hπ⟩ := horb
    intro i
    have hh := hN.2.1 (π.symm i)
    simpa only [hπ, Matrix.submatrix_apply, π.apply_symm_apply] using hh
  exact charpoly_reduce_orbit v hv A hs hd (by rwa [hvN])


lemma legal_coord (v : Fin 6 → ℝ) (hv : NaturalDomain (corrOfVec v)) :
    v ∈ coordDomain := by
  intro i
  exact Real.sqrt_pos.mp (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num)
    (corrOfVec v) hv i)
open FixedPoints.Proofs.GC4.neighborhood_s_captures_legal_orbits in
lemma sign_fderiv (v : Fin 6 → ℝ) (hv : v ∈ coordDomain)
    (s : Fin 4 → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1)
    (hvs : corrOfVec v = vecMulVec s s) : fderiv ℝ coordMap v = 0 := by
  have hpos : 0 < cc s := by
    have hh := hv (0 : Fin 4)
    change 0 < (corrOfVec v * H 4 * corrOfVec v) 0 0 at hh
    have heq : qq (corrOfVec v) 0 0 = (corrOfVec v * H 4 * corrOfVec v) 0 0 := by
      rw [qq_matrix, (corr_symm v).eq]
    rw [← heq, hvs, qq_diag s hs] at hh
    exact hh
  have hdiff : DifferentiableAt ℝ corrOfVec v :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      corr_entry_differentiable i j v
  have hd : HasFDerivAt (fun w => ff (corrOfVec w))
      (0 : (Fin 6 → ℝ) →L[ℝ] (Fin 4 → Fin 4 → ℝ)) v := by
    have hh := (deriv_ff_sign s hs hpos)
    rw [← hvs] at hh
    convert hh.comp v hdiff.hasFDerivAt using 1 <;> rfl
  have he (i j : Fin 4) : HasFDerivAt (fun w => ff (corrOfVec w) i j)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) v := by
    simpa only [ContinuousLinearMap.comp_zero] using
      hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hd i) j
  have hfun : coordMap = fun w => offVec (ff (corrOfVec w)) := by
    funext w
    rw [ff_pearson _ (corr_symm w)]
    rfl
  rw [hfun]
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi''
  intro k
  fin_cases k <;> convert he _ _ using 1 <;> rfl


lemma fixed_pearson (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R ∈ FixedPointSet 4) :
    pearson R = R := by
  have hd := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) R hR.1
  unfold pearson
  rw [hR.2]
  ext i j
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  field_simp [(hd i).ne', (hd j).ne']

lemma fixed_A : pearson FPC.Q = FPC.Q :=
  fixed_pearson _ ((FixedPoints.FPC.six_orthogonal_repeated_point_fixed_points
    (by norm_num)).2 _ ⟨Equiv.refl _, rfl⟩).1

lemma fixed_P : pearson FPC.V = FPC.V :=
  fixed_pearson _ ((FixedPoints.FPC.six_antipodal_correlated_pair_fixed_points
    (by norm_num)).2 _ ⟨Equiv.refl _, rfl⟩).1

lemma fixed_Q : pearson FPC.U = FPC.U :=
  fixed_pearson _ ((FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points
    (by norm_num)).2 _ ⟨Equiv.refl _, rfl⟩).2.1

noncomputable def JA (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 0;
     -q/4, 3*q/4, q/4, -q/2, 0, 0;
     -q/4, q/4, 3*q/4, 0, -q/2, 0;
     -q/4, -q/2, 0, 3*q/4, q/4, 0;
     -q/4, 0, -q/2, q/4, 3*q/4, 0;
     0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 1000000 in
lemma derivative_A (z : Fin 6 → ℝ) :
    offVec (entryDerivative FPC.Q (delta z)) = JA (Real.sqrt 2) *ᵥ z := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i
  fin_cases i <;>
    simp only [offVec, entryDerivative, fixed_A] <;>
    norm_num [delta, FPC.Q, H, onesMat, rowLen, rowLenSq, Matrix.mul_apply,
      Fin.sum_univ_succ, Finset.filter_singleton, Matrix.one_apply, Matrix.cons_val, JA,
      Matrix.vecMul, Matrix.mulVec, dotProduct] <;>
    field_simp <;> ring_nf <;> norm_num [hsq, Finset.filter_singleton] <;> ring

lemma jacobian_A : jacobian FPC.Q = JA (Real.sqrt 2) := by
  ext i j
  change offVec (entryDerivative FPC.Q (delta (Pi.single j 1))) i = _
  rw [derivative_A]
  simp

noncomputable def JP (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 0;
     -q/6, 5*q/6, 0, -q/2, 0, 0;
     -q/6, 0, 5*q/6, 0, -q/2, 0;
     -q/6, -q/2, 0, 5*q/6, 0, 0;
     -q/6, 0, -q/2, 0, 5*q/6, 0;
     0, -1/3, -1/3, -1/3, -1/3, 2]

set_option maxHeartbeats 1000000 in
lemma derivative_P (z : Fin 6 → ℝ) :
    offVec (entryDerivative FPC.V (delta z)) = JP (Real.sqrt 3) *ᵥ z := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i
  fin_cases i <;>
    simp only [offVec, entryDerivative, fixed_P] <;>
    norm_num [delta, FPC.V, H, onesMat, rowLen, rowLenSq, Matrix.mul_apply,
      Fin.sum_univ_succ, Finset.filter_singleton, Matrix.one_apply, Matrix.cons_val, JP,
      Matrix.vecMul, Matrix.mulVec, dotProduct] <;>
    field_simp <;> ring_nf <;> norm_num [hsq, Finset.filter_singleton] <;> ring

lemma jacobian_P : jacobian FPC.V = JP (Real.sqrt 3) := by
  ext i j
  change offVec (entryDerivative FPC.V (delta (Pi.single j 1))) i = _
  rw [derivative_P]
  simp

noncomputable def JQ (q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, -1/2, 0, -1/2, 0, 0;
     -1/2, 1, 0, -1/2, 0, 0;
     -q/6, -q/6, 7*q/6, 0, -q/3, -q/3;
     -1/2, -1/2, 0, 1, 0, 0;
     -q/6, 0, -q/3, -q/6, 7*q/6, -q/3;
     0, -q/6, -q/3, -q/6, -q/3, 7*q/6]

set_option maxHeartbeats 1000000 in
lemma derivative_Q (z : Fin 6 → ℝ) :
    offVec (entryDerivative FPC.U (delta z)) = JQ (Real.sqrt 2) *ᵥ z := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i
  fin_cases i <;>
    simp only [offVec, entryDerivative, fixed_Q] <;>
    norm_num [delta, FPC.U, H, onesMat, rowLen, rowLenSq, Matrix.mul_apply,
      Fin.sum_univ_succ, Finset.filter_singleton, Matrix.one_apply, Matrix.cons_val, JQ,
      Matrix.vecMul, Matrix.mulVec, dotProduct] <;>
    field_simp <;> ring_nf <;> norm_num [hsq, Finset.filter_singleton] <;> ring

lemma jacobian_Q : jacobian FPC.U = JQ (Real.sqrt 2) := by
  ext i j
  change offVec (entryDerivative FPC.U (delta (Pi.single j 1))) i = _
  rw [derivative_Q]
  simp

lemma charpoly_lower_change (J P Q U : Matrix (Fin 6) (Fin 6) ℝ)
    (hPQ : P * Q = 1) (hU : Q * J * P = U) (ht : Uᵀ.IsUpperTriangular) :
    J.charpoly = ∏ i : Fin 6, (Polynomial.X - Polynomial.C (U i i)) := by
  have h : J.charpoly = U.charpoly := by
    rw [← hU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  rw [h, ← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ ht]
  rfl

set_option maxHeartbeats 1000000 in
lemma charpoly_JA (q : ℝ) : (JA q).charpoly =
    (Polynomial.X - Polynomial.C (0)) * (Polynomial.X - Polynomial.C (0)) * (Polynomial.X - Polynomial.C (0)) * (Polynomial.X - Polynomial.C (q/2)) * (Polynomial.X - Polynomial.C (q)) * (Polynomial.X - Polynomial.C (3*q/2)) := by
  let P : Matrix (Fin 6) (Fin 6) ℝ := !![1, 1, 0, 0, 0, 0;
     1, 0, 0, 1, 1, -1;
     0, 1, 0, 1, -1, -1;
     1, 0, 0, 1, -1, 1;
     0, 1, 0, 1, 1, 1;
     0, 0, 1, 0, 0, 0]
  let Q : Matrix (Fin 6) (Fin 6) ℝ := !![1/2, 1/4, -1/4, 1/4, -1/4, 0;
     1/2, -1/4, 1/4, -1/4, 1/4, 0;
     0, 0, 0, 0, 0, 1;
     -1/2, 1/4, 1/4, 1/4, 1/4, 0;
     0, 1/4, -1/4, -1/4, 1/4, 0;
     0, -1/4, -1/4, 1/4, 1/4, 0]
  let U : Matrix (Fin 6) (Fin 6) ℝ := !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, q/2, 0, 0;
     0, 0, 0, 0, q, 0;
     0, 0, 0, 0, 0, 3*q/2]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.cons_val]
  have hU : Q * JA q * P = U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, U, JA, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.cons_val] <;> ring
  have ht : Uᵀ.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.cons_val] at *
  rw [charpoly_lower_change (JA q) P Q U hPQ hU ht]
  simp [U, Fin.prod_univ_succ]
  ring

set_option maxHeartbeats 1000000 in
lemma charpoly_JP (q : ℝ) : (JP q).charpoly =
    (Polynomial.X - Polynomial.C (0)) * (Polynomial.X - Polynomial.C (q/3)) * (Polynomial.X - Polynomial.C (q/3)) * (Polynomial.X - Polynomial.C (4*q/3)) * (Polynomial.X - Polynomial.C (4*q/3)) * (Polynomial.X - Polynomial.C (2)) := by
  let P : Matrix (Fin 6) (Fin 6) ℝ := !![1, 0, 0, 0, 0, 0;
     0, 1, 0, -1, 0, 0;
     0, 0, 1, 0, -1, 0;
     0, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1]
  let Q : Matrix (Fin 6) (Fin 6) ℝ := !![1, 0, 0, 0, 0, 0;
     0, 1/2, 0, 1/2, 0, 0;
     0, 0, 1/2, 0, 1/2, 0;
     0, -1/2, 0, 1/2, 0, 0;
     0, 0, -1/2, 0, 1/2, 0;
     0, 0, 0, 0, 0, 1]
  let U : Matrix (Fin 6) (Fin 6) ℝ := !![0, 0, 0, 0, 0, 0;
     -q/6, q/3, 0, 0, 0, 0;
     -q/6, 0, q/3, 0, 0, 0;
     0, 0, 0, 4*q/3, 0, 0;
     0, 0, 0, 0, 4*q/3, 0;
     0, -2/3, -2/3, 0, 0, 2]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.cons_val]
  have hU : Q * JP q * P = U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, U, JP, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.cons_val] <;> ring
  have ht : Uᵀ.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.cons_val] at *
  rw [charpoly_lower_change (JP q) P Q U hPQ hU ht]
  simp [U, Fin.prod_univ_succ]
  ring

set_option maxHeartbeats 1000000 in
lemma charpoly_JQ (q : ℝ) : (JQ q).charpoly =
    (Polynomial.X - Polynomial.C (0)) * (Polynomial.X - Polynomial.C (3/2)) * (Polynomial.X - Polynomial.C (3/2)) * (Polynomial.X - Polynomial.C (q/2)) * (Polynomial.X - Polynomial.C (3*q/2)) * (Polynomial.X - Polynomial.C (3*q/2)) := by
  let P : Matrix (Fin 6) (Fin 6) ℝ := !![1, -1, -1, 0, 0, 0;
     1, 1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, -1;
     1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 1, 0;
     0, 0, 0, 1, 0, 1]
  let Q : Matrix (Fin 6) (Fin 6) ℝ := !![1/3, 1/3, 0, 1/3, 0, 0;
     -1/3, 2/3, 0, -1/3, 0, 0;
     -1/3, -1/3, 0, 2/3, 0, 0;
     0, 0, 1/3, 0, 1/3, 1/3;
     0, 0, -1/3, 0, 2/3, -1/3;
     0, 0, -1/3, 0, -1/3, 2/3]
  let U : Matrix (Fin 6) (Fin 6) ℝ := !![0, 0, 0, 0, 0, 0;
     0, 3/2, 0, 0, 0, 0;
     0, 0, 3/2, 0, 0, 0;
     -q/3, 0, 0, q/2, 0, 0;
     0, q/6, 0, 0, 3*q/2, 0;
     0, -q/6, -q/6, 0, 0, 3*q/2]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.cons_val]
  have hU : Q * JQ q * P = U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, U, JQ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_succ, Matrix.cons_val] <;> ring
  have ht : Uᵀ.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.cons_val] at *
  rw [charpoly_lower_change (JQ q) P Q U hPQ hU ht]
  simp [U, Fin.prod_univ_succ]
  ring

lemma charpoly_jacobian_A : (jacobian FPC.Q).charpoly =
    Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
      (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
      (Polynomial.X - Polynomial.C (3 / Real.sqrt 2)) := by
  have hs : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht : 3 * Real.sqrt 2 / 2 = 3 / Real.sqrt 2 := by
    rw [mul_div_assoc, hs, mul_one_div]
  rw [jacobian_A, charpoly_JA, hs, ht]
  simp only [Polynomial.C_0, sub_zero]
  ring

lemma charpoly_jacobian_P : (jacobian FPC.V).charpoly =
    Polynomial.X * (Polynomial.X - Polynomial.C (1 / Real.sqrt 3)) ^ 2 *
      (Polynomial.X - Polynomial.C (4 / Real.sqrt 3)) ^ 2 *
      (Polynomial.X - Polynomial.C 2) := by
  have hs : Real.sqrt 3 / 3 = 1 / Real.sqrt 3 := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have ht : 4 * Real.sqrt 3 / 3 = 4 / Real.sqrt 3 := by
    rw [mul_div_assoc, hs, mul_one_div]
  rw [jacobian_P, charpoly_JP, hs, ht]
  simp only [Polynomial.C_0, sub_zero]
  ring

lemma charpoly_jacobian_Q : (jacobian FPC.U).charpoly =
    Polynomial.X * (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
      (Polynomial.X - Polynomial.C (3 / 2)) ^ 2 *
      (Polynomial.X - Polynomial.C (3 / Real.sqrt 2)) ^ 2 := by
  have hs : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht : 3 * Real.sqrt 2 / 2 = 3 / Real.sqrt 2 := by
    rw [mul_div_assoc, hs, mul_one_div]
  rw [jacobian_Q, charpoly_JQ, hs, ht]
  simp only [Polynomial.C_0, sub_zero]
  ring


open Polynomial
open scoped Matrix

lemma b_root_exists : ∃! c : ℝ,
    (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  simpa using (FPC.isolating_intervals_coupled_quartic
    (C 33 * X ^ 4 - C 28 * X ^ 3 + C 166 * X ^ 2 - C 28 * X + C 1) rfl).2

lemma b_root_bounds :
    (121 / 1000 < FPC.cStar ∧ FPC.cStar < 122 / 1000) ∧
      33 * FPC.cStar ^ 4 - 28 * FPC.cStar ^ 3 +
        166 * FPC.cStar ^ 2 - 28 * FPC.cStar + 1 = 0 := by
  unfold FPC.cStar
  rw [dite_eq_left b_root_exists]
  exact Classical.choose_spec b_root_exists.exists

lemma b_eigen_bounds :
    0 < Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
      (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) ∧
    Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
      (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) < 1 ∧
    1 < 2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
      (14 * FPC.cStar - 1 - FPC.cStar ^ 2) := by
  have hlo := b_root_bounds.1.1
  have hhi := b_root_bounds.1.2
  have hc : 0 < FPC.cStar := by linarith
  have hc1 : FPC.cStar < 1 := by linarith
  have hc2 : FPC.cStar ^ 2 < 1 := by nlinarith
  have ha : 0 < 11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3 := by nlinarith [sq_nonneg FPC.cStar]
  have hb : 0 < 3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11 := by nlinarith [sq_nonneg FPC.cStar]
  have hc2' : FPC.cStar ^ 2 < (122 / 1000 : ℝ) ^ 2 := by nlinarith
  have hd : 0 < 14 * FPC.cStar - 1 - FPC.cStar ^ 2 := by nlinarith
  refine ⟨Real.sqrt_pos.mpr (div_pos ha hb), ?_, ?_⟩
  · apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
    norm_num only [one_pow]
    exact (div_lt_one hb).mpr (by nlinarith)
  · apply (one_lt_div hd).mpr
    have hc3 : 0 < FPC.cStar ^ 3 := pow_pos hc 3
    nlinarith

lemma b_rowlenSq (c : ℝ) : rowLenSq (FPC.W c) =
    ![(11 * c ^ 2 - 2 * c + 3) / 4,
      (3 * c ^ 2 - 2 * c + 11) / 4,
      (3 * c ^ 2 - 2 * c + 11) / 4,
      (3 * c ^ 2 - 2 * c + 11) / 4] := by
  ext i
  fin_cases i <;>
    norm_num [rowLenSq, FPC.W, H, onesMat, Matrix.mul_apply,
      Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.cons_val, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 8192 in
lemma b_charpoly_generic (a b d e p q : ℝ) :
    (!![a,b,d,p,q,0; b,a,d,p,0,q; -b,-b,e,0,p,p;
         0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0] : Matrix (Fin 6) (Fin 6) ℝ).charpoly =
      X ^ 3 * (X - C (a - b)) * ((X - C (a + b)) * (X - C e) + C (2 * b * d)) := by
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row _ 5]
  norm_num [Fin.sum_univ_succ, Matrix.charmatrix_apply, Matrix.cons_val,
    Matrix.diagonal_apply, Matrix.submatrix_apply, Fin.succAbove]
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_succ, Matrix.charmatrix_apply, Matrix.cons_val,
    Matrix.diagonal_apply, Matrix.submatrix_apply, Fin.succAbove]
  rw [Matrix.det_succ_row _ 3]
  norm_num [Fin.sum_univ_succ, Matrix.charmatrix_apply, Matrix.cons_val,
    Matrix.diagonal_apply, Matrix.submatrix_apply, Fin.succAbove, Matrix.det_fin_three, map_add, map_sub, map_mul, map_ofNat]
  ring

set_option maxHeartbeats 2000000 in
lemma b_jacobian_generic (c u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hlen : rowLen (FPC.W c) = ![u,v,v,v])
    (hfix : pearson (FPC.W c) = FPC.W c) :
    jacobian (FPC.W c) =
      let a := (6-2*c)/(4*u*v) - c*(3*c-1)/(4*u^2) - c*(3*c-1)/(4*v^2)
      let b := (3-c)/(4*u*v) - c*(3*c-1)/(4*u^2)
      let d := -(5+c)/(4*u*v) + c*(5*c+1)/(4*u^2)
      let e := 2/(u*v) - c*(5*c+1)/(4*u^2) - c*(3*c-1)/(4*v^2)
      let p := (3*c-1)/(4*u*v) + c*(c-3)/(4*v^2)
      let q := -(5*c+1)/(4*u*v) + c*(c+5)/(4*v^2)
      !![a,b,d,p,q,0; b,a,d,p,0,q; -b,-b,e,0,p,p;
         0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0] := by
  let a := (6-2*c)/(4*u*v) - c*(3*c-1)/(4*u^2) - c*(3*c-1)/(4*v^2)
  let b := (3-c)/(4*u*v) - c*(3*c-1)/(4*u^2)
  let d := -(5+c)/(4*u*v) + c*(5*c+1)/(4*u^2)
  let e := 2/(u*v) - c*(5*c+1)/(4*u^2) - c*(3*c-1)/(4*v^2)
  let p := (3*c-1)/(4*u*v) + c*(c-3)/(4*v^2)
  let q := -(5*c+1)/(4*u*v) + c*(c+5)/(4*v^2)
  let J : Matrix (Fin 6) (Fin 6) ℝ :=
    !![a,b,d,p,q,0; b,a,d,p,0,q; -b,-b,e,0,p,p;
         0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0]
  have hJ (z : Fin 6 → ℝ) : offVec (entryDerivative (FPC.W c) (delta z)) = Matrix.mulVec J z := by
    ext i
    fin_cases i <;>
      simp only [offVec, entryDerivative, hfix, hlen] <;>
      norm_num [FPC.W, delta, H, onesMat, J,
        a, b, d, e, p, q, Matrix.mul_apply, Matrix.vecMul, Matrix.mulVec,
        dotProduct, Matrix.cons_val, Fin.sum_univ_succ] <;>
      field_simp [hu, hv] <;> ring
  change jacobian (FPC.W c) = J
  ext i j
  simpa [jacobian, Matrix.mulVec_single_one] using congrFun (hJ (Pi.single j 1)) i

lemma b_fixed_data :
    pearson (FPC.W FPC.cStar) = FPC.W FPC.cStar ∧
    (∀ i, 0 < rowLen (FPC.W FPC.cStar) i) ∧
    FPC.W FPC.cStar * H 4 * FPC.W FPC.cStar =
      D (FPC.W FPC.cStar) * FPC.W FPC.cStar * D (FPC.W FPC.cStar) := by
  have hf := (FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) b_root_exists).2
    (FPC.W FPC.cStar) ⟨Equiv.refl _, rfl⟩
  refine ⟨?_, hf.2.2.1, hf.1.2⟩
  ext i j
  unfold pearson
  rw [hf.1.2]
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hi := (hf.2.2.1 i).ne'
  have hj := (hf.2.2.1 j).ne'
  field_simp

lemma b_lengths (c : ℝ) : rowLen (FPC.W c) =
    ![Real.sqrt ((11 * c ^ 2 - 2 * c + 3) / 4),
      Real.sqrt ((3 * c ^ 2 - 2 * c + 11) / 4),
      Real.sqrt ((3 * c ^ 2 - 2 * c + 11) / 4),
      Real.sqrt ((3 * c ^ 2 - 2 * c + 11) / 4)] := by
  ext i
  fin_cases i <;> simp [rowLen, b_rowlenSq]

lemma b_cross (c : ℝ) : (FPC.W c * H 4 * FPC.W c) 0 1 =
    (14 * c - 1 - c ^ 2) / 4 := by
  norm_num [FPC.W, H, onesMat, Matrix.mul_apply,
    Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.cons_val, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
lemma b_scalar_factors (c : ℝ)
    (ha : 11*c^2-2*c+3 ≠ 0) (hb : 3*c^2-2*c+11 ≠ 0)
    (hd : 14*c-1-c^2 ≠ 0)
    (hr : 33*c^4-28*c^3+166*c^2-28*c+1 = 0) :
    let a := (6-2*c)*c/(14*c-1-c^2) - c*(3*c-1)/(11*c^2-2*c+3) - c*(3*c-1)/(3*c^2-2*c+11)
    let b := (3-c)*c/(14*c-1-c^2) - c*(3*c-1)/(11*c^2-2*c+3)
    let d := -(5+c)*c/(14*c-1-c^2) + c*(5*c+1)/(11*c^2-2*c+3)
    let e := 8*c/(14*c-1-c^2) - c*(5*c+1)/(11*c^2-2*c+3) - c*(3*c-1)/(3*c^2-2*c+11)
    let η := c*(11*c^2-2*c+3)/(14*c-1-c^2)
    let L := 2*c*(7*c^2-2*c+7)/(14*c-1-c^2)
    a-b = η ∧ a+b+e = η+L ∧ (a+b)*e+2*b*d = η*L := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    calc
      _ = -c*(33*c^4-28*c^3+166*c^2-28*c+1) /
          ((14*c-1-c^2)*(3*c^2-2*c+11)) := by field_simp (discharger := ring_nf at *; assumption); ring
      _ = 0 := by rw [hr]; simp
  · apply sub_eq_zero.mp
    calc
      _ = -c*(25*c^2-6*c+17)*(33*c^4-28*c^3+166*c^2-28*c+1) /
          ((14*c-1-c^2)*(3*c^2-2*c+11)*(11*c^2-2*c+3)) := by
            field_simp (discharger := ring_nf at *; assumption); ring
      _ = 0 := by rw [hr]; simp
  · apply sub_eq_zero.mp
    calc
      _ = -2*c^2*(7*c^2-2*c+7)*(33*c^4-28*c^3+102*c^2-28*c+65)*
          (33*c^4-28*c^3+166*c^2-28*c+1) /
          ((14*c-1-c^2)^2*(3*c^2-2*c+11)^2*(11*c^2-2*c+3)) := by
            field_simp (discharger := ring_nf at *; assumption); ring
      _ = 0 := by rw [hr]; simp

lemma b_polynomial_factors (a b d e η L : ℝ)
    (h₁ : a-b = η) (h₂ : a+b+e = η+L) (h₃ : (a+b)*e+2*b*d = η*L) :
    X^3 * (X-C (a-b)) * ((X-C (a+b))*(X-C e)+C (2*b*d)) =
      (X^3 * (X-C η)^2 * (X-C L) : Polynomial ℝ) := by
  have hq : (X-C (a+b))*(X-C e)+C (2*b*d) =
      (X-C η)*(X-C L) := by
    calc
      _ = X^2-C (a+b+e)*X+C ((a+b)*e+2*b*d) := by
        simp only [map_add, map_mul]; ring
      _ = (X-C η)*(X-C L) := by
        rw [h₂, h₃]
        simp only [map_add, map_mul]
        ring
  rw [h₁, hq]
  ring

set_option maxHeartbeats 2000000 in
lemma b_spectrum :
    (jacobian (FPC.W FPC.cStar)).charpoly =
      X^3 * (X-C (Real.sqrt ((11*FPC.cStar^2-2*FPC.cStar+3) /
        (3*FPC.cStar^2-2*FPC.cStar+11))))^2 *
      (X-C (2*FPC.cStar*(7*FPC.cStar^2-2*FPC.cStar+7) /
        (14*FPC.cStar-1-FPC.cStar^2))) := by
  let c := FPC.cStar
  let A := 11*c^2-2*c+3
  let B := 3*c^2-2*c+11
  let D₀ := 14*c-1-c^2
  let u := Real.sqrt (A/4)
  let v := Real.sqrt (B/4)
  have hc : 121/1000 < c ∧ c < 122/1000 := b_root_bounds.1
  have hcpos : 0 < c := by linarith [hc.1]
  have hA : 0 < A := by dsimp [A]; nlinarith [sq_nonneg c]
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg c]
  have hc2 : c^2 < (122/1000:ℝ)^2 := by nlinarith [hc.2]
  have hD : 0 < D₀ := by dsimp [D₀]; nlinarith [hc.1]
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hu2 : 4*u^2 = A := by
    dsimp [u]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hv2 : 4*v^2 = B := by
    dsimp [v]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hlen : rowLen (FPC.W c) = ![u,v,v,v] := b_lengths c
  have hprod : 4*u*v*c = D₀ := by
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) b_fixed_data.2.2
    rw [b_cross] at hh
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
    change D₀/4 = rowLen (FPC.W c) 0 * c * rowLen (FPC.W c) 1 at hh
    rw [hlen] at hh
    norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one] at hh
    nlinarith only [hh]
  have hdiv (t : ℝ) : t/(4*u*v) = t*c/D₀ := by
    apply (div_eq_div_iff (by positivity : 4*u*v ≠ 0) hD.ne').mpr
    rw [← hprod]
    ring
  have hdiv2 : 2/(u*v) = 8*c/D₀ := by
    apply (div_eq_div_iff (mul_ne_zero hu.ne' hv.ne') hD.ne').mpr
    rw [← hprod]
    ring
  have hη : Real.sqrt (A/B) = c*A/D₀ := by
    have hs : Real.sqrt (A/B) = u/v := by
      have hu2' : u^2 = A/4 := by linarith only [hu2]
      have hv2' : v^2 = B/4 := by linarith only [hv2]
      have hs2 : (u/v)^2 = A/B := by
        rw [div_pow, hu2', hv2']
        field_simp
      rw [← hs2, Real.sqrt_sq (le_of_lt (div_pos hu hv))]
    rw [hs]
    apply (div_eq_div_iff hv.ne' hD.ne').mpr
    rw [← hprod, ← hu2]
    ring
  rw [b_jacobian_generic c u v hu.ne' hv.ne' hlen b_fixed_data.1]
  simp only [hu2, hv2, hdiv, hdiv2]
  rw [b_charpoly_generic]
  have hf := b_scalar_factors c hA.ne' hB.ne' hD.ne' b_root_bounds.2
  dsimp only at hf
  change _ = X^3*(X-C (Real.sqrt (A/B)))^2*(X-C (2*c*(7*c^2-2*c+7)/D₀))
  rw [hη]
  exact b_polynomial_factors _ _ _ _ _ _ hf.1 hf.2.1 hf.2.2


set_option maxRecDepth 4000

noncomputable def curveModel (u v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, u + v, (-1 + 3*u + w)/2, (-1 + 3*u - w)/2;
     u + v, 1, (-1 + 3*u - w)/2, (-1 + 3*u + w)/2;
     (-1 + 3*u + w)/2, (-1 + 3*u - w)/2, 1, u - v;
     (-1 + 3*u - w)/2, (-1 + 3*u + w)/2, u - v, 1]

set_option maxHeartbeats 1200000 in
lemma curveModel_scatter (u v w : ℝ) (hv : v^2 = 8*u*(1-u))
    (hw : w^2 = (1-u)*(1-9*u)) :
    curveModel u v w * H 4 * curveModel u v w =
      (2-2*u) • curveModel u v w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [curveModel, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val, Matrix.vecMul, Matrix.mulVec, dotProduct] <;>
    ring_nf <;> simp only [hv, hw] <;> ring

noncomputable def curveBlockFour (u v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-12*u*v-16*u-12*v^2-4*v+16,
      -8*u^2-4*u*v-8*u*w+16*u+4*v^2-8*v*w+4*v-8*w-8,
      -8*u^2-4*u*v+8*u*w+16*u+4*v^2+8*v*w+4*v+8*w-8, 0;
      -9*u*v+4*u-3*v*w+5*v-4*w-4,
      -12*u^2-16*u*w-4*w^2+8*w+12,
      -12*u^2+8*u*w+16*u+4*w^2-4,
      9*u*v+4*u+3*v*w-5*v-4*w-4;
      -9*u*v+4*u+3*v*w+5*v+4*w-4,
      -12*u^2-8*u*w+16*u+4*w^2-4,
      -12*u^2+16*u*w-4*w^2-8*w+12,
      9*u*v+4*u-3*v*w-5*v+4*w-4;
      0, -8*u^2+4*u*v-8*u*w+16*u+4*v^2+8*v*w-4*v-8*w-8,
      -8*u^2+4*u*v+8*u*w+16*u+4*v^2-8*v*w-4*v+8*w-8,
      12*u*v-16*u-12*v^2+4*v+16]

noncomputable def curveBlockTwo (u v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-12*u^2-16*u*w-4*w^2+8*w+12, 2*v*(3*u+w-7);
     2*v*(3*u-w-7), -12*u^2+16*u*w-4*w^2-8*w+12]

set_option maxHeartbeats 2000000 in
lemma curveBlockFour_eval (u v w x : ℝ) (hv : v^2 = 8*u*(1-u))
    (hw : w^2 = (1-u)*(1-9*u)) :
    (curveBlockFour u v w).charpoly.eval x =
      x^2*(x-16*(1-u))*(x-16*(1-u)*(2-6*u)) := by
  rw [Matrix.eval_charpoly]
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal, curveBlockFour, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Fin.succAbove]
  linear_combination
    8*(16*u+x-16)*(-108*u^2*x+128*u^2+152*u*x-256*u+18*v^2*x-128*v^2+
      12*w^2*x-128*w^2+3*x^2-76*x+128)*hv +
    8*x*(16*u+x-16)*(-96*u^2+112*u+x-48)*hw

set_option maxHeartbeats 2000000 in
lemma curveBlockTwo_eval (u v w x : ℝ) (hv : v^2 = 8*u*(1-u))
    (hw : w^2 = (1-u)*(1-9*u)) :
    (curveBlockTwo u v w).charpoly.eval x =
      x*(x-16*(1-u)*(1+6*u)) := by
  rw [Matrix.eval_charpoly]
  norm_num [Matrix.det_fin_two, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal, curveBlockTwo, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
  linear_combination
    -4*(3*u-w-7)*(3*u+w-7)*hv + 8*(-6*u^2+16*u+2*w^2+x-18)*hw


noncomputable def curveRaw (u v w : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => 8 * offVec (fun a b =>
    let M := delta (Pi.single j 1) * H 4 * curveModel u v w +
      curveModel u v w * H 4 * delta (Pi.single j 1)
    M a b - curveModel u v w a b / 2 * (M a a + M b b)) i

lemma curveModel_rowLen (u v w : ℝ) (_hu : u < 1)
    (hv : v^2 = 8*u*(1-u)) (hw : w^2 = (1-u)*(1-9*u)) (i : Fin 4) :
    rowLen (curveModel u v w) i = Real.sqrt (2-2*u) := by
  unfold rowLen rowLenSq
  rw [curveModel_scatter u v w hv hw]
  fin_cases i <;> simp [curveModel]

lemma curveModel_pearson (u v w : ℝ) (hu : u < 1)
    (hv : v^2 = 8*u*(1-u)) (hw : w^2 = (1-u)*(1-9*u)) :
    pearson (curveModel u v w) = curveModel u v w := by
  have hp : 0 < 2-2*u := by linarith
  ext i j
  simp only [pearson, Matrix.mul_diagonal, Matrix.diagonal_mul,
    curveModel_rowLen u v w hu hv hw, curveModel_scatter u v w hv hw,
    Matrix.smul_apply, smul_eq_mul]
  have hs := Real.sq_sqrt hp.le
  calc
    _ = (Real.sqrt (2-2*u) * Real.sqrt (2-2*u))⁻¹ *
      ((2-2*u) * curveModel u v w i j) := by ring
    _ = _ := by rw [← pow_two, hs]; simp [hp.ne']

set_option maxHeartbeats 2000000 in
lemma curveModel_jacobian (u v w : ℝ) (hu : u < 1)
    (hv : v^2 = 8*u*(1-u)) (hw : w^2 = (1-u)*(1-9*u)) :
    jacobian (curveModel u v w) = (16*(1-u))⁻¹ • curveRaw u v w := by
  have hp : 0 < 2-2*u := by linarith
  have hq : 16*(1-u) ≠ 0 := by positivity
  have hs := Real.sq_sqrt hp.le
  have he (j : Fin 6) : entryDerivative (curveModel u v w) (delta (Pi.single j 1)) =
      fun a b => (16*(1-u))⁻¹ * (8 *
        ((delta (Pi.single j 1) * H 4 * curveModel u v w +
          curveModel u v w * H 4 * delta (Pi.single j 1)) a b -
        curveModel u v w a b / 2 *
          ((delta (Pi.single j 1) * H 4 * curveModel u v w +
            curveModel u v w * H 4 * delta (Pi.single j 1)) a a +
          (delta (Pi.single j 1) * H 4 * curveModel u v w +
            curveModel u v w * H 4 * delta (Pi.single j 1)) b b))) := by
    ext a b
    simp only [entryDerivative, curveModel_rowLen u v w hu hv hw,
      curveModel_pearson u v w hu hv hw, ← pow_two, hs]
    field_simp [hp.ne', hq]
    ring
  ext i j
  change offVec (entryDerivative (curveModel u v w) (delta (Pi.single j 1))) i = _
  rw [he]
  fin_cases i <;> rfl


noncomputable def curveRawMatrix (u v w : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-12*u*v - 16*u - 12*v^2 - 4*v + 16, -4*u^2 - 2*u*v - 4*u*w + 8*u + 2*v^2 - 4*v*w + 2*v - 4*w - 4, -4*u^2 - 2*u*v + 4*u*w + 8*u + 2*v^2 + 4*v*w + 2*v + 4*w - 4, -4*u^2 - 2*u*v + 4*u*w + 8*u + 2*v^2 + 4*v*w + 2*v + 4*w - 4, -4*u^2 - 2*u*v - 4*u*w + 8*u + 2*v^2 - 4*v*w + 2*v - 4*w - 4, 0;
    -9*u*v + 4*u - 3*v*w + 5*v - 4*w - 4, -12*u^2 - 16*u*w - 4*w^2 + 8*w + 12, -6*u^2 + 3*u*v + 4*u*w + 8*u + v*w - 7*v + 2*w^2 - 2, -6*u^2 - 3*u*v + 4*u*w + 8*u - v*w + 7*v + 2*w^2 - 2, 0, 9*u*v + 4*u + 3*v*w - 5*v - 4*w - 4;
    -9*u*v + 4*u + 3*v*w + 5*v + 4*w - 4, -6*u^2 + 3*u*v - 4*u*w + 8*u - v*w - 7*v + 2*w^2 - 2, -12*u^2 + 16*u*w - 4*w^2 - 8*w + 12, 0, -6*u^2 - 3*u*v - 4*u*w + 8*u + v*w + 7*v + 2*w^2 - 2, 9*u*v + 4*u - 3*v*w - 5*v + 4*w - 4;
    -9*u*v + 4*u + 3*v*w + 5*v + 4*w - 4, -6*u^2 - 3*u*v - 4*u*w + 8*u + v*w + 7*v + 2*w^2 - 2, 0, -12*u^2 + 16*u*w - 4*w^2 - 8*w + 12, -6*u^2 + 3*u*v - 4*u*w + 8*u - v*w - 7*v + 2*w^2 - 2, 9*u*v + 4*u - 3*v*w - 5*v + 4*w - 4;
    -9*u*v + 4*u - 3*v*w + 5*v - 4*w - 4, 0, -6*u^2 - 3*u*v + 4*u*w + 8*u - v*w + 7*v + 2*w^2 - 2, -6*u^2 + 3*u*v + 4*u*w + 8*u + v*w - 7*v + 2*w^2 - 2, -12*u^2 - 16*u*w - 4*w^2 + 8*w + 12, 9*u*v + 4*u + 3*v*w - 5*v - 4*w - 4;
    0, -4*u^2 + 2*u*v - 4*u*w + 8*u + 2*v^2 + 4*v*w - 2*v - 4*w - 4, -4*u^2 + 2*u*v + 4*u*w + 8*u + 2*v^2 - 4*v*w - 2*v + 4*w - 4, -4*u^2 + 2*u*v + 4*u*w + 8*u + 2*v^2 - 4*v*w - 2*v + 4*w - 4, -4*u^2 + 2*u*v - 4*u*w + 8*u + 2*v^2 + 4*v*w - 2*v - 4*w - 4, 12*u*v - 16*u - 12*v^2 + 4*v + 16]

set_option maxHeartbeats 4000000 in
lemma curveRaw_action (u v w : ℝ) (z : Fin 6 → ℝ) :
    (8 : ℝ) • offVec (fun a b =>
      let M := delta z * H 4 * curveModel u v w + curveModel u v w * H 4 * delta z
      M a b - curveModel u v w a b / 2 * (M a a + M b b)) =
      curveRawMatrix u v w *ᵥ z := by
  ext i
  fin_cases i <;>
    norm_num [curveRawMatrix, curveModel, delta, offVec, H, onesMat,
      Matrix.mul_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.cons_val] <;> ring

lemma curveRaw_eq (u v w : ℝ) : curveRaw u v w = curveRawMatrix u v w := by
  ext i j
  have h := congrFun (curveRaw_action u v w (Pi.single j 1)) i
  simpa only [curveRaw, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
    using h

noncomputable def curveBasis : Matrix (Fin 6) (Fin 4 ⊕ Fin 2) ℝ :=
  fun i j => Sum.elim
    (fun k => (!![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,1,0; 0,1,0,0; 0,0,0,1] :
      Matrix (Fin 6) (Fin 4) ℝ) i k)
    (fun k => (!![0,0; 1,0; 0,1; 0,-1; -1,0; 0,0] :
      Matrix (Fin 6) (Fin 2) ℝ) i k) j

noncomputable def curveBasisInv : Matrix (Fin 4 ⊕ Fin 2) (Fin 6) ℝ :=
  fun i j => Sum.elim
    (fun k => (!![1,0,0,0,0,0; 0,1/2,0,0,1/2,0; 0,0,1/2,1/2,0,0;
      0,0,0,0,0,1] : Matrix (Fin 4) (Fin 6) ℝ) k j)
    (fun k => (!![0,1/2,0,0,-1/2,0; 0,0,1/2,-1/2,0,0] :
      Matrix (Fin 2) (Fin 6) ℝ) k j) i

lemma curveBasis_right_inv : curveBasis * curveBasisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [curveBasis, curveBasisInv, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.cons_val, Matrix.one_apply]

set_option maxHeartbeats 4000000 in
lemma curveRaw_blocks (u v w : ℝ) :
    curveBasisInv * curveRaw u v w * curveBasis =
      Matrix.fromBlocks (curveBlockFour u v w) 0 0 (curveBlockTwo u v w) := by
  rw [curveRaw_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [curveBasis, curveBasisInv, curveRawMatrix, curveBlockFour,
      curveBlockTwo, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val,
      Matrix.fromBlocks] <;> ring


lemma curve_eval_scaled {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d x : ℝ) (hd : d ≠ 0) :
    (d⁻¹ • A).charpoly.eval x = d⁻¹^n * A.charpoly.eval (d*x) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have h : Matrix.scalar (Fin n) x - d⁻¹ • A =
      d⁻¹ • (Matrix.scalar (Fin n) (d*x) - A) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.scalar_apply, Matrix.diagonal, hij, hd, mul_sub]
  rw [h, Matrix.det_smul]
  simp

lemma curveModel_charpoly (u v w : ℝ) (hu : u < 1)
    (hv : v^2 = 8*u*(1-u)) (hw : w^2 = (1-u)*(1-9*u)) :
    (jacobian (curveModel u v w)).charpoly =
      Polynomial.X^3 * (Polynomial.X-Polynomial.C 1) *
      (Polynomial.X-Polynomial.C (1+6*u)) *
      (Polynomial.X-Polynomial.C (2-6*u)) := by
  let d := 16*(1-u)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hc : (jacobian (curveModel u v w)).charpoly =
      (curveBasisInv * jacobian (curveModel u v w) * curveBasis).charpoly := by
    have h := Matrix.charpoly_mul_comm_of_le curveBasis
      (curveBasisInv * jacobian (curveModel u v w)) (by simp)
    rw [← Matrix.mul_assoc, curveBasis_right_inv, Matrix.one_mul] at h
    simpa using h
  rw [hc, curveModel_jacobian u v w hu hv hw, Matrix.mul_smul, Matrix.smul_mul,
    curveRaw_blocks]
  have hb : d⁻¹ • Matrix.fromBlocks (curveBlockFour u v w) 0 0 (curveBlockTwo u v w) =
      Matrix.fromBlocks (d⁻¹ • curveBlockFour u v w) 0 0 (d⁻¹ • curveBlockTwo u v w) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]
  change (d⁻¹ • Matrix.fromBlocks (curveBlockFour u v w) 0 0
    (curveBlockTwo u v w)).charpoly = _
  rw [hb, Matrix.charpoly_fromBlocks_zero₁₂]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, curve_eval_scaled _ d x hd]
  rw [curveBlockFour_eval u v w (d*x) hv hw, curveBlockTwo_eval u v w (d*x) hv hw]
  dsimp [d]
  field_simp [show 1-u ≠ 0 by linarith]

lemma curveC_model (t : ℝ) :
    curveC t = curveModel (t^2) (4*t*Real.sqrt ((1-t^2)/2))
      (Real.sqrt ((1-t^2)*(1-9*t^2))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [curveC, curveModel] <;> ring

lemma curveC_charpoly (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1/3) :
    (jacobian (curveC t)).charpoly =
      Polynomial.X^3 * (Polynomial.X-Polynomial.C 1) *
      (Polynomial.X-Polynomial.C 1-Polynomial.C (6*t^2)) *
      (Polynomial.X-Polynomial.C 2+Polynomial.C (6*t^2)) := by
  have hu : t^2 < 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have h9 : 0 ≤ 1-9*t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hs := Real.sq_sqrt (show 0 ≤ (1-t^2)/2 by positivity)
  have hv : (4*t*Real.sqrt ((1-t^2)/2))^2 = 8*(t^2)*(1-t^2) := by
    calc
      _ = 16*t^2*(Real.sqrt ((1-t^2)/2))^2 := by ring
      _ = _ := by rw [hs]; ring
  have hw := Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ 1-t^2) h9)
  rw [curveC_model, curveModel_charpoly _ _ _ hu hv hw]
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
  ring

theorem solution :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → ℝ),
  IsOpen GC4.coordDomain ∧
  DifferentiableOn ℝ GC4.coordMap GC4.coordDomain ∧
  ((NaturalDomain N ∧ pearson N = N) → GC4.corrOfVec v = N →
    (N ∈ GC4.SignFixed →
      LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
        Polynomial.X ^ 6) ∧
    (N ∈ FPC.Orb FPC.Q →
      LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
        Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
          (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
          (Polynomial.X - Polynomial.C (3 / Real.sqrt 2))) ∧
    (N ∈ FPC.Orb (FPC.W FPC.cStar) →
      LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
        Polynomial.X ^ 3 *
          (Polynomial.X - Polynomial.C (Real.sqrt
            ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
              (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)))) ^ 2 *
          (Polynomial.X - Polynomial.C
            (2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
              (14 * FPC.cStar - 1 - FPC.cStar ^ 2))) ∧
      0 < Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
        (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) ∧
      Real.sqrt ((11 * FPC.cStar ^ 2 - 2 * FPC.cStar + 3) /
        (3 * FPC.cStar ^ 2 - 2 * FPC.cStar + 11)) < 1 ∧
      1 < 2 * FPC.cStar * (7 * FPC.cStar ^ 2 - 2 * FPC.cStar + 7) /
        (14 * FPC.cStar - 1 - FPC.cStar ^ 2)) ∧
    (N ∈ FPC.Orb FPC.V →
      LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
        Polynomial.X * (Polynomial.X - Polynomial.C (1 / Real.sqrt 3)) ^ 2 *
          (Polynomial.X - Polynomial.C (4 / Real.sqrt 3)) ^ 2 *
          (Polynomial.X - Polynomial.C 2)) ∧
    (N ∈ FPC.Orb FPC.U →
      LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
        Polynomial.X * (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
          (Polynomial.X - Polynomial.C (3 / 2)) ^ 2 *
          (Polynomial.X - Polynomial.C (3 / Real.sqrt 2)) ^ 2) ∧
    (N = FPC.T →
      LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
        Polynomial.X * (Polynomial.X - Polynomial.C (4 / 3)) ^ 3 *
          (Polynomial.X - Polynomial.C 2) ^ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → N ∈ FPC.Orb (GC4.curveC t) →
      LinearMap.charpoly (fderiv ℝ GC4.coordMap v).toLinearMap =
        Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C 1) *
          (Polynomial.X - Polynomial.C 1 - Polynomial.C (6 * t ^ 2)) *
          (Polynomial.X - Polynomial.C 2 + Polynomial.C (6 * t ^ 2)))) := by
  intro N v
  refine ⟨coordinate_domain_open, coordinate_map_differentiable, ?_⟩
  intro hN hvN
  have hv : v ∈ coordDomain := legal_coord v (by simpa only [hvN] using hN.1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, hs, _, _, hNs⟩
    rw [sign_fderiv v hv s hs (hvN.trans hNs)]
    simp
  · intro hA
    exact (charpoly_reduce_legal_orbit N v hN.1 hvN FPC.Q hA).trans
      charpoly_jacobian_A
  · intro hB
    exact ⟨(charpoly_reduce_legal_orbit N v hN.1 hvN (FPC.W FPC.cStar) hB).trans
      b_spectrum, b_eigen_bounds⟩
  · intro hP
    exact (charpoly_reduce_legal_orbit N v hN.1 hvN FPC.V hP).trans
      charpoly_jacobian_P
  · intro hQ
    exact (charpoly_reduce_legal_orbit N v hN.1 hvN FPC.U hQ).trans
      charpoly_jacobian_Q
  · intro hT
    rw [coord_charpoly v hv, hvN, hT, jacobian_T, charpoly_JT]
  · intro t ht hu hC
    rw [charpoly_reduce_legal_orbit N v hN.1 hvN (curveC t) hC]
    exact curveC_charpoly t ⟨ht, hu⟩

end FixedPoints.Proofs.GC4.spectra_at_fixed_points
