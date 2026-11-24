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
import FixedPoints.Cards.GC4.kernel_support_two_gives_antipodal_pair
import FixedPoints.Helpers.Dim.FixedLe
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.matrix_form_antipodal_pair

lemma kernel_permuted (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w})
    (σ : Equiv.Perm (Fin 4)) :
    LinearMap.ker (R.submatrix σ σ).mulVecLin =
      Submodule.span ℝ {w ∘ σ} := by
  have hw : R *ᵥ w = 0 := by
    change w ∈ LinearMap.ker R.mulVecLin
    rw [hker]
    exact Submodule.mem_span_singleton_self w
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hz : R *ᵥ (x ∘ σ.symm) = 0 := by
      rw [Matrix.submatrix_mulVec_equiv] at hx
      funext i
      simpa using congrFun hx (σ.symm i)
    have hm : x ∘ σ.symm ∈ Submodule.span ℝ {w} := by
      rw [← hker]
      exact hz
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    refine ⟨a, ?_⟩
    funext i
    simpa using congrFun ha (σ i)
  · rintro ⟨a, rfl⟩
    rw [Matrix.mulVec_smul, Matrix.submatrix_mulVec_equiv]
    have hc : (w ∘ σ) ∘ σ.symm = w := by
      funext i
      simp
    rw [hc, hw]
    simp

lemma form_of_pair (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : S ∈ CFP.CorrelationMatrices 4) (hrank : S.rank = 3)
    (v : Fin 4 → ℝ)
    (hker : LinearMap.ker S.mulVecLin = Submodule.span ℝ {v})
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hv2 : v 2 = 0) (hv3 : v 3 = 0) :
    S = GC4.antipodalForm (S 0 2) (S 0 3) (S 2 3) := by
  classical
  open scoped MatrixOrder in
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hS.1.nonneg
  have hYY : S = Y * Yᵀ := by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hY
  have hgram : GC4.AreGramVectors S Y := by
    refine ⟨hYY, ?_⟩
    intro i
    have hi := hS.2 i
    rw [hYY] at hi
    simpa [Matrix.mul_apply, pow_two] using hi
  have hv : S *ᵥ v = 0 := by
    change v ∈ LinearMap.ker S.mulVecLin
    rw [hker]
    exact Submodule.mem_span_singleton_self v
  have hpair := FixedPoints.GC4.kernel_support_two_gives_antipodal_pair
    4 S Y v hS hrank hgram hker hv0 hv1 hv2 hv3 hv
  have hY10 : Y 1 = -Y 0 := by
    simpa using (congrArg (fun z : Fin 4 → ℝ => -z) hpair).symm
  have hrow (j : Fin 4) : S 1 j = -S 0 j := by
    rw [hYY]
    change Y 1 ⬝ᵥ Y j = -(Y 0 ⬝ᵥ Y j)
    rw [hY10, neg_dotProduct]
  have hsym (i j : Fin 4) : S i j = S j i := by
    rw [hYY]
    change Y i ⬝ᵥ Y j = Y j ⬝ᵥ Y i
    exact dotProduct_comm _ _
  have h01 : S 0 1 = -1 := by
    rw [hsym 0 1, hrow, hS.2 0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GC4.antipodalForm, hS.2, h01, hrow,
      hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ)
  (hR : R ∈ CFP.CorrelationMatrices 4)
  (hrank : R.rank = 3)
  (hkernel : ∃ w : Fin 4 → ℝ,
    LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} ∧
    GC4.HasPositiveSupport w 2),
  ∃ a b c : ℝ, R ∈ FPC.Orb (GC4.antipodalForm a b c) := by
  classical
  intro R hR hrank hkernel
  obtain ⟨w, hker, hnonneg, hcard⟩ := hkernel
  obtain ⟨i, j, hij, hsupp⟩ := Set.ncard_eq_two.mp hcard
  have hpos (k : Fin 4) : 0 < w k ↔ k = i ∨ k = j := by
    change k ∈ {k | 0 < w k} ↔ _
    rw [hsupp]
    simp
  have hzero (k : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) : w k = 0 := by
    apply le_antisymm _ (hnonneg k)
    exact le_of_not_gt (by simp [hpos, hki, hkj])
  obtain ⟨σ, hσ0, hσ1⟩ :=
    FixedPoints.Helpers.Dim.AuxFixedLe.perm_first_two (n := 1) hij
  let S := R.submatrix σ σ
  have hS : S ∈ CFP.CorrelationMatrices 4 :=
    ⟨hR.1.submatrix σ, fun k => hR.2 (σ k)⟩
  have hSrank : S.rank = 3 := by
    rw [Matrix.rank_submatrix, hrank]
  have hv0 : 0 < (w ∘ σ) 0 := by
    simpa [Function.comp_def, hσ0] using (hpos i).mpr (Or.inl rfl)
  have hv1 : 0 < (w ∘ σ) 1 := by
    simpa [Function.comp_def, hσ1] using (hpos j).mpr (Or.inr rfl)
  have hv2 : (w ∘ σ) 2 = 0 := by
    apply hzero
    · rw [← hσ0]
      exact σ.injective.ne (by decide)
    · rw [← hσ1]
      exact σ.injective.ne (by decide)
  have hv3 : (w ∘ σ) 3 = 0 := by
    apply hzero
    · rw [← hσ0]
      exact σ.injective.ne (by decide)
    · rw [← hσ1]
      exact σ.injective.ne (by decide)
  have hform := form_of_pair S hS hSrank (w ∘ σ)
    (kernel_permuted R w hker σ) hv0 hv1 hv2 hv3
  refine ⟨S 0 2, S 0 3, S 2 3, σ.symm, ?_⟩
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
    M.submatrix σ.symm σ.symm) hform
  simpa [S] using h

end FixedPoints.Proofs.GC4.matrix_form_antipodal_pair
