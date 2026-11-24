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
import FixedPoints.Cards.GC4.vanishing_mu_nonnegative_kernel_vectors
import FixedPoints.Cards.GC4.mu_tends_zero_along_orbits
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.GC4.k4_compact_invariant
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.cluster_points_have_nonnegative_kernel_relation

open Matrix
open scoped MatrixOrder

lemma quad_le_aux (A B : Matrix (Fin 4) (Fin 4) ℝ) (α : Fin 4 → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hs : ∑ i, α i = 1) (δ : ℝ) (hAB : ∀ i j, A i j ≤ B i j + δ) :
    α ⬝ᵥ A *ᵥ α ≤ α ⬝ᵥ B *ᵥ α + δ := by
  calc α ⬝ᵥ A *ᵥ α = ∑ i, α i * ∑ j, A i j * α j := by
        simp [dotProduct, mulVec]
    _ ≤ ∑ i, α i * ∑ j, (B i j + δ) * α j := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hα i)
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hAB i j) (hα j)
    _ = ∑ i, α i * ∑ j, B i j * α j + δ * (∑ i, α i) * (∑ j, α j) := by
        simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = α ⬝ᵥ B *ᵥ α + δ := by
        rw [hs]
        simp [dotProduct, mulVec]

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : GC4.IsLegalOrbit R)
  (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ GC4.clusterSet R),
  GC4.HasNonnegKernelRelation L := by
  intro R hR L hL
  have hLN : ∀ N : ℕ, L ∈ closure (R '' Set.Ici N) := Set.mem_iInter.mp hL
  -- L is a correlation matrix
  have hK4 : L ∈ K4 := by
    have hsub : R '' Set.Ici 1 ⊆ K4 := by
      rintro M ⟨k, hk, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
      rw [hR.2 j]
      exact f_takes_values_k4 _ (hR.1 j)
    exact (closure_minimal hsub (k4_compact_invariant L).1.isClosed) (hLN 1)
  have hcorr : L ∈ CFP.CorrelationMatrices 4 := hK4.1
  obtain ⟨hpsd, hdiag⟩ := hcorr
  -- Gram vectors
  obtain ⟨Y, hY⟩ : ∃ B : Matrix (Fin 4) (Fin 4) ℝ, L = B * Bᵀ := by
    refine ⟨CFC.sqrt L, ?_⟩
    have h1 : IsSelfAdjoint (CFC.sqrt L) := (CFC.sqrt_nonneg L).isSelfAdjoint
    have h2 : (CFC.sqrt L)ᵀ = CFC.sqrt L := by
      have := h1.star_eq
      simpa [star_eq_conjTranspose] using this
    rw [h2, CFC.sqrt_mul_sqrt_self L hpsd.nonneg]
  have hGram : AreGramVectors L Y := by
    refine ⟨hY, fun i => ?_⟩
    have := hdiag i
    rw [hY] at this
    simpa [Matrix.mul_apply, sq] using this
  -- mu L = 0
  have hsmall : ∀ ε > 0, ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
      α ⬝ᵥ L *ᵥ α < ε := by
    intro ε hε
    have hδ : 0 < ε / 2 := by linarith
    have ht := mu_tends_zero_along_orbits R hR
    have hev := (tendsto_order.1 ht).2 (Real.sqrt (ε / 2)) (Real.sqrt_pos.2 hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    set U : Set (Matrix (Fin 4) (Fin 4) ℝ) := {M | ∀ i j, |M i j - L i j| < ε / 2} with hU
    have hUo : IsOpen U := by
      simp only [hU, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt (by fun_prop) continuous_const
    have hLU : L ∈ U := fun i j => by simp [hδ]
    obtain ⟨M, hMU, k, hk, rfl⟩ := mem_closure_iff.1 (hLN N) U hUo hLU
    have hmu := hN k hk
    have hinf : sInf {t | ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
        t = α ⬝ᵥ R k *ᵥ α} < ε / 2 := by
      by_contra hcon
      have := Real.sqrt_le_sqrt (not_lt.1 hcon)
      unfold mu at hmu
      linarith
    have hne : {t | ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
        t = α ⬝ᵥ R k *ᵥ α}.Nonempty :=
      ⟨_, fun _ => 1 / 4, fun _ => by norm_num, by norm_num, rfl⟩
    obtain ⟨t, ⟨α, hα0, hα1, rfl⟩, htlt⟩ := exists_lt_of_csInf_lt hne hinf
    refine ⟨α, hα0, hα1, ?_⟩
    have hle := quad_le_aux L (R k) α hα0 hα1 (ε / 2) (fun i j => by
      have := (abs_lt.1 (hMU i j)).1
      linarith)
    linarith
  have hmu0 : mu L = 0 := by
    unfold mu
    rw [Real.sqrt_eq_zero']
    by_cases hb : BddBelow {t | ∃ α : Fin 4 → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
        t = α ⬝ᵥ L *ᵥ α}
    · apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨α, hα0, hα1, hlt⟩ := hsmall ε hε
      have := csInf_le hb ⟨α, hα0, hα1, rfl⟩
      linarith
    · rw [Real.sInf_of_not_bddBelow hb]
  exact (vanishing_mu_nonnegative_kernel_vectors 4 L Y ⟨hpsd, hdiag⟩ hGram).2.mp hmu0

end FixedPoints.Proofs.GC4.cluster_points_have_nonnegative_kernel_relation
