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
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.four_kernel_cases

lemma nonnegative_kernel_cases
    (R : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    (hdiag : ∀ i, R i i = 1) (hv : v ≠ 0)
    (hker : R *ᵥ v = 0) (hnonneg : ∀ i, 0 ≤ v i) :
    HasPositiveSupport v 2 ∨ HasPositiveSupport v 3 ∨
      ((∀ i, 0 < v i) ∧ HasPositiveSupport v 4) := by
  classical
  let S : Set (Fin 4) := {i | 0 < v i}
  have hpos : 0 < S.ncard := by
    apply (Set.ncard_pos (Set.toFinite S)).mpr
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, lt_of_le_of_ne (hnonneg i) (Ne.symm hi)⟩
  have hneone : S.ncard ≠ 1 := by
    intro hone
    obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hone
    have hvi : 0 < v i := by
      have hm : i ∈ S := by rw [hi]; exact Set.mem_singleton i
      exact hm
    have hzero : ∀ j, j ≠ i → v j = 0 := by
      intro j hji
      apply le_antisymm _ (hnonneg j)
      apply le_of_not_gt
      intro hj
      have hm : j ∈ S := hj
      rw [hi, Set.mem_singleton_iff] at hm
      exact hji hm
    have hrow := congrFun hker i
    change (∑ j, R i j * v j) = 0 at hrow
    rw [Finset.sum_eq_single i] at hrow
    · have hz : v i = 0 := by simpa [hdiag i] using hrow
      exact (ne_of_gt hvi) hz
    · intro j _ hji
      simp [hzero j hji]
    · simp
  have hle : S.ncard ≤ 4 := by
    simpa using Set.ncard_le_card S
  have hcases : S.ncard = 2 ∨ S.ncard = 3 ∨ S.ncard = 4 := by omega
  rcases hcases with htwo | hthree | hfour
  · exact Or.inl ⟨hnonneg, htwo⟩
  · exact Or.inr (Or.inl ⟨hnonneg, hthree⟩)
  · have hfull : S = Set.univ :=
      (Set.eq_univ_iff_ncard S).mpr (by simpa using hfour)
    refine Or.inr (Or.inr ⟨?_, hnonneg, hfour⟩)
    intro i
    have hm : i ∈ S := by rw [hfull]; exact Set.mem_univ i
    exact hm

theorem solution :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
  R ∈ CFP.CorrelationMatrices 4 →
  R.rank = 3 →
  LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} →
  ∃ (σ : Equiv.Perm (Fin 4)) (ε : ℝ),
    (ε = 1 ∨ ε = -1) ∧
      (GC4.HasPositiveSupport (ε • (w ∘ σ)) 2 ∨
       GC4.HasPositiveSupport (ε • (w ∘ σ)) 3 ∨
       ((∃ i : Fin 4, 0 < (ε • (w ∘ σ)) i) ∧
        (∃ j : Fin 4, (ε • (w ∘ σ)) j < 0)) ∨
       ((∀ i : Fin 4, 0 < (ε • (w ∘ σ)) i) ∧
        GC4.HasPositiveSupport (ε • (w ∘ σ)) 4)) := by
  classical
  intro R w hR hrank hspan
  have hw : w ≠ 0 := by
    intro hzero
    have hbot : LinearMap.ker R.mulVecLin = ⊥ := by simpa [hzero] using hspan
    have hdim := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    rw [hbot] at hdim
    change R.rank + Module.finrank ℝ (⊥ : Submodule ℝ (Fin 4 → ℝ)) =
      Module.finrank ℝ (Fin 4 → ℝ) at hdim
    simp [hrank] at hdim
  have hker : R *ᵥ w = 0 := by
    have hm : w ∈ LinearMap.ker R.mulVecLin := by
      rw [hspan]
      exact Submodule.mem_span_singleton_self w
    exact LinearMap.mem_ker.mp hm
  have hdiag : ∀ i, R i i = 1 := hR.2
  by_cases hnonneg : ∀ i, 0 ≤ w i
  · refine ⟨Equiv.refl _, 1, Or.inl rfl, ?_⟩
    simp only [one_smul, Function.comp_def, Equiv.refl_apply]
    rcases nonnegative_kernel_cases R w hdiag hw hker hnonneg with htwo | hthree | hfour
    · exact Or.inl htwo
    · exact Or.inr (Or.inl hthree)
    · exact Or.inr (Or.inr (Or.inr hfour))
  · by_cases hpositive : ∃ i, 0 < w i
    · have hnegative : ∃ j, w j < 0 := by simpa only [not_forall, not_le] using hnonneg
      refine ⟨Equiv.refl _, 1, Or.inl rfl, ?_⟩
      simp only [one_smul, Function.comp_def, Equiv.refl_apply]
      exact Or.inr (Or.inr (Or.inl ⟨hpositive, hnegative⟩))
    · have hneg_nonneg : ∀ i, 0 ≤ (-w) i := by
        intro i
        have hi : ¬ 0 < w i := fun hi => hpositive ⟨i, hi⟩
        exact neg_nonneg.mpr (le_of_not_gt hi)
      have hneg_ne : -w ≠ 0 := neg_ne_zero.mpr hw
      have hneg_ker : R *ᵥ (-w) = 0 := by rw [Matrix.mulVec_neg, hker, neg_zero]
      refine ⟨Equiv.refl _, -1, Or.inr rfl, ?_⟩
      simp only [neg_one_smul, Function.comp_def, Equiv.refl_apply]
      rcases nonnegative_kernel_cases R (-w) hdiag hneg_ne hneg_ker hneg_nonneg with
        htwo | hthree | hfour
      · exact Or.inl htwo
      · exact Or.inr (Or.inl hthree)
      · exact Or.inr (Or.inr (Or.inr hfour))

end FixedPoints.Proofs.GC4.four_kernel_cases
