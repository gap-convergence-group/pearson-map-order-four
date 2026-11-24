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
import FixedPoints.Cards.GC4.sign_basin_open
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.sign_trap_exists

lemma legal_shift (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (k : ℕ) :
    IsLegalOrbit (fun n => R (n + k)) := by
  refine ⟨fun n => hR.1 (n + k), fun n => ?_⟩
  simpa only [Nat.add_right_comm] using hR.2 (n + k)

lemma legal_tail_eq (R Q : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hQ : IsLegalOrbit Q) (k : ℕ)
    (h0 : Q 0 = R k) : Q = fun n => R (n + k) := by
  funext n
  induction n with
  | zero => simpa only [Nat.zero_add] using h0
  | succ n ih =>
    rw [hQ.2, ih]
    simpa only [Nat.succ_eq_add_one, Nat.add_right_comm] using (hR.2 (n + k)).symm

theorem solution :
    ∀ (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : S ∈ GC4.SignFixed),
  ∃ N : Set (Matrix (Fin 4) (Fin 4) ℝ), IsOpen N ∧ GC4.IsSignTrap S N := by
  intro S hS
  obtain ⟨hSnat, hSfixed, _⟩ :=
    (FixedPoints.GC4.other_fixed_points_rank_at_most_two S).2.2 hS
  obtain ⟨N, hNopen, hNbasin⟩ :=
    isOpen_induced_iff.mp (FixedPoints.GC4.sign_basin_open S hS)
  have hmem (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : NaturalDomain A) :
      A ∈ N ↔ ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ,
        IsLegalOrbit R → R 0 = A → Filter.Tendsto R Filter.atTop (nhds S) := by
    change (⟨A, hA⟩ : {A : Matrix (Fin 4) (Fin 4) ℝ // NaturalDomain A}) ∈
      Subtype.val ⁻¹' N ↔ _
    rw [hNbasin]
    rfl
  have hSN : S ∈ N := by
    apply (hmem S hSnat).2
    intro R hR hR0
    have hconst : R = fun _ => S := by
      funext n
      induction n with
      | zero => exact hR0
      | succ n ih => rw [hR.2, ih, hSfixed]
    rw [hconst]
    exact tendsto_const_nhds
  have hconv (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
      (hR : IsLegalOrbit R) (hentry : ∃ k, R k ∈ N) :
      Filter.Tendsto R Filter.atTop (nhds S) := by
    obtain ⟨k, hk⟩ := hentry
    apply (Filter.tendsto_add_atTop_iff_nat k).1
    exact (hmem (R k) (hR.1 k)).1 hk (fun n => R (n + k))
      (legal_shift R hR k) (by simp only [Nat.zero_add])
  refine ⟨N, hNopen, hS, ⟨N, hNopen, hSN, Set.inter_subset_left⟩, hconv, ?_⟩
  intro R hR k hk j _
  apply (hmem (R j) (hR.1 j)).2
  intro Q hQ hQ0
  rw [legal_tail_eq R Q hR hQ j hQ0]
  exact (Filter.tendsto_add_atTop_iff_nat j).2 (hconv R hR ⟨k, hk⟩)

end FixedPoints.Proofs.GC4.sign_trap_exists
