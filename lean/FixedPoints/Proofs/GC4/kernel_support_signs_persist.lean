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
import FixedPoints.Cards.GC4.kernel_transport
import FixedPoints.Cards.GC4.rank_transition
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.kernel_support_signs_persist

lemma pairing_ne_zero_of_rank_preserved
    (R : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (hR : NaturalDomain R) (hrank : R.rank = 3)
    (hnext : (pearson R).rank = 3)
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w}) :
    ones 4 ⬝ᵥ w ≠ 0 := by
  have hw : R *ᵥ w = 0 := by
    change w ∈ LinearMap.ker R.mulVecLin
    rw [hker]
    exact Submodule.subset_span (Set.mem_singleton w)
  have hwne : w ≠ 0 := by
    intro hz
    have hd := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    change R.rank + Module.finrank ℝ (LinearMap.ker R.mulVecLin) =
      Module.finrank ℝ (Fin 4 → ℝ) at hd
    rw [hker, hz, Submodule.span_zero_singleton] at hd
    simp [hrank] at hd
  let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ w
  have hf : f ≠ 0 := by
    intro hz
    apply hwne
    apply dotProduct_self_eq_zero.mp
    have he := LinearMap.congr_fun hz w
    simpa [f] using he
  have heq : range R = LinearMap.ker f := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro x ⟨y, rfl⟩
      change w ⬝ᵥ (R *ᵥ y) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hR.1.isHermitian.isSymm, hw, zero_dotProduct]
    · have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
      have hfour : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
      rw [hfour] at hd
      change R.rank = _
      omega
  intro hzero
  have hmem : ones 4 ∈ range R := by
    rw [heq]
    change w ⬝ᵥ ones 4 = 0
    rwa [dotProduct_comm]
  have ht := FixedPoints.GC4.rank_transition R hR
  simp only [hmem, ite_true, hrank, hnext] at ht
  norm_num at ht

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
  GC4.IsLegalOrbit R →
  (R 0).rank = 3 →
  LinearMap.ker (R 0).mulVecLin = Submodule.span ℝ {w} →
  ∃ v : ℕ → Fin 4 → ℝ,
    v 0 = w ∧
    (∀ n : ℕ, v (n + 1) = D (R n) *ᵥ v n) ∧
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → (R k).rank = 3) →
      LinearMap.ker (R n).mulVecLin = Submodule.span ℝ {v n} ∧
      Function.support (v n) = Function.support w ∧
      ∀ i : Fin 4,
        (0 < v n i ↔ 0 < w i) ∧ (v n i < 0 ↔ w i < 0) := by
  intro R w hR hrank hker
  let v : ℕ → Fin 4 → ℝ := Nat.rec w (fun n u => D (R n) *ᵥ u)
  have hv0 : v 0 = w := rfl
  have hvstep : ∀ n, v (n + 1) = D (R n) *ᵥ v n := fun _ => rfl
  refine ⟨v, hv0, hvstep, ?_⟩
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨hker, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  | succ n ih =>
      intro hpref
      have hn := ih (fun k hk => hpref k (Nat.le_trans hk (Nat.le_succ n)))
      have hd : ∀ i, 0 < rowLen (R n) i :=
        FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) (R n) (hR.1 n)
      have hnext : (pearson (R n)).rank = 3 := by
        rw [← hR.2 n]
        exact hpref (n + 1) le_rfl
      have hpair := pairing_ne_zero_of_rank_preserved (R n) (v n) (hR.1 n)
        (hpref n (Nat.le_succ n)) hnext hn.1
      refine ⟨?_, ?_, ?_⟩
      · rw [hR.2 n, hvstep n]
        exact FixedPoints.GC4.kernel_transport (R n) (v n) (hR.1 n)
          (hpref n (Nat.le_succ n)) hn.1 hpair
      · calc
          Function.support (v (n + 1)) = Function.support (v n) := by
            ext i
            simp [hvstep, D, Matrix.mulVec_diagonal, Function.mem_support, (hd i).ne']
          _ = Function.support w := hn.2.1
      · intro i
        rw [hvstep n]
        simp only [D, Matrix.mulVec_diagonal]
        constructor
        · exact (mul_pos_iff_of_pos_left (hd i)).trans (hn.2.2 i).1
        · have hneg : rowLen (R n) i * v n i < 0 ↔ v n i < 0 := by
            simpa only [mul_zero] using
              (mul_lt_mul_iff_right₀ (hd i) :
                rowLen (R n) i * v n i < rowLen (R n) i * 0 ↔ v n i < 0)
          exact hneg.trans (hn.2.2 i).2

end FixedPoints.Proofs.GC4.kernel_support_signs_persist
