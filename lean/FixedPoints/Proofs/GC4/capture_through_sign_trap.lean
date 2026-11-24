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
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.capture_through_sign_trap

lemma closed_K4 : IsClosed GC4.K4 := by
  unfold GC4.K4 CFP.CorrelationMatrices
  simp only [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  refine (Matrix.posSemidef_is_closed.inter (isClosed_iInter fun i => ?_)).inter ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    exact isClosed_const.inter (isClosed_le (by fun_prop) continuous_const)

lemma cluster_natural (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ GC4.clusterSet R) : NaturalDomain L := by
  have htail : R '' Set.Ici 1 ⊆ GC4.K4 := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by
      have : 1 ≤ k := hk
      omega)
    rw [hR.2 m]
    exact FixedPoints.GC4.f_takes_values_k4 (R m) (hR.1 m)
  have hLK : L ∈ GC4.K4 :=
    closure_minimal htail closed_K4 (Set.mem_iInter.mp hL 1)
  refine ⟨hLK.1.1, hLK.1.2, ?_⟩
  obtain ⟨i, j, _, hij⟩ := hLK.2
  intro heq
  rw [heq] at hij
  norm_num [onesMat] at hij

lemma pearson_continuous_at (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : NaturalDomain A) : ContinuousAt pearson A := by
  have hpos : ∀ i, rowLen A i ≠ 0 := fun i =>
    ne_of_gt (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) A hA i)
  have hc : ∀ i, Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => rowLen B i) := by
    intro i
    unfold rowLen rowLenSq
    fun_prop
  have hd : ContinuousAt
      (fun B : Matrix (Fin 4) (Fin 4) ℝ => diagonal (fun i => (rowLen B i)⁻¹)) A := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simpa only [diagonal_apply_eq, ContinuousAt] using
        (hc i).continuousAt.tendsto.inv₀ (hpos i)
    · simpa only [diagonal_apply_ne _ hij] using
        (continuousAt_const : ContinuousAt
          (fun _ : Matrix (Fin 4) (Fin 4) ℝ => (0 : ℝ)) A)
  unfold pearson
  exact (hd.mul (by fun_prop)).mul hd

lemma iterate_continuous_at (n : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : NaturalDomain A) : ContinuousAt (pearson^[n]) A := by
  induction n generalizing A with
  | zero => exact continuousAt_id
  | succ n ih =>
    change ContinuousAt ((pearson^[n]) ∘ pearson) A
    exact (ih (pearson A)
      ((FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1 A hA)).comp
      (pearson_continuous_at A hA)

lemma iterate_orbit (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : GC4.IsLegalOrbit R) (n k : ℕ) :
    (pearson^[n]) (R k) = R (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa only [Nat.add_assoc] using (hR.2 (k + n)).symm

lemma iterate_legal (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : NaturalDomain A) : GC4.IsLegalOrbit (fun j => (pearson^[j]) A) := by
  constructor
  · intro j
    induction j with
    | zero => exact hA
    | succ j ih =>
      change NaturalDomain ((pearson^[j + 1]) A)
      rw [Function.iterate_succ_apply']
      exact (FixedPoints.CFP.forward_invariance_natural_domain 4 (by norm_num)).1
        ((pearson^[j]) A) ih
  · intro j
    exact Function.iterate_succ_apply' pearson j A

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
  (S : Matrix (Fin 4) (Fin 4) ℝ)
  (N : Set (Matrix (Fin 4) (Fin 4) ℝ)),
  GC4.IsLegalOrbit R →
  GC4.IsSignTrap S N →
  (∃ L ∈ GC4.clusterSet R, ∃ n : ℕ, (pearson^[n]) L ∈ N) →
  (∃ k : ℕ, R k ∈ N) ∧ Tendsto R atTop (nhds S) := by
  intro R S N hR htrap hreach
  obtain ⟨L, hL, n, hn⟩ := hreach
  have hLnat : NaturalDomain L := cluster_natural R hR L hL
  have hconv : Tendsto (fun j => (pearson^[j]) L) atTop (nhds S) :=
    htrap.2.2.1 _ (iterate_legal L hLnat) ⟨n, hn⟩
  obtain ⟨U, hU, hSU, hUN⟩ := htrap.2.1
  obtain ⟨m, hmU⟩ := (hconv.eventually (hU.mem_nhds hSU)).exists
  have hpre : (pearson^[m]) ⁻¹' U ∈ nhds L :=
    (iterate_continuous_at m L hLnat).preimage_mem_nhds
      (hU.mem_nhds hmU)
  obtain ⟨A, hApre, k, _, hk⟩ :=
    mem_closure_iff_nhds.mp (Set.mem_iInter.mp hL 0) _ hpre
  have hkU : R (k + m) ∈ U := by
    rw [← iterate_orbit R hR m k, hk]
    exact hApre
  have henter : ∃ k : ℕ, R k ∈ N := by
    refine ⟨k + m, hUN ?_⟩
    exact ⟨hkU, (hR.1 (k + m)).1, (hR.1 (k + m)).2.1⟩
  exact ⟨henter, htrap.2.2.1 R hR henter⟩


end FixedPoints.Proofs.GC4.capture_through_sign_trap
