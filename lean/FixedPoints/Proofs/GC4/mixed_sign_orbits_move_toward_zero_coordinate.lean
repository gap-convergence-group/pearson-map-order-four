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
import FixedPoints.Cards.GC4.cluster_points_have_nonnegative_kernel_relation
import FixedPoints.Cards.GC4.kernel_support_signs_persist
import FixedPoints.Cards.GC4.rank_cluster_set
import FixedPoints.Cards.CFP.rank_bound_singular_fixed_points
import FixedPoints.Cards.GC4.rank_transition
import FixedPoints.Cards.GC4.rank_kernel_after_step
open Matrix
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.mixed_sign_orbits_move_toward_zero_coordinate

lemma boundary_kernel (L : Matrix (Fin 4) (Fin 4) ℝ)
    (a v : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hLa : L *ᵥ a = 0)
    (hv : v ≠ 0) (hLv : L *ᵥ v = 0)
    (i j : Fin 4) (hi : 0 ≤ v i) (hj : v j ≤ 0) :
    ∃ b : Fin 4 → ℝ, b ≠ 0 ∧ (∀ k, 0 ≤ b k) ∧ L *ᵥ b = 0 ∧ ∃ k, b k = 0 := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun k => v k / a k)
    Finset.univ_nonempty
  let t := v k / a k
  refine ⟨t • a - v, ?_, ?_, ?_, k, ?_⟩
  · intro hz
    have hzi : t * a i - v i = 0 := congrFun hz i
    have hzj : t * a j - v j = 0 := congrFun hz j
    have ht : t = 0 := by nlinarith [ha i, ha j]
    apply hv
    ext l
    have hzl := congrFun hz l
    simpa [ht] using hzl.symm
  · intro l
    change 0 ≤ t * a l - v l
    exact sub_nonneg.mpr ((div_le_iff₀ (ha l)).mp (hk l (Finset.mem_univ l)))
  · simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hLa, hLv]
  · change v k / a k * a k - v k = 0
    rw [div_mul_cancel₀ _ (ne_of_gt (ha k)), sub_self]


lemma limit_signed_kernel (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (v : ℕ → Fin 4 → ℝ) (i j : Fin 4)
    (hker : ∀ n, R n *ᵥ v n = 0)
    (hpos : ∀ n, 0 < v n i) (hneg : ∀ n, v n j < 0)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ GC4.clusterSet R) :
    ∃ u : Fin 4 → ℝ, u ≠ 0 ∧ L *ᵥ u = 0 ∧ 0 ≤ u i ∧ u j ≤ 0 := by
  let S : Set (Matrix (Fin 4) (Fin 4) ℝ × Metric.sphere (0 : Fin 4 → ℝ) 1) :=
    {x | x.1 *ᵥ x.2.val = 0 ∧ 0 ≤ x.2.val i ∧ x.2.val j ≤ 0}
  have hS : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_eq (continuous_fst.matrix_mulVec
        (continuous_subtype_val.comp continuous_snd)) continuous_const
    · exact (isClosed_le continuous_const
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).inter
        (isClosed_le ((continuous_apply j).comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have hproj : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace S hS
  have hsub : Set.range R ⊆ Prod.fst '' S := by
    rintro _ ⟨n, rfl⟩
    have hvne : v n ≠ 0 := by
      intro hz
      have := hpos n
      simp [hz] at this
    have hn : ‖(‖v n‖⁻¹ : ℝ) • v n‖ = 1 := by
      simp [norm_smul, norm_inv, norm_ne_zero_iff.mpr hvne]
    refine ⟨(R n, ⟨(‖v n‖⁻¹ : ℝ) • v n, ?_⟩), ?_, rfl⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using hn
    · refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mulVec_smul, hker n]
      · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hpos n).le
      · exact mul_nonpos_of_nonneg_of_nonpos
          (inv_nonneg.mpr (norm_nonneg _)) (hneg n).le
  have hcl : L ∈ closure (Set.range R) := by
    apply closure_mono (Set.image_subset_range _ _) (Set.mem_iInter.mp hL 0)
  obtain ⟨⟨M, u⟩, hu, hML⟩ := closure_minimal hsub hproj hcl
  change M = L at hML
  subst M
  refine ⟨u.val, ?_, hu.1, hu.2.1, hu.2.2⟩
  intro hz
  have hn : ‖u.val‖ = 1 := by simp
  simp [hz] at hn

theorem solution_weak :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
    (∀ L ∈ GC4.clusterSet R, GC4.HasNonnegKernelRelation L) ∧
    ((∀ k : ℕ, (R k).rank = 3) →
      GC4.HasMixedSignKernel (R 0) →
        ∀ L ∈ GC4.clusterSet R,
          ∃ α : Fin 4 → ℝ,
            α ≠ 0 ∧ (∀ i, 0 ≤ α i) ∧ L *ᵥ α = 0 ∧ ∃ i, α i = 0) := by
  classical
  intro R hR
  have hn := FixedPoints.GC4.cluster_points_have_nonnegative_kernel_relation R hR
  refine ⟨hn, ?_⟩
  intro hr hm L hL
  obtain ⟨_, _, w, hw, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hm
  obtain ⟨v, _, _, hv⟩ :=
    FixedPoints.GC4.kernel_support_signs_persist R w hR (hr 0) hw
  have hvker (n : ℕ) : R n *ᵥ v n = 0 := by
    change v n ∈ LinearMap.ker (R n).mulVecLin
    rw [(hv n (fun k _ => hr k)).1]
    exact Submodule.mem_span_singleton_self _
  have hvpos (n : ℕ) : 0 < v n i :=
    ((hv n (fun k _ => hr k)).2.2 i).1.mpr hi
  have hvneg (n : ℕ) : v n j < 0 :=
    ((hv n (fun k _ => hr k)).2.2 j).2.mpr hj
  obtain ⟨u, hune, hLu, hui, huj⟩ :=
    limit_signed_kernel R v i j hvker hvpos hvneg L hL
  obtain ⟨a, hane, ha, hLa⟩ := hn L hL
  by_cases hz : ∃ k, a k = 0
  · exact ⟨a, hane, ha, hLa, hz⟩
  · have hap (k : Fin 4) : 0 < a k := by
      exact lt_of_le_of_ne (ha k) (fun he => hz ⟨k, he.symm⟩)
    exact boundary_kernel L a u hap hLa hune hLu i j hui huj

/-! ### The statement of the revision of 2026-11-12 (151a4ae)

`solution_weak` above is the statement this card had before that revision; `solution` below is the statement it has now. -/

lemma legal_orbit_rank_antitone
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : GC4.IsLegalOrbit R) :
    Antitone (fun k => (R k).rank) := by
  apply antitone_nat_of_succ_le
  intro k
  have hstep := FixedPoints.CFP.rank_bound_singular_fixed_points
    4 (by norm_num) (R k) (hR.1 k)
  rw [hR.2 k, hstep.1]
  exact hstep.2.1.trans (min_le_left _ _)

lemma cluster_rank_le_each_orbit_rank
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : GC4.IsLegalOrbit R)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ GC4.clusterSet R) (k : ℕ) :
    L.rank ≤ (R k).rank := by
  have hclosed : IsClosed
      {M : Matrix (Fin 4) (Fin 4) ℝ | M.rank ≤ (R k).rank} :=
    (FixedPoints.GC4.rank_cluster_set R hR).2.2.1.isClosed_preimage (R k).rank
  have htail : R '' Set.Ici k ⊆
      {M : Matrix (Fin 4) (Fin 4) ℝ | M.rank ≤ (R k).rank} := by
    rintro _ ⟨n, hn, rfl⟩
    exact legal_orbit_rank_antitone R hR hn
  exact closure_minimal htail hclosed (Set.mem_iInter.mp hL k)

lemma rank_three_throughout_of_rank_three_cluster
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : GC4.IsLegalOrbit R)
    (hzero : (R 0).rank = 3)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L ∈ GC4.clusterSet R)
    (hLrank : L.rank = 3) : ∀ k : ℕ, (R k).rank = 3 := by
  intro k
  have hupper : (R k).rank ≤ (R 0).rank :=
    legal_orbit_rank_antitone R hR (Nat.zero_le k)
  have hlower := cluster_rank_le_each_orbit_rank R hR L hL k
  rw [hzero] at hupper
  rw [hLrank] at hlower
  exact le_antisymm hupper hlower

theorem solution_three_parts :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
        (∀ L ∈ GC4.clusterSet R, GC4.HasNonnegKernelRelation L) ∧
        ((∀ k : ℕ, (R k).rank = 3) →
          GC4.HasMixedSignKernel (R 0) →
            ∀ L ∈ GC4.clusterSet R,
              ∃ α : Fin 4 → ℝ,
                α ≠ 0 ∧ (∀ i, 0 ≤ α i) ∧ L *ᵥ α = 0 ∧ ∃ i, α i = 0) ∧
        (GC4.HasMixedSignKernel (R 0) →
          ∀ L ∈ GC4.clusterSet R, L.rank = 3 →
            ∃ α : Fin 4 → ℝ,
              α ≠ 0 ∧ (∀ i, 0 ≤ α i) ∧ L *ᵥ α = 0 ∧ ∃ i, α i = 0) := by
  intro R hR
  have hweak := solution_weak R hR
  refine ⟨hweak.1, hweak.2, ?_⟩
  intro hm L hL hLrank
  have hrank := rank_three_throughout_of_rank_three_cluster
    R hR hm.2.1 L hL hLrank
  exact hweak.2 hrank hm L hL

/-- The sentence of the draft: a rank-three cluster point of an orbit with a mixed-sign kernel has a nonzero nonnegative
kernel vector with a zero coordinate. It is the third part of `solution_three_parts`. -/
theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      GC4.HasMixedSignKernel (R 0) →
      ∀ L ∈ GC4.clusterSet R, L.rank = 3 →
        ∃ α : Fin 4 → ℝ,
          α ≠ 0 ∧ (∀ i, 0 ≤ α i) ∧ L *ᵥ α = 0 ∧ ∃ i, α i = 0 := by
  intro R hR hm L hL hLrank
  exact (solution_three_parts R hR).2.2 hm L hL hLrank

end FixedPoints.Proofs.GC4.mixed_sign_orbits_move_toward_zero_coordinate
