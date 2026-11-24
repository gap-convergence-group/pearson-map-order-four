import FixedPoints.Defs
import FixedPoints.FPCDefs
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.GC4.limits_antipodal_sector_when_m_positive
import FixedPoints.Cards.GC4.antipodal_boundary_m_one
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.antipodal_pair_tau_one

open Filter
open FixedPoints.Proofs.GC4.convergence_antipodal_sector
open FixedPoints.Proofs.GC4.boundary_principle
open FixedPoints.Proofs.GC4.limits_antipodal_sector_when_m_positive

private lemma fixed_limit_of_encoding
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (g s : Fin 4 → Fin 2) (hg : Function.Surjective g)
    (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) (he : R 0 = liftMat g s t)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hl : Tendsto R atTop (nhds L))
    (hn : NaturalDomain L) (hf : pearson L = L) (hs : L ∉ SignFixed) :
    R 0 = L := by
  let K := insert L (Set.range R)
  have hclosed : IsClosed K := hl.isCompact_insert_range.isClosed
  have hnat : ∀ M ∈ K, NaturalDomain M := by
    rintro M (rfl | ⟨k, rfl⟩)
    · exact hn
    · exact hR.1 k
  have hns : ∀ M ∈ K, M ∉ SignFixed := by
    rintro M (rfl | ⟨k, rfl⟩)
    · exact hs
    · intro hsign
      have hfix := ((FixedPoints.GC4.other_fixed_points_rank_at_most_two (R k)).2.2 hsign).2.1
      have hlim := FixedPoints.Proofs.GC4.convergence_rank_at_most_two.stationary_tail R hR k hfix
      exact hs (tendsto_nhds_unique hlim hl ▸ hsign)
  have hmap : Set.MapsTo pearson K K := by
    rintro M (rfl | ⟨k, rfl⟩)
    · rw [hf]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨k+1, hR.2 k⟩
  have htK : t ∈ parameters K g s :=
    ⟨ht, by
      change liftMat g s t ∈ K
      rw [← he]
      exact Set.mem_insert_of_mem _ (Set.mem_range_self 0)⟩
  have heq := signature_subsingleton K hclosed hnat hns hmap g s hg
    (parameters_forward K hnat hmap g s hg htK) htK
  have hfix : pearson (R 0) = R 0 := by
    have hnat0 := hR.1 0
    rw [he] at hnat0 ⊢
    rw [lift_pearson g s t hg hnat0, heq]
  exact tendsto_nhds_unique
    (FixedPoints.Proofs.GC4.convergence_rank_at_most_two.stationary_tail R hR 0 hfix) hl

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) (a₀ b₀ c₀ : ℝ),
  GC4.IsLegalOrbit R →
  R 0 ∈ GC4.antipodalSector →
  (R 0).submatrix π π = GC4.antipodalForm a₀ b₀ c₀ →
  GC4.antipodalMax a₀ b₀ = 1 →
  (R 0).rank ≤ 2 ∧
    (∀ k : ℕ, GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) = 1) ∧
    ((R 0 ∈ FPC.Orb (FPC.W FPC.cStar) ∨ R 0 ∈ GC4.SignFixed) → GC4.IsStationary R) ∧
    (¬(R 0 ∈ FPC.Orb (FPC.W FPC.cStar) ∨ R 0 ∈ GC4.SignFixed) →
      ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      L ∈ GC4.SignFixed ∧ Filter.Tendsto R Filter.atTop (nhds L)) := by
  intro R π a b c hR _ hinit ht
  let S (k : ℕ) := (R k).submatrix π π
  have hS : IsLegalOrbit S :=
    ⟨fun k => natural_permutation _ π (hR.1 k), fun k => by
      change (R (k+1)).submatrix π π = pearson ((R k).submatrix π π)
      rw [hR.2, pearson_permutation]⟩
  have h0 : S 0 = antipodalForm a b c := hinit
  have hform : ∀ k, S k = antipodalForm (S k 0 2) (S k 0 3) (S k 2 3) := by
    intro k
    induction k with
    | zero => rw [h0]; rfl
    | succ k ih =>
      have he : S (k+1) = antipodalForm _ _ _ :=
        (hS.2 k).trans ((congrArg pearson ih).trans (pearson_form _ _ _))
      rw [he]
      rfl
  have hpsd : (antipodalForm a b c).PosSemidef := h0 ▸ (hS.1 0).1
  have hsquare : max (a^2) (b^2) = 1 := by
    rw [antipodalMax, max_abs_eq_sqrt] at ht
    have h := Real.sq_sqrt (le_trans (sq_nonneg a) (le_max_left _ (b^2)))
    rw [ht, one_pow] at h
    exact h.symm
  have hobs : ∀ k, obs (S k) = 1 := by
    intro k
    induction k with
    | zero => rwa [h0, obs_form]
    | succ k ih =>
      have hpos := (hS.1 k).1
      rw [hform k] at hpos
      have hinc := (obs_increase _ _ _ hpos).1
      rw [← hform k, ih, ← hS.2] at hinc
      apply le_antisymm _ hinc
      have hpos' := (hS.1 (k+1)).1
      rw [hform (k+1)] at hpos'
      obtain ⟨ha,hb,_,_⟩ := psd_conditions _ _ _ hpos'
      exact max_le ha hb
  have hback (k : ℕ) : R k = (S k).submatrix π.symm π.symm := by
    ext i j
    simp [S]
  have horb (k : ℕ) : R k ∈ FPC.Orb (antipodalForm (S k 0 2) (S k 0 3) (S k 2 3)) :=
    ⟨π.symm, (hback k).trans (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ =>
      M.submatrix π.symm π.symm) (hform k))⟩
  have htau (k : ℕ) : antipodalMax (S k 0 2) (S k 0 3) = 1 := by
    rw [antipodalMax, max_abs_eq_sqrt, ← obs, hobs, Real.sqrt_one]
  have hrank := (FixedPoints.GC4.antipodal_boundary_m_one (fun _ => a) (fun _ => b)
    (fun _ => c) (antipodalForm a b c) (fun _ => ⟨hpsd, fun i => by
      fin_cases i <;> rfl⟩) tendsto_const_nhds (ht ▸ tendsto_const_nhds)).2
  refine ⟨?_, htau, ?_, ?_⟩
  · calc
      (R 0).rank = ((S 0).submatrix π.symm π.symm).rank := congrArg Matrix.rank (hback 0)
      _ ≤ (S 0).rank := (S 0).rank_submatrix_le _ _
      _ ≤ 2 := h0.symm ▸ hrank
  · intro h
    have hf : pearson (R 0) = R 0 := by
      rcases h with hb | hs
      · exact ((FixedPoints.GC4.other_fixed_points_rank_at_most_two _).2.1 (Or.inr hb)).2.1
      · exact ((FixedPoints.GC4.other_fixed_points_rank_at_most_two _).2.2 hs).2.1
    have eq0 (k : ℕ) : R k = R 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [hR.2, ih, hf]
    exact fun k => (eq0 (k+1)).trans (eq0 k).symm
  · intro hex
    obtain ⟨L, hlim, htype⟩ := (FixedPoints.GC4.limits_antipodal_sector_when_m_positive
      R (fun k => S k 0 2) (fun k => S k 0 3) (fun k => S k 2 3) hR
      (fun k => ⟨⟨(hR.1 k).1, (hR.1 k).2.1⟩, _, _, _, horb k⟩) horb
      (by rw [htau]; norm_num)).2
    refine ⟨L, ?_, hlim⟩
    by_contra hns
    have hb := htype.resolve_right hns
    obtain ⟨hL, hfix, _⟩ := (FixedPoints.GC4.other_fixed_points_rank_at_most_two L).2.1 (Or.inr hb)
    obtain ⟨g,s,t,hg,hmem,he⟩ := boundary_encoding a b c hpsd hsquare
    have henc : R 0 = liftMat (g ∘ π.symm) (s ∘ π.symm) t := by
      rw [hback 0, h0, he]
      rfl
    have heq := fixed_limit_of_encoding R hR _ _ (hg.comp π.symm.surjective)
      t hmem henc L hlim hL hfix hns
    exact hex (Or.inl (heq.symm ▸ hb))

end FixedPoints.Proofs.GC4.antipodal_pair_tau_one
