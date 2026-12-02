import Mathlib
import FixedPoints.Cards.GC4.global_convergence_order_four
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
import FixedPoints.Cards.GC4.almost_every_orbit_sign_matrix
import FixedPoints.Cards.GC4.almost_every_orbit_rank_three
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Helpers.N4.Spectra
import FixedPoints.Helpers.N4.Assemble
import FixedPoints.Helpers.N4.RhoEquation

/-!
# Theorem 1 with its parts (i) and (ii)

Everything here is put together from cards that are already proved: global convergence, the
classification of the fixed points, the ranks of the types, and the two almost-everywhere
statements. The only argument of its own is that a legal orbit is determined by its first matrix,
which lets the two null sets of the almost-everywhere statements be combined.
The parameter of type B is stated as the draft defines it (the unique solution of its equation in
`(3/25, 1/8)`); that this is `FPC.cStar` is `Helpers.N4RhoEquation.cStar_unique_solution`.
-/

open Matrix Filter Topology

namespace FixedPoints.Proofs.GC4.global_convergence_limits_and_generic_limit

lemma root_unique : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
    (FixedPoints.FPC.isolating_intervals_coupled_quartic
      (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
        Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X +
        Polynomial.C 1) rfl).2

lemma fixed_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (NaturalDomain M ∧ pearson M = M) ↔
      (M ∈ GC4.SignFixed ∨ M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A ∨
        M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T) := by
  have h4 : 2 ≤ (4 : ℕ) := by norm_num
  obtain ⟨hset, -⟩ :=
    FixedPoints.FPC.complete_four_dimensional_fixed_point_classification
      h4 root_unique GC4.SignFixed rfl
  have hmem : M ∈ FixedPointSet 4 ↔ (NaturalDomain M ∧ pearson M = M) :=
    ⟨fun h => ⟨h.1, FixedPoints.Helpers.N4Spectra.fixed_pearson M h⟩,
      fun h => FixedPoints.Helpers.N4Assemble.mem_fixedPointSet_of_pearson_eq M h.1 h.2⟩
  rw [← hmem, hset]
  simp only [Set.mem_union, Set.mem_singleton_iff]
  tauto

lemma ranks (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (M ∈ GC4.SignFixed → M.rank = 1) ∧
    (M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A → M.rank = 2) ∧
    (M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T → M.rank = 3) := by
  have h4 : 2 ≤ (4 : ℕ) := by norm_num
  obtain ⟨hA, hQW, hS⟩ := GC4.other_fixed_points_rank_at_most_two M
  refine ⟨fun h => (hS h).2.2.1, ?_, ?_⟩
  · rintro (h | h | h)
    · exact (hQW (Or.inl h)).2.2.1
    · exact (hQW (Or.inr h)).2.2.1
    · exact (hA h).2.2
  · rintro (h | h | h)
    · exact ((FixedPoints.FPC.six_antipodal_correlated_pair_fixed_points h4).2 M h).2.2.1
    · exact ((FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points h4).2 M h).1
    · subst h
      exact (FixedPoints.FPC.tetrahedral_fixed_point h4).2.2.2.1

/-- A legal orbit is determined by its first matrix. -/
lemma orbit_unique (R R' : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (h : GC4.IsLegalOrbit R)
    (h' : GC4.IsLegalOrbit R') (h0 : R 0 = R' 0) : R = R' := by
  funext k
  induction k with
  | zero => exact h0
  | succ k ih => rw [h.2 k, h'.2 k, ih]

lemma generic :
    MeasureTheory.volume
      {v : Fin 6 → ℝ | NaturalDomain (GC4.corrOfVec v) ∧
        ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ, GC4.IsLegalOrbit R → R 0 = GC4.corrOfVec v →
          ¬ ((∃ S : Matrix (Fin 4) (Fin 4) ℝ, S ∈ GC4.SignFixed ∧ Tendsto R atTop (𝓝 S)) ∧
            ∀ k : ℕ, 1 ≤ k → (R k).rank = 3)} = 0 := by
  have h1 := (GC4.almost_every_orbit_sign_matrix ()).2
  have h2 := GC4.almost_every_orbit_rank_three ()
  refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_union_null h1 h2)
  rintro v ⟨hnd, hbad⟩
  by_contra hv
  have hA : ∃ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ, GC4.IsLegalOrbit R ∧ R 0 = GC4.corrOfVec v ∧
      ∃ S : Matrix (Fin 4) (Fin 4) ℝ, S ∈ GC4.SignFixed ∧ Tendsto R atTop (𝓝 S) := by
    by_contra hno
    exact hv (Or.inl ⟨hnd, fun R hR h0 hS => hno ⟨R, hR, h0, hS⟩⟩)
  have hB : ∃ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ, GC4.IsLegalOrbit R ∧ R 0 = GC4.corrOfVec v ∧
      ∀ k : ℕ, 1 ≤ k → (R k).rank = 3 := by
    by_contra hno
    exact hv (Or.inr ⟨hnd, fun R hR h0 hk => hno ⟨R, hR, h0, hk⟩⟩)
  obtain ⟨R, hR, h0, hS⟩ := hA
  obtain ⟨R', hR', h0', hk⟩ := hB
  have hRR : R = R' := orbit_unique R R' hR hR' (h0.trans h0'.symm)
  subst hRR
  exact hbad R hR h0 ⟨hS, hk⟩

theorem solution :
    ∀ (_ : Unit),
  (∀ R₀ : Matrix (Fin 4) (Fin 4) ℝ, NaturalDomain R₀ →
    ∃ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ),
      R 0 = R₀ ∧ GC4.IsLegalOrbit R ∧ NaturalDomain M ∧ pearson M = M ∧
        Tendsto R atTop (𝓝 M) ∧
      (M ∈ GC4.SignFixed ∨ M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A ∨
        M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T)) ∧
  (∀ M : Matrix (Fin 4) (Fin 4) ℝ,
    (NaturalDomain M ∧ pearson M = M) ↔
      (M ∈ GC4.SignFixed ∨ M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A ∨
        M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T)) ∧
  (∀ M : Matrix (Fin 4) (Fin 4) ℝ,
    (M ∈ GC4.SignFixed → M.rank = 1) ∧
    (M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨ M ∈ FPC.A → M.rank = 2) ∧
    (M ∈ FPC.Orb FPC.V ∨ M ∈ FPC.Orb FPC.U ∨ M = FPC.T → M.rank = 3)) ∧
  ((3 / 25 < FPC.cStar ∧ FPC.cStar < 1 / 8) ∧
    14 * FPC.cStar - 1 - FPC.cStar ^ 2 =
      4 * Real.sqrt 2 * FPC.cStar * Real.sqrt (1 - FPC.cStar ^ 2) ∧
    ∀ r : ℝ, 3 / 25 < r → r < 1 / 8 →
      14 * r - 1 - r ^ 2 = 4 * Real.sqrt 2 * r * Real.sqrt (1 - r ^ 2) → r = FPC.cStar) ∧
  MeasureTheory.volume
    {v : Fin 6 → ℝ | NaturalDomain (GC4.corrOfVec v) ∧
      ∀ R : ℕ → Matrix (Fin 4) (Fin 4) ℝ, GC4.IsLegalOrbit R → R 0 = GC4.corrOfVec v →
        ¬ ((∃ S : Matrix (Fin 4) (Fin 4) ℝ, S ∈ GC4.SignFixed ∧ Tendsto R atTop (𝓝 S)) ∧
          ∀ k : ℕ, 1 ≤ k → (R k).rank = 3)} = 0 := by
  intro _
  refine ⟨?_, fixed_iff, ranks, FixedPoints.Helpers.N4RhoEquation.cStar_unique_solution, generic⟩
  intro R₀ h
  obtain ⟨R, M, h0, hR, hM, hfix, hlim⟩ := GC4.global_convergence_order_four R₀ h
  exact ⟨R, M, h0, hR, hM, hfix, hlim, (fixed_iff M).mp ⟨hM, hfix⟩⟩

end FixedPoints.Proofs.GC4.global_convergence_limits_and_generic_limit
