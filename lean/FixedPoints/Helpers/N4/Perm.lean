import Mathlib
import FixedPoints.Helpers.N4.Small

/-!
# `RetainedSmall` is invariant under the permutations of the four indices
-/

open Set FixedPoints FixedPoints.GC4 FixedPoints.Helpers.N4Spectra FixedPoints.Helpers.N4Small

namespace FixedPoints.Helpers.N4Perm
lemma coordMap_iterate_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) (k : ℕ) :
    coordMap^[k] (permEquiv π v) = permEquiv π (coordMap^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, coordMap_perm]

lemma det_corr_perm (π : Equiv.Perm (Fin 4)) (v : Fin 6 → ℝ) :
    (corrOfVec (permEquiv π v)).det = (corrOfVec v).det := by
  rw [corr_perm, Matrix.det_submatrix_equiv_self]

lemma retained_set_perm (π : Equiv.Perm (Fin 4)) (W : Set (Fin 6 → ℝ)) :
    {v : Fin 6 → ℝ | v ∈ (permEquiv π) '' W ∧ (corrOfVec v).det = 0 ∧
      ∀ k : ℕ, coordMap^[k] v ∈ (permEquiv π) '' W} =
    (permEquiv π) ''
      {v : Fin 6 → ℝ | v ∈ W ∧ (corrOfVec v).det = 0 ∧
        ∀ k : ℕ, coordMap^[k] v ∈ W} := by
  ext v
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hd, hi⟩
    refine ⟨w, ⟨hw, ?_, ?_⟩, rfl⟩
    · rwa [det_corr_perm] at hd
    · intro k
      obtain ⟨u, hu, heq⟩ := hi k
      rw [coordMap_iterate_perm] at heq
      exact (permEquiv π).injective heq ▸ hu
  · rintro ⟨w, ⟨hw, hd, hi⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, ?_, ?_⟩
    · rw [det_corr_perm, hd]
    · intro k
      rw [coordMap_iterate_perm]
      exact ⟨coordMap^[k] w, hi k, rfl⟩
/-- Relabelling the four indices carries `RetainedSmall` along. -/
theorem retainedSmall_perm (π : Equiv.Perm (Fin 4)) (v₀ : Fin 6 → ℝ) (h : RetainedSmall v₀) :
    RetainedSmall (permEquiv π v₀) := by
  obtain ⟨W, hW, hv₀, hdim⟩ := h
  let e := (permEquiv π).toContinuousLinearEquiv
  refine ⟨e '' W, e.toHomeomorph.isOpenMap W hW, ⟨v₀, hv₀, rfl⟩, ?_⟩
  change dimH {v : Fin 6 → ℝ | v ∈ (permEquiv π) '' W ∧
    (corrOfVec v).det = 0 ∧ ∀ k : ℕ, coordMap^[k] v ∈ (permEquiv π) '' W} <
      (5 : ENNReal)
  rw [retained_set_perm]
  change dimH (e '' {v : Fin 6 → ℝ | v ∈ W ∧ (corrOfVec v).det = 0 ∧
    ∀ k : ℕ, coordMap^[k] v ∈ W}) < (5 : ENNReal)
  rw [e.dimH_image]
  exact hdim

end FixedPoints.Helpers.N4Perm
