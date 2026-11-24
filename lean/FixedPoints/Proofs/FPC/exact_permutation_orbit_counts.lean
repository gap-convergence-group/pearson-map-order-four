import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
open Matrix
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.exact_permutation_orbit_counts

def orbitFin {α : Type*} [DecidableEq α] (M : Matrix (Fin 4) (Fin 4) α) :
    Finset (Matrix (Fin 4) (Fin 4) α) :=
  letI : Fintype (Equiv.Perm (Fin 4)) := fintypePerm
  Finset.univ.image (fun π : Equiv.Perm (Fin 4) => M.submatrix π π)

lemma count_map {α : Type*} [DecidableEq α] (M : Matrix (Fin 4) (Fin 4) α)
    (f : α → ℝ) (hf : Function.Injective f) :
    (FPC.Orb (M.map f)).ncard = (orbitFin M).card := by
  have he : FPC.Orb (M.map f) =
      (fun N : Matrix (Fin 4) (Fin 4) α => N.map f) '' (orbitFin M : Set _) := by
    ext N
    simp only [FPC.Orb, Set.mem_ofPred_eq, Set.mem_image,
      Finset.mem_coe, orbitFin, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨π, rfl⟩
      exact ⟨M.submatrix π π, ⟨π, rfl⟩, rfl⟩
    · rintro ⟨P, ⟨π, rfl⟩, rfl⟩
      exact ⟨π, rfl⟩
  rw [he, Set.ncard_image_of_injective _ (Matrix.map_injective hf), Set.ncard_coe_finset]

lemma count_rat (M : Matrix (Fin 4) (Fin 4) ℚ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (h : M.map (fun q : ℚ => (q : ℝ)) = R)
    (n : ℕ) (hn : (orbitFin M).card = n) : (FPC.Orb R).ncard = n := by
  rw [← h, count_map M _ Rat.cast_injective, hn]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

lemma count_w (c : ℝ) (hpos : 0 < c) (hlt : c < 1) :
    (FPC.Orb (FPC.W c)).ncard = 12 := by
  let M : Matrix (Fin 4) (Fin 4) (Fin 4) :=
    !![0, 1, 1, 2; 1, 0, 0, 3; 1, 0, 0, 3; 2, 3, 3, 0]
  let f : Fin 4 → ℝ := ![1, c, -c, -1]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [f] at h <;> norm_num <;> linarith
  have hm : M.map f = FPC.W c := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hm, count_map M f hf]
  decide +kernel

theorem solution :
    ∀ (hcStar : ∃! c : ℝ,
    (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0),
  (FPC.Orb (vecMulVec (![1, 1, 1, -1] : Fin 4 → ℝ)
    (![1, 1, 1, -1] : Fin 4 → ℝ))).ncard = 4 ∧
  (FPC.Orb (vecMulVec (![1, 1, -1, -1] : Fin 4 → ℝ)
    (![1, 1, -1, -1] : Fin 4 → ℝ))).ncard = 3 ∧
  (FPC.Orb FPC.Q).ncard = 6 ∧
  (FPC.Orb (FPC.W FPC.cStar)).ncard = 12 ∧
  (FPC.Orb FPC.T).ncard = 1 ∧
  (FPC.Orb FPC.U).ncard = 4 ∧
  (FPC.Orb FPC.V).ncard = 6 := by
  intro hcStar
  have hb : 121 / 1000 < FPC.cStar ∧ FPC.cStar < 122 / 1000 := by
    simpa only [FPC.cStar, dite_eq_left hcStar] using (Classical.choose_spec hcStar.exists).1
  refine ⟨?_, ?_, ?_, count_w FPC.cStar (by linarith [hb.1]) (by linarith [hb.2]),
    ?_, ?_, ?_⟩
  · refine count_rat (vecMulVec (![1, 1, 1, -1] : Fin 4 → ℚ) (![1, 1, 1, -1] : Fin 4 → ℚ)) _ ?_ 4 ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.map, Matrix.vecMulVec]
    · decide +kernel
  · refine count_rat (vecMulVec (![1, 1, -1, -1] : Fin 4 → ℚ) (![1, 1, -1, -1] : Fin 4 → ℚ)) _ ?_ 3 ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.map, Matrix.vecMulVec]
    · decide +kernel
  · refine count_rat (!![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1]) _ ?_ 6 ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.map, FPC.Q]
    · decide +kernel
  · refine count_rat (!![1, -1/3, -1/3, -1/3; -1/3, 1, -1/3, -1/3; -1/3, -1/3, 1, -1/3; -1/3, -1/3, -1/3, 1]) _ ?_ 1 ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.map, FPC.T, FixedPoints.onesMat, Matrix.one_apply]
    · decide +kernel
  · refine count_rat (!![1, -1/2, -1/2, 0; -1/2, 1, -1/2, 0; -1/2, -1/2, 1, 0; 0, 0, 0, 1]) _ ?_ 4 ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.map, FPC.U]
    · decide +kernel
  · refine count_rat (!![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1/3; 0, 0, 1/3, 1]) _ ?_ 6 ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.map, FPC.V]
    · decide +kernel

end FixedPoints.Proofs.FPC.exact_permutation_orbit_counts
