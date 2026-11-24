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
import FixedPoints.Cards.GC4.only_rank_three_limits_antipodal_sector
import FixedPoints.Helpers.N4.Coord
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.antipodal_pair_rank_three_limit_iff

open Matrix

private lemma update_form (a b c : ℝ)
    (hd : ∀ i, pearson (antipodalForm a b c) i i = 1) :
    ∃ x y z, pearson (antipodalForm a b c) = antipodalForm x y z := by
  let A := antipodalForm a b c
  let S := A * H 4 * A
  let B := pearson A
  have ha : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hrow : ∀ j, A 1 j = -A 0 j := by
    intro j
    fin_cases j <;> simp [A, antipodalForm]
  have hcol : ∀ i, A i 1 = -A i 0 := by
    intro i
    fin_cases i <;> simp [A, antipodalForm]
  have hrH (j) : (A * H 4) 1 j = -(A * H 4) 0 j := by
    simp only [Matrix.mul_apply, hrow, neg_mul, Finset.sum_neg_distrib]
  have hr (j) : S 1 j = -S 0 j := by
    simp only [S, Matrix.mul_apply (M := A * H 4) (N := A), hrH, neg_mul, Finset.sum_neg_distrib]
  have hc (i) : S i 1 = -S i 0 := by
    simp only [S, Matrix.mul_apply (M := A * H 4) (N := A), hcol, mul_neg, Finset.sum_neg_distrib]
  have hl : rowLen A 1 = rowLen A 0 := by
    change Real.sqrt (S 1 1) = Real.sqrt (S 0 0)
    rw [hr, hc, neg_neg]
  have hb (j) : B 1 j = -B 0 j := by
    rw [show B = pearson A from rfl, Helpers.N4Coord.pearson_entry,
      Helpers.N4Coord.pearson_entry, hl]
    change S 1 j / _ = -(S 0 j / _)
    rw [hr, neg_div]
  have hs (i j : Fin 4) : B j i = B i j :=
    congrFun (congrFun (Helpers.N4Coord.pearson_symm A ha).eq i) j
  have h10 : B 1 0 = -1 := (hb 0).trans (congrArg Neg.neg (hd 0))
  refine ⟨B 0 2, B 0 3, B 2 3, ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact hd 0
  · exact (hs 1 0).trans h10
  · rfl
  · rfl
  · exact h10
  · exact hd 1
  · exact hb 2
  · exact hb 3
  · exact hs 0 2
  · exact (hs 1 2).trans (hb 2)
  · exact hd 2
  · rfl
  · exact hs 0 3
  · exact (hs 1 3).trans (hb 3)
  · exact hs 2 3
  · exact hd 3

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  R 0 ∈ GC4.antipodalSector →
  Filter.Tendsto R Filter.atTop (nhds L) →
  (L.rank = 3 ↔ R 0 ∈ FPC.Orb FPC.V) ∧
    (R 0 ∈ FPC.Orb FPC.V → ∀ k : ℕ, R k = R 0) := by
  intro R L hlegal hzero hlim
  have hall (k : ℕ) : R k ∈ antipodalSector := by
    induction k with
    | zero => exact hzero
    | succ k ih =>
      obtain ⟨_, a, b, c, π, hπ⟩ := ih
      have heq : R (k + 1) = (pearson (antipodalForm a b c)).submatrix π π := by
        rw [hlegal.2, hπ, Helpers.N4Coord.pearson_perm]
      have hd := (hlegal.1 (k + 1)).2.1
      obtain ⟨x, y, z, hxyz⟩ := update_form a b c (fun i => by
        simpa [heq, Matrix.submatrix_apply] using hd (π.symm i))
      exact ⟨⟨(hlegal.1 _).1, hd⟩, x, y, z, π, by rw [heq, hxyz]⟩
  obtain ⟨hiff, hstat⟩ := GC4.only_rank_three_limits_antipodal_sector R hlegal hall
  refine ⟨⟨fun hr => hiff.mp ⟨L, hlim, hr⟩, ?_⟩, hstat⟩
  intro hV
  obtain ⟨L', hlim', hr⟩ := hiff.mpr hV
  exact tendsto_nhds_unique hlim' hlim ▸ hr

end FixedPoints.Proofs.GC4.antipodal_pair_rank_three_limit_iff
