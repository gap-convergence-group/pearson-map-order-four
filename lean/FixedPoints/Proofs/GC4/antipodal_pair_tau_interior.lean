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
import FixedPoints.Cards.GC4.m_increases_along_orbit
import FixedPoints.Helpers.N4.Coord
open Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.antipodal_pair_tau_interior

open Matrix FixedPoints.Helpers.N4Coord

private noncomputable def xx (a b : ℝ) := 2 + (3*a^2 - 2*a*b + 3*b^2)/4
private noncomputable def yy (a c : ℝ) := 2*a^2 + (3*c^2 - 2*c + 3)/4
private noncomputable def xy (a b c : ℝ) := ((11-c)*a + (3*c-1)*b)/4
private noncomputable def yz (a b c : ℝ) := 2*a*b + (6*c-1-c^2)/4
private noncomputable def stepA (a b c : ℝ) :=
  xy a b c / (Real.sqrt (xx a b) * Real.sqrt (yy a c))
private noncomputable def stepC (a b c : ℝ) :=
  yz a b c / (Real.sqrt (yy a c) * Real.sqrt (yy b c))

private lemma xx_pos (a b : ℝ) : 0 < xx a b := by
  unfold xx
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a-b)]

private lemma yy_pos (a c : ℝ) : 0 < yy a c := by
  unfold yy
  nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg (c-1)]

private lemma scatter_form (a b c : ℝ) :
    antipodalForm a b c * H 4 * antipodalForm a b c =
    !![xx a b, -xx a b, xy a b c, xy b a c;
       -xx a b, xx a b, -xy a b c, -xy b a c;
       xy a b c, -xy a b c, yy a c, yz a b c;
       xy b a c, -xy b a c, yz a b c, yy b c] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [H, onesMat, antipodalForm, xx, yy, xy, yz] <;> ring

private lemma form_step (a b c : ℝ) :
    pearson (antipodalForm a b c) =
      antipodalForm (stepA a b c) (stepA b a c) (stepC a b c) := by
  have hs : xx b a = xx a b := by unfold xx; ring
  have hx := Real.sq_sqrt (xx_pos a b).le
  have hy := Real.sq_sqrt (yy_pos a c).le
  have hz := Real.sq_sqrt (yy_pos b c).le
  have nx := (Real.sqrt_pos.mpr (xx_pos a b)).ne'
  have ny := (Real.sqrt_pos.mpr (yy_pos a c)).ne'
  have nz := (Real.sqrt_pos.mpr (yy_pos b c)).ne'
  ext i j
  rw [pearson_entry]
  simp only [rowLen, rowLenSq, scatter_form]
  fin_cases i <;> fin_cases j <;>
    simp [antipodalForm, stepA, stepC, hs] <;> field_simp <;>
    nlinarith only [hx, hy, hz]

private lemma stepA_lt (a b c : ℝ) (ha : |a| < 1) : |stepA a b c| < 1 := by
  have hsq : a^2 < 1 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp ha
    nlinarith [mul_pos (by linarith : 0 < 1+a) (by linarith : 0 < 1-a)]
  have hgap : (xy a b c)^2 < xx a b * yy a c := by
    unfold xy xx yy
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hsq), sq_nonneg (c-a*b),
      sq_nonneg (1-a^2-c+a*b), sq_nonneg (b-a*c)]
  have h : (stepA a b c)^2 < 1 := by
    rw [stepA, div_pow, mul_pow, Real.sq_sqrt (xx_pos a b).le, Real.sq_sqrt (yy_pos a c).le]
    exact (div_lt_one (mul_pos (xx_pos a b) (yy_pos a c))).mpr hgap
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (stepA a b c + 1), sq_nonneg (stepA a b c - 1)]

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) (a₀ b₀ c₀ : ℝ),
  GC4.IsLegalOrbit R →
  R 0 ∈ GC4.antipodalSector →
  (R 0).submatrix π π = GC4.antipodalForm a₀ b₀ c₀ →
  0 < GC4.antipodalMax a₀ b₀ →
  GC4.antipodalMax a₀ b₀ < 1 →
  (∀ k : ℕ, GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) <
      GC4.antipodalMax (R (k + 1) (π 0) (π 2)) (R (k + 1) (π 0) (π 3))) ∧
    Filter.Tendsto (fun k => GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)))
      Filter.atTop (nhds (1 : ℝ)) ∧
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
      Filter.Tendsto R Filter.atTop (nhds L) ∧
      (L ∈ FPC.Orb (FPC.W FPC.cStar) ∨ L ∈ GC4.SignFixed) := by
  intro R π a₀ b₀ c₀ hR _ hinit hpos hlt
  let S (k : ℕ) := (R k).submatrix π π
  let a (k : ℕ) := S k 0 2
  let b (k : ℕ) := S k 0 3
  let c (k : ℕ) := S k 2 3
  have init : S 0 = antipodalForm a₀ b₀ c₀ := hinit
  have update (k : ℕ) : S (k+1) = pearson (S k) := by
    simp only [S, hR.2 k, pearson_perm]
  have hzero : antipodalMax (a 0) (b 0) = antipodalMax a₀ b₀ := by
    simp [a, b, init, antipodalForm]
  have shape (k : ℕ) : S k = antipodalForm (a k) (b k) (c k) := by
    induction k with
    | zero => simp [a, b, c, init, antipodalForm]
    | succ k ih =>
      have hn := (update k).trans ((congrArg pearson ih).trans (form_step _ _ _))
      simp [a, b, c, hn, antipodalForm]
  have orb (k : ℕ) : R k ∈ FPC.Orb (antipodalForm (a k) (b k) (c k)) := by
    refine ⟨π.symm, ?_⟩
    rw [← shape]
    ext i j
    simp [S]
  have sector (k : ℕ) : R k ∈ antipodalSector :=
    ⟨⟨(hR.1 k).1, (hR.1 k).2.1⟩, a k, b k, c k, orb k⟩
  have interior (k : ℕ) : antipodalMax (a k) (b k) < 1 := by
    induction k with
    | zero => rwa [hzero]
    | succ k ih =>
      have hn := (update k).trans ((congrArg pearson (shape k)).trans (form_step _ _ _))
      change max |S (k+1) 0 2| |S (k+1) 0 3| < 1
      rw [hn]
      exact max_lt (stepA_lt _ _ _ (max_lt_iff.mp ih).1)
        (stepA_lt _ _ _ (max_lt_iff.mp ih).2)
  have pos0 : 0 < antipodalMax (a 0) (b 0) := hzero.symm ▸ hpos
  have drift (k : ℕ) (hk : 0 < antipodalMax (a k) (b k)) :=
    FixedPoints.GC4.m_increases_along_orbit R hR sector k π _ _ _ (shape k) hk (interior k)
  have positive (k : ℕ) : 0 < antipodalMax (a k) (b k) := by
    induction k with
    | zero => exact pos0
    | succ k ih => exact ih.trans (drift k ih)
  exact ⟨fun k => drift k (positive k),
    FixedPoints.GC4.limits_antipodal_sector_when_m_positive R a b c hR sector orb pos0⟩

end FixedPoints.Proofs.GC4.antipodal_pair_tau_interior
