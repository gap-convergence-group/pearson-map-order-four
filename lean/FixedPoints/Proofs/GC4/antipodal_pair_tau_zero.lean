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
import FixedPoints.Cards.GC4.invariant_axis
import FixedPoints.Helpers.N4.Coord
import FixedPoints.Helpers.N4.CurveCover
import FixedPoints.Cards.FPC.rank_cardinality_continuous_family
import FixedPoints.Cards.FPC.six_orthogonal_repeated_point_fixed_points
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.antipodal_pair_tau_zero

open Matrix Filter

private lemma axis_bounds {c : ℝ} (h : (GC4.antipodalForm 0 0 c).PosSemidef) :
    -1 ≤ c ∧ c ≤ 1 := by
  have hd := (h.submatrix (![2, 3] : Fin 2 → Fin 4)).det_nonneg
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ 1 * 1 - c * c at hd
  constructor
  · nlinarith [sq_nonneg (c + 1)]
  · nlinarith [sq_nonneg (c - 1)]

private lemma undo_perm (M : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) :
    (M.submatrix π π).submatrix π.symm π.symm = M := by
  ext i j
  simp [Matrix.submatrix_apply]

private lemma square_mem (π : Equiv.Perm (Fin 4)) :
    (GC4.antipodalForm 0 0 (-1)).submatrix π π ∈ FPC.A := by
  let s := Real.sqrt (1 / 2 : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hroot : Real.sqrt (12 - 8 * s ^ 2) = 4 * s := by
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).mpr
    nlinarith
  have hc := Helpers.N4CurveCover.R_eq_curve_of_parameters s 0 s hs
    (by nlinarith) (by simp) (by rw [hroot]; ring)
  obtain ⟨σ, hσ⟩ := (GC4.invariant_axis 0 (by norm_num) (by norm_num)).2.2.2.2.2.2.2
  refine ⟨s, ⟨?_, ?_⟩, π.trans σ, ?_⟩
  · nlinarith [mul_nonneg hs (show 0 ≤ (1/3 : ℝ) + s by positivity),
      sq_nonneg (s - 1 / 3)]
  · nlinarith [sq_nonneg (s - 1)]
  · rw [hc, hσ]
    rfl

private lemma square_config (π : Equiv.Perm (Fin 4)) :
    GC4.IsSquareConfig ((GC4.antipodalForm 0 0 (-1)).submatrix π π) := by
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![0, 1]
  have h : GC4.antipodalForm 0 0 (-1) = GC4.gramOf ![u, -u, v, -v] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [GC4.antipodalForm, GC4.gramOf, u, v, dotProduct, Fin.sum_univ_succ]
  refine ⟨2, u, v, ?_, ?_, ?_, π, by rw [h]⟩ <;>
    norm_num [u, v, dotProduct, Fin.sum_univ_succ]

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) (a₀ b₀ c₀ : ℝ),
  GC4.IsLegalOrbit R →
  R 0 ∈ GC4.antipodalSector →
  (R 0).submatrix π π = GC4.antipodalForm a₀ b₀ c₀ →
  GC4.antipodalMax a₀ b₀ = 0 →
  (∀ k : ℕ, GC4.antipodalMax (R k (π 0) (π 2)) (R k (π 0) (π 3)) = 0) ∧
  (c₀ < 1 / 3 →
    ∃ L ∈ FixedPointSet 4,
      Filter.Tendsto R Filter.atTop (nhds L) ∧
        L.submatrix π π = GC4.antipodalForm 0 0 (-1) ∧
        GC4.IsSquareConfig L ∧ L ∈ FPC.A ∧ L.rank = 2) ∧
  (c₀ = 1 / 3 →
    R 0 ∈ FPC.Orb FPC.V ∧ GC4.IsStationary R ∧ (∀ k : ℕ, R k = R 0)) ∧
  (c₀ > 1 / 3 →
    ∃ L ∈ FixedPointSet 4,
      Filter.Tendsto R Filter.atTop (nhds L) ∧
        L.submatrix π π = GC4.antipodalForm 0 0 1 ∧ L ∈ FPC.Orb FPC.Q) := by
  intro R π a b c hR _ h0 hz
  change max |a| |b| = 0 at hz
  have hab := max_le_iff.mp hz.le
  have ha := abs_eq_zero.mp (le_antisymm hab.1 (abs_nonneg a))
  have hb := abs_eq_zero.mp (le_antisymm hab.2 (abs_nonneg b))
  subst a
  subst b
  let T := fun k : ℕ => (R k).submatrix π π
  have hT : GC4.IsLegalOrbit T := by
    constructor
    · intro k
      refine ⟨(hR.1 k).1.submatrix π, fun i => (hR.1 k).2.1 (π i), ?_⟩
      intro he
      apply (hR.1 k).2.2
      rw [← undo_perm (R k) π, show (R k).submatrix π π = onesMat 4 from he]
      rfl
    · intro k
      change (R (k+1)).submatrix π π = pearson ((R k).submatrix π π)
      rw [hR.2 k, Helpers.N4Coord.pearson_perm]
  have hstart : T 0 = GC4.antipodalForm 0 0 c := h0
  have bounds {k : ℕ} {d : ℝ} (hd : T k = GC4.antipodalForm 0 0 d) :
      -1 ≤ d ∧ d ≤ 1 := axis_bounds (hd ▸ (hT.1 k).1)
  have hc := bounds hstart
  obtain ⟨_, step, _, lower, upper, eqV, eqQ, _⟩ := GC4.invariant_axis c hc.1 hc.2
  have back {L : Matrix (Fin 4) (Fin 4) ℝ} (ht : Tendsto T atTop (nhds L)) :
      Tendsto R atTop (nhds (L.submatrix π.symm π.symm)) := by
    have cont : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.submatrix π.symm π.symm) :=
      continuous_id.matrix_submatrix _ _
    simpa only [Function.comp_apply, Function.comp_def, T, undo_perm] using (cont.tendsto L).comp ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have forms (k : ℕ) : ∃ d, T k = GC4.antipodalForm 0 0 d := by
      induction k with
      | zero => exact ⟨c, hstart⟩
      | succ k ih =>
        obtain ⟨d, hd⟩ := ih
        have hbd := bounds hd
        rw [hT.2 k, hd]
        exact ⟨_, (GC4.invariant_axis d hbd.1 hbd.2).2.1⟩
    intro k
    obtain ⟨d, hd⟩ := forms k
    change GC4.antipodalMax (T k 0 2) (T k 0 3) = 0
    rw [hd]
    change max |(0 : ℝ)| |0| = 0
    simp
  · intro hlt
    let L := (GC4.antipodalForm 0 0 (-1)).submatrix π.symm π.symm
    have hA := square_mem π.symm
    have info := (FPC.rank_cardinality_continuous_family (by decide)).2 L hA
    exact ⟨L, info.2.1, back (lower hc.1 hlt T hT hstart),
      undo_perm _ π.symm, square_config π.symm, hA, info.1⟩
  · intro he
    subst c
    have fixed : pearson (T 0) = T 0 := by
      rw [hstart, step]
      norm_num
    have same (k : ℕ) : T k = T 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [hT.2 k, ih, fixed]
    have orig (k : ℕ) : R k = R 0 := by
      simpa [T, undo_perm] using congrArg
        (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.submatrix π.symm π.symm) (same k)
    refine ⟨⟨π.symm, ?_⟩, fun k => (orig (k+1)).trans (orig k).symm, orig⟩
    rw [← undo_perm (R 0) π, h0, eqV]
  · intro hgt
    let L := (GC4.antipodalForm 0 0 1).submatrix π.symm π.symm
    have horb : L ∈ FPC.Orb FPC.Q := ⟨π.symm, by simp [L, eqQ]⟩
    exact ⟨L, ((FPC.six_orthogonal_repeated_point_fixed_points (by decide)).2 L horb).1,
      back (upper hgt hc.2 T hT hstart), undo_perm _ π.symm, horb⟩

end FixedPoints.Proofs.GC4.antipodal_pair_tau_zero
