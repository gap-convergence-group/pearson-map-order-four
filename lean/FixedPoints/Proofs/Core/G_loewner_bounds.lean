import FixedPoints.Defs
import FixedPoints.Cards.posEq_existsUnique
import FixedPoints.Cards.posEq_construction
open Matrix
open scoped MatrixOrder
open FixedPoints.Core
namespace FixedPoints.Proofs.Core.G_loewner_bounds

open Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
open FixedPoints.Proofs.posEq_construction

variable {m : ℕ}
noncomputable local instance : CStarAlgebra (Matrix (Fin m) (Fin m) ℂ) where
local instance real_orderClosed : OrderClosedTopology (Matrix (Fin m) (Fin m) ℝ) where
  isClosed_le' := by
    have hc : Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ => (cm p.1, cm p.2)) :=
      (continuous_cm.comp continuous_fst).prodMk (continuous_cm.comp continuous_snd)
    simpa only [Set.preimage_setOf_eq, cm_le_iff] using
      (isClosed_le continuous_fst continuous_snd).preimage hc

lemma compare [NeZero m] (B X Y : Matrix (Fin m) (Fin m) ℝ)
    (hX : X.PosDef) (hY : Y.PosDef) (hfX : X ≤ step B X) (hfY : step B Y ≤ Y) : X ≤ Y := by
  obtain ⟨a, b, ha, _, _, hYa, _⟩ := scalar_bounds Y hY
  obtain ⟨c, d, _, _, hd, _, hXd⟩ := scalar_bounds X hX
  let t : ℝ := max 1 (d / a)
  have ht : 1 ≤ t := le_max_left ..
  have hta : d ≤ t * a := (div_le_iff₀ ha).mp (le_max_right ..)
  have htpos : 0 ≤ t := zero_le_one.trans ht
  have hXY : X ≤ t • Y := calc
    X ≤ d • (1 : Matrix (Fin m) (Fin m) ℝ) := hXd
    _ ≤ (t * a) • (1 : Matrix (Fin m) (Fin m) ℝ) := smul_le_smul_of_nonneg_right hta zero_le_one
    _ = t • (a • (1 : Matrix (Fin m) (Fin m) ℝ)) := (smul_smul ..).symm
    _ ≤ t • Y := smul_le_smul_of_nonneg_left hYa htpos
  let S := {s : ℝ | s ∈ Set.Icc 1 t ∧ X ≤ s • Y}
  have hclosed : IsClosed {s : ℝ | X ≤ s • Y} :=
    isClosed_le continuous_const (continuous_id.smul continuous_const)
  have hcomp : IsCompact S := (isCompact_Icc (a := (1 : ℝ)) (b := t)).of_isClosed_subset
    (isClosed_Icc.inter hclosed) (fun _ h => h.1)
  obtain ⟨s, hs, hmin⟩ := hcomp.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, hXY⟩
  have hs1 : 1 ≤ s := hs.1.1
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hshrink : X ≤ Real.sqrt s • Y := by
    have h := step_mono B hX.posSemidef.nonneg hs.2
    rw [step_smul B Y hY.posSemidef.nonneg s hs0] at h
    exact hfX.trans (h.trans (smul_le_smul_of_nonneg_left hfY (Real.sqrt_nonneg _)))
  have hsqrt1 : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs1
  have hsqrts : Real.sqrt s ≤ s := by nlinarith [Real.sq_sqrt hs0]
  have hssqrt : s ≤ Real.sqrt s := hmin ⟨⟨hsqrt1, hsqrts.trans hs.1.2⟩, hshrink⟩
  have hs_eq : s = 1 := by nlinarith [Real.sq_sqrt hs0]
  simpa [hs_eq] using hs.2

lemma riccati_compare [NeZero m] (K E X Y : Matrix (Fin m) (Fin m) ℝ)
    (hK : K.PosDef) (hE : E.PosDef) (hX : X.PosDef) (hY : Y.PosDef)
    (hx : X * K * X ≤ E * X * E) (hy : E * Y * E ≤ Y * K * Y) : X ≤ Y := by
  let L := CFC.sqrt K
  have hL : L.PosDef := hK.isStrictlyPositive.sqrt.posDef
  letI : Invertible L := hL.isUnit.invertible
  have hLL : L * L = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hsL : star L = L := hL.isHermitian
  have hsLi : star L⁻¹ = L⁻¹ := hL.inv.isHermitian
  have hsE : star E = E := hE.isHermitian
  let B := L * E * L⁻¹
  have hcong (Z : Matrix (Fin m) (Fin m) ℝ) :
      B * (L * Z * L) * Bᵀ = L * (E * Z * E) * L := by
    change B * (L * Z * L) * star B = _
    simp [B, Matrix.star_mul, hsLi, hsL, hsE, mul_assoc]
  have hpos (Z : Matrix (Fin m) (Fin m) ℝ) (hZ : Z.PosDef) : (L * Z * L).PosDef := by
    have h := hL.isUnit.posDef_star_right_conjugate_iff.mpr hZ
    simpa only [hsL] using h
  have hsq (Z : Matrix (Fin m) (Fin m) ℝ) :
      (L * Z * L) * (L * Z * L) = L * (Z * K * Z) * L := by
    simp only [← hLL, mul_assoc]
  have hleft : L * X * L ≤ step B (L * X * L) := by
    have h := star_right_conjugate_le_conjugate hx L
    rw [hsL, ← hsq, ← hcong] at h
    have hroot := real_sqrt_mono ((show IsSelfAdjoint (L * X * L) from (hpos X hX).isHermitian).mul_self_nonneg) h
    rw [CFC.sqrt_mul_self _ (hpos X hX).posSemidef.nonneg] at hroot
    exact hroot
  have hright : step B (L * Y * L) ≤ L * Y * L := by
    have h := star_right_conjugate_le_conjugate hy L
    rw [hsL, ← hsq, ← hcong] at h
    have hroot := real_sqrt_mono (congr_nonneg B (hpos Y hY).posSemidef.nonneg) h
    rw [CFC.sqrt_mul_self _ (hpos Y hY).posSemidef.nonneg] at hroot
    exact hroot
  have h := compare B _ _ (hpos X hX) (hpos Y hY) hleft hright
  have hi := star_right_conjugate_le_conjugate h L⁻¹
  simpa [hsLi, mul_assoc] using hi
lemma kernel_bounds (p : ℕ) (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    (hs : (∑ i, t i) < (p : ℝ)) :
    0 < eps p t ∧ (K0 p t).PosDef ∧
    eps p t • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ K0 p t ∧ K0 p t ≤ 1 := by
  have hp : (0 : ℝ) < p := lt_of_le_of_lt (Finset.sum_nonneg (fun i _ => (ht i).le)) hs
  have he : 0 < eps p t := by
    unfold eps
    have h := (div_lt_one hp).mpr hs
    linarith
  have hv : (vecMulVec (q t) (q t)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (q t)
  have hk : (K0 p t).IsHermitian := by
    exact Matrix.isHermitian_one.sub (hv.smul (le_of_lt (one_div_pos.mpr hp))).isHermitian
  have hu : K0 p t ≤ 1 := by
    have h := hv.smul (le_of_lt (one_div_pos.mpr hp))
    simpa only [Matrix.le_iff, K0, K, sub_sub_cancel] using h
  have hl : eps p t • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ K0 p t := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact hk.sub ((Matrix.PosDef.one (n := Fin m) (R := ℝ)).smul he).isHermitian
    · intro x
      have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (q t) x
      have hq : (∑ i, q t i ^ 2) = ∑ i, t i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Real.sq_sqrt (ht i).le
      rw [hq] at hc
      have hdiv := div_nonneg (sub_nonneg.mpr hc) hp.le
      simp only [K0, K, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
        vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      rw [dotProduct_comm x (q t)]
      dsimp [eps]
      simp only [dotProduct, ← pow_two] at *
      convert hdiv using 1
      ring
  have hpd : (K0 p t).PosDef := by
    have h := (Matrix.PosDef.one (n := Fin m) (R := ℝ)).smul he
    simpa only [add_sub_cancel] using h.add_posSemidef hl
  exact ⟨he, hpd, hl, hu⟩

theorem solution :
    ∀ {m : ℕ} (p : ℕ) (t α : Fin m → ℝ),
  (∀ a, 0 < t a) →
  (∑ a, t a) < (p : ℝ) →
  (∀ a, 0 < α a) →
  Matrix.diagonal α ≤ Core.G (Core.K0 p t) α ∧
    Core.G (Core.K0 p t) α ≤ (Core.eps p t)⁻¹ • Matrix.diagonal α := by
  intro m p t α ht hs hα
  by_cases hm : m = 0
  · subst m
    constructor <;> exact le_of_eq (Subsingleton.elim _ _)
  letI : NeZero m := ⟨hm⟩
  obtain ⟨he, hK, hlo, hhi⟩ := kernel_bounds p t ht hs
  let A := Matrix.diagonal α
  let E := FixedPoints.Core.E α
  let K := K0 p t
  let X := FixedPoints.Core.G K α
  have hA : A.PosDef := Matrix.PosDef.diagonal hα
  have hE : E.PosDef := Matrix.PosDef.diagonal (fun i => Real.sqrt_pos.mpr (hα i))
  have hEE : E * E = A := by
    dsimp [E, FixedPoints.Core.E, A]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hα i).le
  have hEA : E * A * E = A * A := by
    rw [← hEE]
    simp only [mul_assoc]
  have hex := FixedPoints.posEq_existsUnique K E hK hE
  have hX : X.PosDef ∧ X * K * X = E * X * E := by
    dsimp [X, FixedPoints.Core.G]
    rw [dif_pos hex]
    exact Classical.choose_spec hex.exists
  have hsA : star A = A := hA.isHermitian
  have hsub : A * K * A ≤ E * A * E := by
    rw [hEA]
    have h := star_right_conjugate_le_conjugate hhi A
    simpa only [hsA, mul_one] using h
  let r := (eps p t)⁻¹
  let U := r • A
  have hr : 0 < r := inv_pos.mpr he
  have hU : U.PosDef := hA.smul hr
  have hlow : eps p t • (A * A) ≤ A * K * A := by
    have h := star_right_conjugate_le_conjugate hlo A
    simpa only [hsA, mul_smul_comm, smul_mul_assoc, mul_one] using h
  have hsup : E * U * E ≤ U * K * U := calc
    E * U * E = r • (A * A) := by
      simp only [U, mul_smul_comm, smul_mul_assoc, hEA]
    _ = (r * r) • (eps p t • (A * A)) := by
      rw [smul_smul]
      congr 1
      dsimp [r]
      field_simp
    _ ≤ (r * r) • (A * K * A) :=
      smul_le_smul_of_nonneg_left hlow (mul_nonneg hr.le hr.le)
    _ = U * K * U := by
      simp only [U, smul_mul_assoc, mul_smul_comm, smul_smul]
  exact ⟨riccati_compare K E A X hK hE hA hX.1 hsub hX.2.ge,
    riccati_compare K E X U hK hE hX.1 hU hX.2.le hsup⟩

end FixedPoints.Proofs.Core.G_loewner_bounds
