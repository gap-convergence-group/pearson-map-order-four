import FixedPoints.Defs
open Matrix Filter Topology
open scoped MatrixOrder
open FixedPoints
namespace FixedPoints.Proofs.posEq_existsUnique

open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {m : ℕ}
abbrev CM (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
noncomputable local instance : CStarAlgebra (CM m) where

lemma sqrt_smul (A : CM m) (hA : 0 ≤ A) (t : ℝ) (ht : 0 ≤ t) :
    CFC.sqrt (t • A) = Real.sqrt t • CFC.sqrt A := by
  apply CFC.sqrt_unique
  · rw [smul_mul_smul_comm, CFC.sqrt_mul_sqrt_self A hA, Real.mul_self_sqrt ht]
  · exact smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _)

lemma sqrt_scalar (t : ℝ) (ht : 0 ≤ t) :
    CFC.sqrt (t • (1 : CM m)) = Real.sqrt t • (1 : CM m) := by
  rw [sqrt_smul (1 : CM m) zero_le_one _ ht, CFC.sqrt_one]

lemma scalar_lower [NeZero m] (A : CM m) (hA : A.PosDef) :
    ∃ a : ℝ, 0 < a ∧ a • (1 : CM m) ≤ A := by
  obtain ⟨a, ha, hb⟩ := (CFC.exists_pos_algebraMap_le_iff A hA.isHermitian.isSelfAdjoint).mpr
    (fun _ hx => hA.isStrictlyPositive.spectrum_pos hx)
  exact ⟨a, ha, by simpa only [Algebra.algebraMap_eq_smul_one] using hb⟩

lemma scalar_upper (A : CM m) (hA : 0 ≤ A) : A ≤ ‖A‖ • (1 : CM m) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (IsSelfAdjoint.of_nonneg hA).le_algebraMap_norm_self

lemma compact_interval (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsCompact (Set.Icc (a • (1 : CM m)) (b • (1 : CM m))) := by
  apply (isCompact_closedBall (0 : CM m) b).of_isClosed_subset isClosed_Icc
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap X hb
    ((smul_nonneg ha zero_le_one).trans hX.1)).mpr
  simpa only [Algebra.algebraMap_eq_smul_one] using hX.2

noncomputable def step (B X : CM m) : CM m := CFC.sqrt (B * X * star B)

lemma step_mono (B : CM m) : Monotone (step B) := by
  intro X Y h
  exact CFC.monotone_sqrt (star_right_conjugate_le_conjugate h B)

lemma step_smul (B X : CM m) (hX : 0 ≤ X) (t : ℝ) (ht : 0 ≤ t) :
    step B (t • X) = Real.sqrt t • step B X := by
  simp only [step, mul_smul_comm, smul_mul_assoc]
  exact sqrt_smul _ (star_right_conjugate_nonneg hX B) _ ht

lemma trace_strict (X Y : CM m) (hXY : X ≤ Y) (htr : Y.trace.re ≤ X.trace.re) : X = Y := by
  have hpos : (Y - X).PosSemidef := (sub_nonneg.mpr hXY).posSemidef
  have hn := Complex.nonneg_iff.mp hpos.trace_nonneg
  have hz : (Y-X).trace = 0 := by
    apply Complex.ext
    · simp only [trace_sub, Complex.sub_re, Complex.zero_re] at *
      linarith [hn.1]
    · exact hn.2.symm
  exact (sub_eq_zero.mp (hpos.trace_eq_zero_iff.mp hz)).symm

lemma exists_step [NeZero m] (B : CM m) (hB : IsUnit B) :
    ∃ X : CM m, X.PosDef ∧ step B X = X := by
  have hH : (B * star B).PosDef := by
    apply Matrix.isStrictlyPositive_iff_posDef.mp
    exact (hB.mul hB.star).isStrictlyPositive (mul_star_self_nonneg B)
  obtain ⟨a, ha, hlow⟩ := scalar_lower _ hH
  let b : ℝ := max a ‖B * star B‖
  have hab : a ≤ b := le_max_left ..
  have hb : 0 ≤ b := ha.le.trans hab
  have hupp : B * star B ≤ b • (1 : CM m) :=
    (scalar_upper _ hH.posSemidef.nonneg).trans
      (smul_le_smul_of_nonneg_right (le_max_right ..) zero_le_one)
  have hlo : a • (1 : CM m) ≤ step B (a • 1) := by
    have h := CFC.monotone_sqrt (smul_le_smul_of_nonneg_left hlow ha.le)
    simp only [step, mul_smul_comm, smul_mul_assoc, mul_one]
    refine le_trans ?_ h
    rw [smul_smul, ← pow_two, sqrt_scalar _ (sq_nonneg a), Real.sqrt_sq ha.le]
  have hhi : step B (b • (1 : CM m)) ≤ b • 1 := by
    have h := CFC.monotone_sqrt (smul_le_smul_of_nonneg_left hupp hb)
    simp only [step, mul_smul_comm, smul_mul_assoc, mul_one]
    refine le_trans h ?_
    rw [smul_smul, ← pow_two, sqrt_scalar _ (sq_nonneg b), Real.sqrt_sq hb]
  let I := Set.Icc (a • (1 : CM m)) (b • 1)
  have hmap : Set.MapsTo (step B) I I := fun X hX =>
    ⟨hlo.trans (step_mono B hX.1), (step_mono B hX.2).trans hhi⟩
  have hcont : ContinuousOn (step B) I := by
    apply CFC.continuousOn_sqrt.comp (by fun_prop)
    intro X hX
    exact star_right_conjugate_nonneg ((smul_nonneg ha.le zero_le_one).trans hX.1) B
  let S := {X : CM m | X ∈ I ∧ X ≤ step B X}
  have hcompact : IsCompact S := by
    apply (compact_interval a b ha.le hb).of_isClosed_subset
    · exact isClosed_Icc.isClosed_le continuousOn_id hcont
    · exact fun _ h => h.1
  have hne : S.Nonempty := ⟨a • 1, ⟨le_rfl,
    smul_le_smul_of_nonneg_right hab zero_le_one⟩, hlo⟩
  obtain ⟨X, hXS, hmax⟩ := hcompact.exists_isMaxOn hne
    (show ContinuousOn (fun X : CM m => X.trace.re) S by fun_prop)
  have hfS : step B X ∈ S := ⟨hmap hXS.1, step_mono B hXS.2⟩
  refine ⟨X, ?_, (trace_strict X (step B X) hXS.2 (hmax hfS)).symm⟩
  exact (((Matrix.PosDef.one : (1 : CM m).PosDef).smul ha).isStrictlyPositive.of_le hXS.1.1).posDef

lemma step_fixed_le [NeZero m] (B X Y : CM m)
    (hX : X.PosDef) (hY : Y.PosDef) (hfX : step B X = X) (hfY : step B Y = Y) : X ≤ Y := by
  obtain ⟨a, ha, hYa⟩ := scalar_lower Y hY
  let t : ℝ := max 1 (‖X‖ / a)
  have ht : 1 ≤ t := le_max_left ..
  have hta : ‖X‖ ≤ t * a := (div_le_iff₀ ha).mp (le_max_right ..)
  have htpos : 0 ≤ t := zero_le_one.trans ht
  have hXY : X ≤ t • Y := calc
    X ≤ ‖X‖ • (1 : CM m) := scalar_upper _ hX.posSemidef.nonneg
    _ ≤ (t * a) • (1 : CM m) := smul_le_smul_of_nonneg_right hta zero_le_one
    _ = t • (a • (1 : CM m)) := (smul_smul ..).symm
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
    have h := step_mono B hs.2
    rwa [hfX, step_smul B Y hY.posSemidef.nonneg s hs0, hfY] at h
  have hsqrt1 : 1 ≤ Real.sqrt s := by
    simpa using Real.sqrt_le_sqrt hs1
  have hsqrts : Real.sqrt s ≤ s := by
    nlinarith [Real.sq_sqrt hs0]
  have hssqrt : s ≤ Real.sqrt s := hmin
    ⟨⟨hsqrt1, hsqrts.trans hs.1.2⟩, hshrink⟩
  have hs_eq : s = 1 := by
    have hsq := Real.sq_sqrt hs0
    nlinarith
  simpa [hs_eq] using hs.2

lemma step_unique [NeZero m] (B X Y : CM m)
    (hX : X.PosDef) (hY : Y.PosDef) (hfX : step B X = X) (hfY : step B Y = Y) : X = Y :=
  le_antisymm (step_fixed_le B X Y hX hY hfX hfY) (step_fixed_le B Y X hY hX hfY hfX)


abbrev RM (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def liftR : RM m →+* CM m := Complex.ofRealHom.mapMatrix

def conjM : CM m →+* CM m := (starRingEnd ℂ).mapMatrix

lemma liftR_star (X : RM m) : liftR (star X) = star (liftR X) := by
  ext i j
  simp [liftR, star_apply]

lemma conjM_star (X : CM m) : conjM (star X) = star (conjM X) := by
  ext i j
  simp [conjM, star_apply]

lemma liftR_injective : Function.Injective (liftR : RM m → CM m) :=
  Matrix.map_injective Complex.ofReal_injective

lemma liftR_nonneg (X : RM m) (hX : 0 ≤ X) : 0 ≤ liftR X := by
  obtain ⟨Z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  rw [map_mul, liftR_star]
  exact star_mul_self_nonneg _

lemma liftR_posDef (X : RM m) (hX : X.PosDef) : (liftR X).PosDef :=
  (liftR_nonneg X hX.posSemidef.nonneg).posSemidef.posDef_iff_isUnit.mpr
    (hX.isUnit.map liftR)

lemma conjM_posDef (X : CM m) (hX : X.PosDef) : (conjM X).PosDef := by
  have hn : 0 ≤ conjM X := by
    obtain ⟨Z, hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.posSemidef.nonneg
    rw [hZ, map_mul, conjM_star]
    exact star_mul_self_nonneg _
  exact hn.posSemidef.posDef_iff_isUnit.mpr (hX.isUnit.map conjM)

lemma liftR_posDef_back (X : RM m) (hX : (liftR X).PosDef) : X.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply liftR_injective
    change liftR (star X) = liftR X
    rw [liftR_star]
    exact hX.isHermitian
  · intro v hv
    have hvc : (fun i => (v i : ℂ)) ≠ 0 := by
      intro h
      apply hv
      funext i
      have hi := congrFun h i
      simpa using hi
    have h := hX.dotProduct_mulVec_pos hvc
    have heq : (star (fun i => (v i : ℂ)) ⬝ᵥ (liftR X) *ᵥ (fun i => (v i : ℂ))) =
        ((star v ⬝ᵥ X *ᵥ v : ℝ) : ℂ) := by
      simp [dotProduct, mulVec, liftR, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [heq] at h
    exact (Complex.pos_iff.mp h).1

lemma exists_real_square [NeZero m] (B : RM m) (hB : IsUnit B) :
    ∃! X : RM m, X.PosDef ∧ X * X = B * X * star B := by
  obtain ⟨Y, hY, hfY⟩ := exists_step (liftR B) (hB.map liftR)
  have hsqY : Y * Y = liftR B * Y * star (liftR B) :=
    (CFC.sqrt_eq_iff _ _ (star_right_conjugate_nonneg hY.posSemidef.nonneg _) hY.posSemidef.nonneg).mp hfY
  have hcB : conjM (liftR B) = liftR B := by ext i j; simp [conjM, liftR]
  have hsqC : conjM Y * conjM Y = liftR B * conjM Y * star (liftR B) := by
    have h := congrArg conjM hsqY
    simpa only [map_mul, conjM_star, hcB] using h
  have hCY := conjM_posDef Y hY
  have hCYeq : conjM Y = Y := step_unique (liftR B) (conjM Y) Y hCY hY
    (CFC.sqrt_unique hsqC hCY.posSemidef.nonneg) hfY
  let X : RM m := Y.map Complex.re
  have hXY : liftR X = Y := by
    ext i j
    have h := congrFun (congrFun hCYeq i) j
    have him : (Y i j).im = 0 := by
      have := congrArg Complex.im h
      simp [conjM] at this
      linarith
    apply Complex.ext <;> simp [liftR, X, him]
  have hX : X.PosDef := liftR_posDef_back X (hXY ▸ hY)
  have hsqX : X * X = B * X * star B := by
    apply liftR_injective
    simpa only [map_mul, liftR_star, hXY] using hsqY
  refine ⟨X, ⟨hX, hsqX⟩, ?_⟩
  intro Z hZ
  apply liftR_injective
  rw [hXY]
  apply step_unique (liftR B) (liftR Z) Y (liftR_posDef Z hZ.1) hY
    (CFC.sqrt_unique ?_ (liftR_nonneg Z hZ.1.posSemidef.nonneg)) hfY
  simpa only [map_mul, liftR_star] using congrArg liftR hZ.2

theorem solution :
    ∀ {m : ℕ} (K E : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef) (hE : E.PosDef), ∃! G : Matrix (Fin m) (Fin m) ℝ, G.PosDef ∧ G * K * G = E * G * E := by
  intro m K E hK hE
  by_cases hm : m = 0
  · subst m
    exact ⟨K, ⟨hK, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  letI : NeZero m := ⟨hm⟩
  let L := CFC.sqrt K
  have hL : L.PosDef := hK.isStrictlyPositive.sqrt.posDef
  letI : Invertible L := hL.isUnit.invertible
  have hLL : L * L = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hsL : star L = L := hL.isHermitian
  have hsLi : star L⁻¹ = L⁻¹ := hL.inv.isHermitian
  have hsE : star E = E := hE.isHermitian
  let B := L * E * L⁻¹
  have hB : IsUnit B := (hL.isUnit.mul hE.isUnit).mul hL.inv.isUnit
  obtain ⟨X, hX, huniq⟩ := exists_real_square B hB
  have hequiv (Z : RM m) : Z * K * Z = E * Z * E ↔
      (L * Z * L) * (L * Z * L) = B * (L * Z * L) * star B := by
    constructor
    · intro h
      have he := congrArg (fun W => L * W * L) h
      simpa [B, Matrix.star_mul, hsL, hsLi, hsE, ← hLL, mul_assoc] using he
    · intro h
      have he := congrArg (fun W => L⁻¹ * W * L⁻¹) h
      simpa [B, Matrix.star_mul, hsL, hsLi, hsE, ← hLL, mul_assoc] using he
  let G := L⁻¹ * X * L⁻¹
  have hG : G.PosDef := by
    have h := hL.inv.isUnit.posDef_star_right_conjugate_iff.mpr hX.1
    simpa only [hsLi] using h
  have hGX : L * G * L = X := by simp [G, mul_assoc]
  refine ⟨G, ⟨hG, (hequiv G).mpr ?_⟩, ?_⟩
  · simpa only [hGX] using hX.2
  · intro Z hZ
    have hZpos : (L * Z * L).PosDef := by
      have h := hL.isUnit.posDef_star_right_conjugate_iff.mpr hZ.1
      simpa only [hsL] using h
    have hz := huniq (L * Z * L) ⟨hZpos, (hequiv Z).mp hZ.2⟩
    apply hL.isUnit.mul_left_cancel
    apply hL.isUnit.mul_right_cancel
    exact hz.trans hGX.symm

end FixedPoints.Proofs.posEq_existsUnique
