import FixedPoints.Defs
open Matrix Filter Topology
open scoped MatrixOrder
open FixedPoints
namespace FixedPoints.Proofs.posEq_construction

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {m : ℕ}
noncomputable local instance : CStarAlgebra (Matrix (Fin m) (Fin m) ℂ) where
noncomputable def cm (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofReal
lemma cm_mul (A D : Matrix (Fin m) (Fin m) ℝ) : cm (A * D) = cm A * cm D := by
  exact (Complex.ofRealHom.mapMatrix).map_mul A D
lemma cm_star (A : Matrix (Fin m) (Fin m) ℝ) : cm (star A) = star (cm A) := by
  ext i j
  simp [cm, Matrix.star_apply]
lemma cm_nonneg {A : Matrix (Fin m) (Fin m) ℝ} (h : 0 ≤ A) : 0 ≤ cm A := by
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [cm_mul, cm_star]
  exact star_mul_self_nonneg _
lemma cm_nonneg_iff {A : Matrix (Fin m) (Fin m) ℝ} : 0 ≤ cm A ↔ 0 ≤ A := by
  refine ⟨fun h => ?_, cm_nonneg⟩
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hs := h.posSemidef.isHermitian
    have : (cm A)ᴴ = cm A := hs
    ext i j
    have hh := congrArg (fun M => (M i j).re) this
    simpa [cm] using hh
  · intro x
    have hx := h.posSemidef.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hr := (Complex.nonneg_iff.mp hx).1
    simpa [cm, dotProduct, mulVec] using hr
lemma cm_le_iff {A D : Matrix (Fin m) (Fin m) ℝ} : cm A ≤ cm D ↔ A ≤ D := by
  change (cm D - cm A).PosSemidef ↔ (D-A).PosSemidef
  have hsub : cm (D-A) = cm D - cm A := (Complex.ofRealHom.mapMatrix).map_sub D A
  rw [← hsub, ← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef]
  exact cm_nonneg_iff
lemma cm_sqrt {A : Matrix (Fin m) (Fin m) ℝ} (h : 0 ≤ A) : cm (CFC.sqrt A) = CFC.sqrt (cm A) := by
  symm
  apply (CFC.sqrt_eq_iff _ _ (cm_nonneg h) (cm_nonneg (CFC.sqrt_nonneg A))).mpr
  rw [← cm_mul, CFC.sqrt_mul_sqrt_self A h]
lemma real_sqrt_mono {A D : Matrix (Fin m) (Fin m) ℝ} (hA : 0 ≤ A) (hAD : A ≤ D) : CFC.sqrt A ≤ CFC.sqrt D := by
  apply cm_le_iff.mp
  rw [cm_sqrt hA, cm_sqrt (hA.trans hAD)]
  exact CFC.monotone_sqrt (cm_le_iff.mpr hAD)
lemma continuous_cm : Continuous (cm (m := m)) := by
  exact continuous_matrix fun i j => Complex.continuous_ofReal.comp (continuous_apply j |>.comp (continuous_apply i))
local instance real_orderClosed : OrderClosedTopology (Matrix (Fin m) (Fin m) ℝ) where
  isClosed_le' := by
    have hc : Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ => (cm p.1, cm p.2)) :=
      (continuous_cm.comp continuous_fst).prodMk (continuous_cm.comp continuous_snd)
    simpa only [Set.preimage_setOf_eq, cm_le_iff] using (isClosed_le continuous_fst continuous_snd).preimage hc
lemma real_sqrt_tendsto {f : ℕ → Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hf : ∀ n, 0 ≤ f n) (ht : Tendsto f atTop (𝓝 A)) :
    Tendsto (fun n => CFC.sqrt (f n)) atTop (𝓝 (CFC.sqrt A)) := by
  have hA : 0 ≤ A := ge_of_tendsto ht (Filter.Eventually.of_forall hf)
  have htc := continuous_cm.continuousAt.tendsto.comp ht
  have hsq := (CFC.continuousOn_sqrt (A := Matrix (Fin m) (Fin m) ℂ)).continuousWithinAt
    (cm_nonneg hA) |>.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨htc, Filter.Eventually.of_forall (fun n => cm_nonneg (hf n))⟩)
  have hh : Tendsto (fun n => cm (CFC.sqrt (f n))) atTop (𝓝 (cm (CFC.sqrt A))) := by
    simpa only [Function.comp_def, cm_sqrt hA, cm_sqrt (hf _)] using hsq
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hh i) j)
  simpa [cm, Function.comp_def] using he
lemma q_mono {A D : Matrix (Fin m) (Fin m) ℝ} (h : A ≤ D) (v : Fin m → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ D *ᵥ v := by
  have hh := h.dotProduct_mulVec_nonneg v
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using hh
lemma polarization (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian) (i j : Fin m) :
    A i j = (((Pi.single i 1 + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1)) -
      ((Pi.single i 1) ⬝ᵥ A *ᵥ (Pi.single i 1)) -
      ((Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single j 1))) / 2 := by
  have hs : A j i = A i j := hA.apply i j
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one, single_dotProduct,
    one_mul, col_apply, hs]
  ring
lemma monotone_matrix_limit (f : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hf : ∀ n, 0 ≤ f n) (hm : Monotone f)
    (D : Matrix (Fin m) (Fin m) ℝ) (hb : ∀ n, f n ≤ D) :
    ∃ A, Tendsto f atTop (𝓝 A) := by
  let L : (Fin m → ℝ) → ℝ := fun v => ⨆ n, v ⬝ᵥ f n *ᵥ v
  have hq (v : Fin m → ℝ) : Tendsto (fun n => v ⬝ᵥ f n *ᵥ v) atTop (𝓝 (L v)) := by
    apply tendsto_atTop_ciSup
    · exact fun i j hij => q_mono (hm hij) v
    · exact ⟨v ⬝ᵥ D *ᵥ v, fun _ ⟨n, hn⟩ => hn ▸ q_mono (hb n) v⟩
  refine ⟨fun i j => (L (Pi.single i 1 + Pi.single j 1) - L (Pi.single i 1) - L (Pi.single j 1)) / 2, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := ((hq (Pi.single i 1 + Pi.single j 1)).sub (hq (Pi.single i 1))).sub (hq (Pi.single j 1))
  have ht' := ht.div_const 2
  convert ht' using 1
  ext n
  exact polarization (f n) (hf n).posSemidef.isHermitian i j
lemma sqrt_smul (A : Matrix (Fin m) (Fin m) ℝ) (hA : 0 ≤ A) (r : ℝ) (hr : 0 ≤ r) :
    CFC.sqrt (r • A) = Real.sqrt r • CFC.sqrt A := by
  apply (CFC.sqrt_eq_iff _ _ (smul_nonneg hr hA) (smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _))).mpr
  rw [smul_mul_smul_comm, Real.mul_self_sqrt hr, CFC.sqrt_mul_sqrt_self A hA]
noncomputable def step (B A : Matrix (Fin m) (Fin m) ℝ) := CFC.sqrt (B * A * Bᵀ)
lemma congr_nonneg (B : Matrix (Fin m) (Fin m) ℝ) {A : Matrix (Fin m) (Fin m) ℝ} (hA : 0 ≤ A) :
    0 ≤ B * A * Bᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (hA.posSemidef.mul_mul_conjTranspose_same B).nonneg
lemma step_nonneg (B A : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ step B A := CFC.sqrt_nonneg _
lemma step_mono (B : Matrix (Fin m) (Fin m) ℝ) {A D : Matrix (Fin m) (Fin m) ℝ}
    (hA : 0 ≤ A) (hAD : A ≤ D) : step B A ≤ step B D := by
  apply real_sqrt_mono (congr_nonneg B hA)
  have hh := congr_nonneg B (show 0 ≤ D - A from sub_nonneg.mpr hAD)
  simpa only [mul_sub, sub_mul, sub_nonneg] using hh
lemma step_smul (B A : Matrix (Fin m) (Fin m) ℝ) (hA : 0 ≤ A) (r : ℝ) (hr : 0 ≤ r) :
    step B (r • A) = Real.sqrt r • step B A := by
  unfold step
  rw [mul_smul_comm, smul_mul_assoc, sqrt_smul _ (congr_nonneg B hA) r hr]
lemma step_one_pos (B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B) : (step B 1).PosDef := by
  apply IsStrictlyPositive.posDef
  apply IsStrictlyPositive.sqrt
  apply Matrix.PosDef.isStrictlyPositive
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.mul_conjTranspose_self B (Matrix.vecMul_injective_iff_isUnit.mpr hB))
lemma scalar_bounds [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ s t : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ t ∧ s • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A ∧ A ≤ t • 1 := by
  obtain ⟨r, hr, hrA⟩ := (CFC.exists_pos_algebraMap_le_iff (a := A) hA.isHermitian).mpr
    (fun x hx => hA.isStrictlyPositive.spectrum_pos hx)
  have hu : A ≤ ‖cm A‖ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    apply cm_le_iff.mp
    have hh := IsSelfAdjoint.le_algebraMap_norm_self (a := cm A) (IsSelfAdjoint.of_nonneg (cm_nonneg hA.posSemidef.nonneg))
    simpa [cm, Algebra.algebraMap_eq_smul_one, Matrix.map_smul, Matrix.map_one] using hh
  refine ⟨min r 1, max ‖cm A‖ 1, lt_min hr zero_lt_one, min_le_right _ _, le_max_right _ _, ?_, ?_⟩
  · exact (smul_le_smul_of_nonneg_right (min_le_left r 1) (zero_le_one : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ 1)).trans (by simpa [Algebra.algebraMap_eq_smul_one] using hrA)
  · exact hu.trans (smul_le_smul_of_nonneg_right (le_max_left _ _) zero_le_one)
noncomputable def it (B A : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) := (step B)^[n] A
lemma it_zero (B A : Matrix (Fin m) (Fin m) ℝ) : it B A 0 = A := rfl
lemma it_succ (B A : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) : it B A (n+1) = step B (it B A n) :=
  Function.iterate_succ_apply' _ _ _
lemma it_nonneg (B A : Matrix (Fin m) (Fin m) ℝ) (hA : 0 ≤ A) : ∀ n, 0 ≤ it B A n := by
  intro n
  cases n with
  | zero => exact hA
  | succ n => rw [it_succ]; exact step_nonneg _ _
lemma it_mono (B A : Matrix (Fin m) (Fin m) ℝ) (hA : 0 ≤ A) (hle : A ≤ step B A) : Monotone (it B A) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact hle
  | succ n ih => simpa only [← it_succ] using step_mono B (it_nonneg B A hA n) ih
lemma it_bound (B A D : Matrix (Fin m) (Fin m) ℝ) (hA : 0 ≤ A) (hAD : A ≤ D)
    (hD : step B D ≤ D) : ∀ n, it B A n ≤ D := by
  intro n
  induction n with
  | zero => exact hAD
  | succ n ih => simpa only [← it_succ] using (step_mono B (it_nonneg B A hA n) ih).trans hD
lemma it_smul (B A : Matrix (Fin m) (Fin m) ℝ) (hA : 0 ≤ A) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    it B (r • A) n = (r ^ ((1 / 2 : ℝ)^n)) • it B A n := by
  induction n with
  | zero => simp [it_zero]
  | succ n ih =>
    rw [it_succ, ih, step_smul B _ (it_nonneg B A hA n) _ (Real.rpow_nonneg hr.le _), it_succ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, pow_succ]
lemma root_factors_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => r ^ ((1 / 2 : ℝ)^n)) atTop (𝓝 1) := by
  have hh := (Real.continuous_const_rpow hr.ne').continuousAt.tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1))
  simpa [Function.comp_def] using hh
lemma iteration_limit [NeZero m] (B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, Tendsto (it B 1) atTop (𝓝 A) ∧ A.PosDef ∧ A * A = B * A * Bᵀ := by
  obtain ⟨s, t, hs, hs1, ht1, hsB, hBt⟩ := scalar_bounds (step B 1) (step_one_pos B hB)
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hlo : s^2 • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ step B (s^2 • 1) := by
    rw [step_smul B 1 zero_le_one _ (sq_nonneg s), Real.sqrt_sq hs.le]
    simpa only [smul_smul, pow_two] using smul_le_smul_of_nonneg_left hsB hs.le
  have hhi : step B (t^2 • (1 : Matrix (Fin m) (Fin m) ℝ)) ≤ t^2 • 1 := by
    rw [step_smul B 1 zero_le_one _ (sq_nonneg t), Real.sqrt_sq ht.le]
    simpa only [smul_smul, pow_two] using smul_le_smul_of_nonneg_left hBt ht.le
  have hinit : s^2 • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ t^2 • 1 := by
    apply smul_le_smul_of_nonneg_right _ zero_le_one
    nlinarith
  have hpos : 0 ≤ s^2 • (1 : Matrix (Fin m) (Fin m) ℝ) := smul_nonneg (sq_nonneg s) zero_le_one
  have hmono := it_mono B _ hpos hlo
  obtain ⟨A, hlim⟩ := monotone_matrix_limit (it B (s^2 • 1)) (it_nonneg B _ hpos) hmono
    (t^2 • 1) (it_bound B _ _ hpos hinit hhi)
  have hLA : s^2 • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall (fun n => hmono (Nat.zero_le n)))
  have hA : A.PosDef := by
    have hh := (Matrix.PosDef.one (n := Fin m) (R := ℝ)).smul (sq_pos_of_pos hs)
    simpa only [add_sub_cancel] using hh.add_posSemidef hLA
  have hlim1 : Tendsto (it B 1) atTop (𝓝 A) := by
    have hh := ((root_factors_tendsto (s^2) (sq_pos_of_pos hs)).inv₀ (by norm_num : (1 : ℝ) ≠ 0)).smul hlim
    simp only [inv_one, one_smul] at hh
    convert hh using 1
    ext n
    rw [it_smul B 1 zero_le_one _ (sq_pos_of_pos hs), smul_smul,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hs) _).ne', one_smul]
  have hcongr : Tendsto (fun n => B * it B (s^2 • 1) n * Bᵀ) atTop (𝓝 (B * A * Bᵀ)) :=
    (tendsto_const_nhds.mul hlim).mul tendsto_const_nhds
  have hsqrt := real_sqrt_tendsto (fun n => congr_nonneg B (it_nonneg B _ hpos n)) hcongr
  have hshift : Tendsto (fun n => it B (s^2 • 1) (n+1)) atTop (𝓝 A) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hfix : CFC.sqrt (B * A * Bᵀ) = A := by
    apply tendsto_nhds_unique hsqrt
    simpa only [it_succ, step] using hshift
  refine ⟨A, hlim1, hA, ?_⟩
  exact (CFC.sqrt_eq_iff _ _ (congr_nonneg B hA.posSemidef.nonneg) hA.posSemidef.nonneg).mp hfix
lemma recover (K E A : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef) (hE : E.PosDef)
    (hA : A.PosDef) (hAA : A * A = PosEq.Bmat K E * A * (PosEq.Bmat K E)ᵀ) :
    (PosEq.G K A).PosDef ∧ PosEq.G K A * K * PosEq.G K A = E * PosEq.G K A * E := by
  have hS : (CFC.sqrt K).PosDef := hK.isStrictlyPositive.sqrt.posDef
  have hd : IsUnit (CFC.sqrt K).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hST : (CFC.sqrt K)ᵀ = CFC.sqrt K := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hIT : ((CFC.sqrt K)⁻¹)ᵀ = (CFC.sqrt K)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hET : Eᵀ = E := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
  have hg : (PosEq.G K A).PosDef := by
    have hh := hA.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hS.inv.isUnit)
    simpa only [PosEq.G, conjTranspose_eq_transpose_of_trivial, hIT] using hh
  refine ⟨hg, ?_⟩
  have heq' : (CFC.sqrt K)⁻¹ * (A * A) * (CFC.sqrt K)⁻¹ = E * PosEq.G K A * E := by
    rw [hAA]
    simp only [PosEq.Bmat, PosEq.G, transpose_mul, hST, hIT, hET, mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ hd, Matrix.mul_nonsing_inv _ hd, mul_one]
  calc
    PosEq.G K A * K * PosEq.G K A = PosEq.G K A * (CFC.sqrt K * CFC.sqrt K) * PosEq.G K A := by
      rw [CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg]
    _ = (CFC.sqrt K)⁻¹ * (A * A) * (CFC.sqrt K)⁻¹ := by
      simp only [PosEq.G, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd,
        Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    _ = E * PosEq.G K A * E := heq'

theorem solution :
    ∀ {m : ℕ} (K E : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef) (hE : E.PosDef), ∃ Yst : Matrix (Fin m) (Fin m) ℝ, Tendsto (PosEq.Y K E) atTop (𝓝 Yst) ∧ (PosEq.G K Yst).PosDef ∧ PosEq.G K Yst * K * PosEq.G K Yst = E * PosEq.G K Yst * E := by
  intro m K E hK hE
  by_cases hm : m = 0
  · subst m
    refine ⟨1, ?_, ?_, Subsingleton.elim _ _⟩
    · have hh : PosEq.Y K E = fun _ => (1 : Matrix (Fin 0) (Fin 0) ℝ) := Subsingleton.elim _ _
      rw [hh]
      exact tendsto_const_nhds
    · have hh : PosEq.G K 1 = (1 : Matrix (Fin 0) (Fin 0) ℝ) := Subsingleton.elim _ _
      rw [hh]
      exact Matrix.PosDef.one
  · letI : NeZero m := ⟨hm⟩
    have hS : (CFC.sqrt K).PosDef := hK.isStrictlyPositive.sqrt.posDef
    have hB : IsUnit (PosEq.Bmat K E) := hS.isUnit.mul hE.isUnit |>.mul hS.inv.isUnit
    obtain ⟨A, hlim, hA, heq⟩ := iteration_limit (PosEq.Bmat K E) hB
    refine ⟨A, ?_, recover K E A hK hE hA heq⟩
    have hh : PosEq.Y K E = it (PosEq.Bmat K E) 1 := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih => rw [PosEq.Y, it_succ, step, ih]
    rwa [hh]

end FixedPoints.Proofs.posEq_construction
