import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.CoreData
import FixedPoints.Cards.Core.weights_exist
import FixedPoints.Cards.Normal.every_fixed_point_has_the_normal
import FixedPoints.Cards.ones_not_mem_range
import FixedPoints.Cards.rangeProj_ones_sq_lt
import FixedPoints.Helpers.SameRange.DataFacts
open Matrix
open FixedPoints.SignedExistence
namespace FixedPoints.Proofs.SignedExistence.existence_of_a_fixed_point_with

open scoped BigOperators
open FixedPoints.Helpers.SameRange
open FixedPoints.Helpers.SameRange.AuxDataFacts

noncomputable def count {p s : ℕ} (grp : Fin p → Fin s) (a : Fin s) : ℝ :=
  ((Finset.univ.filter fun i => grp i = a).card : ℝ)

noncomputable def u {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (a : Fin s) : Fin p → ℝ := fun i => if grp i = a then σ i else 0

noncomputable def proj {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (a : Fin s) : Matrix (Fin p) (Fin p) ℝ :=
  (count grp a)⁻¹ • vecMulVec (u grp σ a) (u grp σ a)

lemma count_pos {p s : ℕ} (grp : Fin p → Fin s) (hg : Function.Surjective grp)
    (a : Fin s) : 0 < count grp a := by
  obtain ⟨i, hi⟩ := hg a
  unfold count
  exact_mod_cast (Finset.card_pos.mpr ⟨i, by simp [hi]⟩ :
    0 < (Finset.univ.filter fun i => grp i = a).card)

lemma sign_sq {p : ℕ} (σ : Fin p → ℝ) (hσ : ∀ i, σ i = -1 ∨ σ i = 1)
    (i : Fin p) : σ i * σ i = 1 := by
  rcases hσ i with h | h <;> simp [h]

lemma u_norm {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hσ : ∀ i, σ i = -1 ∨ σ i = 1) (a : Fin s) :
    u grp σ a ⬝ᵥ u grp σ a = count grp a := by
  classical
  simp only [u, dotProduct]
  simp_rw [ite_mul_ite, sign_sq σ hσ]
  simp [count, Finset.sum_boole]

lemma proj_orth {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1) (a : Fin s) :
    IsOrthProj (proj grp σ a) := by
  constructor
  · simp only [proj, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, u_norm grp σ hσ, vecMulVec_smul,
      smul_smul]
    congr 1
    field_simp [ne_of_gt (count_pos grp hg a)]
  · simp [proj, transpose_smul, transpose_vecMulVec]

lemma proj_supp {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ) (a : Fin s) :
    Group.SupportedOn grp a (proj grp σ a) := by
  intro i j h
  by_contra hh
  simp only [not_and_or] at hh
  rcases hh with hi | hj
  · exact h (by simp [proj, vecMulVec_apply, u, hi])
  · exact h (by simp [proj, vecMulVec_apply, u, hj])

lemma proj_trace {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1) (a : Fin s) :
    (proj grp σ a).trace = 1 := by
  rw [proj, trace_smul]
  change (count grp a)⁻¹ * (u grp σ a ⬝ᵥ u grp σ a) = 1
  rw [u_norm grp σ hσ, inv_mul_cancel₀ (ne_of_gt (count_pos grp hg a))]

lemma proj_rank {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1) (a : Fin s) :
    (proj grp σ a).rank = 1 := by
  have ht := FixedPoints.Proofs.Normal.every_fixed_point_has_the_normal.proj_trace
    (proj grp σ a) (proj_orth grp σ hg hσ a).1
  rw [proj_trace grp σ hg hσ a] at ht
  exact_mod_cast ht.symm

lemma total_proj {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1) :
    IsOrthProj (∑ a, proj grp σ a) := by
  classical
  constructor
  · rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_sum, Finset.sum_eq_single a]
    · exact (proj_orth grp σ hg hσ a).1
    · intro b _ hab
      exact supported_mul_zero (proj_supp grp σ a) (proj_supp grp σ b) (Ne.symm hab)
    · simp
  · simp only [transpose_sum, (proj_orth grp σ hg hσ _).2]

lemma total_rank {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1) :
    (∑ a, proj grp σ a).rank = s := by
  have ht := FixedPoints.Proofs.Normal.every_fixed_point_has_the_normal.proj_trace
    (∑ a, proj grp σ a) (total_proj grp σ hg hσ).1
  simp only [trace_sum, proj_trace grp σ hg hσ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  exact_mod_cast ht.symm

lemma total_apply {p s : ℕ} (grp : Fin p → Fin s) (σ x : Fin p → ℝ)
    (i : Fin p) :
    ((∑ a, proj grp σ a) *ᵥ x) i =
      (count grp (grp i))⁻¹ * σ i * (u grp σ (grp i) ⬝ᵥ x) := by
  classical
  simp only [sum_mulVec, Finset.sum_apply, proj, smul_mulVec, vecMulVec_mulVec,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (grp i)]
  · simp [u, mul_comm, mul_left_comm, mul_assoc]
  · intro b _ hb
    simp [u, Ne.symm hb]
  · simp

lemma mixed_not_range {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hmix : ∃ a i j, grp i = a ∧ grp j = a ∧ σ i = 1 ∧ σ j = -1) :
    ones p ∉ range (∑ a, proj grp σ a) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, i, j, hi, hj, hsi, hsj⟩ := hmix
  have hxi := congrFun hx i
  have hxj := congrFun hx j
  change ((∑ a, proj grp σ a) *ᵥ x) i = 1 at hxi
  change ((∑ a, proj grp σ a) *ᵥ x) j = 1 at hxj
  rw [total_apply, hi, hsi] at hxi
  rw [total_apply, hj, hsj] at hxj
  linarith

lemma mean_sum_lt {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1)
    (hmix : ∃ a i j, grp i = a ∧ grp j = a ∧ σ i = 1 ∧ σ j = -1) :
    (∑ a, Group.mean (proj grp σ a)) < (p : ℝ) := by
  have h := (FixedPoints.rangeProj_ones_sq_lt (∑ a, proj grp σ a)
    (total_proj grp σ hg hσ) rfl).mp (mixed_not_range grp σ hmix)
  change Group.mean (∑ a, proj grp σ a) < (p : ℝ) at h
  rw [FixedPoints.Helpers.SameRange.AuxDataFacts.proj_mean _ (total_proj grp σ hg hσ)] at h
  simp only [sum_mulVec, dotProduct_sum] at h
  simpa only [FixedPoints.Helpers.SameRange.AuxDataFacts.proj_mean _
    (proj_orth grp σ hg hσ _)] using h


lemma proj_entry {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (a : Fin s) (i j : Fin p) (hi : grp i = a) (hj : grp j = a) :
    proj grp σ a i j = (count grp a)⁻¹ * (σ i * σ j) := by
  simp [proj, vecMulVec_apply, u, hi, hj]

lemma proj_dir_outer {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1)
    (a : Fin s) (ht : 0 < Group.mean (proj grp σ a)) :
    vecMulVec (Group.dir (proj grp σ a)) (Group.dir (proj grp σ a)) = proj grp σ a := by
  have hP := proj_orth grp σ hg hσ a
  have hps : (AuxDataFacts.residual (proj grp σ a)).PosSemidef := by
    have hh := posSemidef_self_mul_conjTranspose (AuxDataFacts.residual (proj grp σ a))
    simpa only [conjTranspose_eq_transpose_of_trivial, residual_symm _ hP,
      residual_sq _ hP] using hh
  have hz : AuxDataFacts.residual (proj grp σ a) = 0 := hps.trace_eq_zero_iff.mp (by
    rw [AuxDataFacts.residual, trace_sub, trace_vecMulVec, proj_trace grp σ hg hσ,
      dir_norm _ ht, sub_self])
  exact (sub_eq_zero.mp hz).symm

lemma psd_rows_equal {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (i j : Fin p)
    (hij : R i j = 1) : R i = R j := by
  have hsym : Rᵀ = R := hR.isHermitian.eq
  have hji : R j i = 1 := by
    have hh := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i j) hsym
    exact hh.trans hij
  have hz : R *ᵥ (Pi.single i 1 - Pi.single j 1) = 0 :=
    hR.dotProduct_mulVec_zero_iff.mp (by
      simp [mulVec_sub, dotProduct_sub, sub_dotProduct, hdiag, hij, hji])
  funext k
  have hh := congrFun hz k
  simp [mulVec_sub, mulVec_single] at hh
  have hki := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i k) hsym
  have hkj := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A j k) hsym
  change R k i = R i k at hki
  change R k j = R j k at hkj
  linarith

lemma unmixed_impossible {p s : ℕ} (grp : Fin p → Fin s) (σ : Fin p → ℝ)
    (hg : Function.Surjective grp) (hσ : ∀ i, σ i = -1 ∨ σ i = 1)
    (R : Matrix (Fin p) (Fin p) ℝ) (hR : R ∈ FixedPointSet p) (hr : R.rank = s)
    (hblock : ∀ a i j, grp i = a → grp j = a → R i j = σ i * σ j)
    (hmix : ¬ ∃ a i j, grp i = a ∧ grp j = a ∧ σ i = 1 ∧ σ j = -1) : False := by
  classical
  have hsame (i j : Fin p) (hij : grp i = grp j) : σ i = σ j := by
    rcases hσ i with hi | hi <;> rcases hσ j with hj | hj
    · exact hi.trans hj.symm
    · exact False.elim (hmix ⟨grp i, j, i, hij.symm, rfl, hj, hi⟩)
    · exact False.elim (hmix ⟨grp i, i, j, rfl, hij.symm, hi, hj⟩)
    · exact hi.trans hj.symm
  have hrows (i j : Fin p) (hij : grp i = grp j) : R i = R j := by
    apply psd_rows_equal R hR.1.1 hR.1.2.1
    rw [hblock (grp i) i j rfl hij.symm, hsame i j hij, sign_sq σ hσ]
  let Q := ∑ a, proj grp (fun _ => 1) a
  have hQrank : Q.rank = s := total_rank grp (fun _ => 1) hg (fun _ => Or.inr rfl)
  have hQR : Q * R = R := by
    ext i j
    change (Q *ᵥ (fun k => R k j)) i = R i j
    rw [total_apply]
    have hd : u grp (fun _ => 1) (grp i) ⬝ᵥ (fun k => R k j) =
        count grp (grp i) * R i j := by
      simp only [u, dotProduct, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      calc
        _ = ∑ k ∈ Finset.univ.filter (fun k => grp k = grp i), R i j := by
          apply Finset.sum_congr rfl
          intro k hk
          exact congrFun (hrows k i (Finset.mem_filter.mp hk).2) j
        _ = _ := by simp [count]
    rw [hd]
    field_simp [ne_of_gt (count_pos grp hg (grp i))]
  have hle : range R ≤ range Q := by
    rintro x ⟨y, rfl⟩
    refine ⟨R *ᵥ y, ?_⟩
    change Q *ᵥ (R *ᵥ y) = R *ᵥ y
    rw [mulVec_mulVec, hQR]
  have heq : range R = range Q := Submodule.eq_of_le_of_finrank_eq hle (by
    change R.rank = Q.rank
    rw [hr, hQrank])
  apply FixedPoints.ones_not_mem_range hR
  rw [heq]
  refine ⟨ones p, ?_⟩
  ext i
  change (Q *ᵥ ones p) i = 1
  rw [total_apply]
  have hd : u grp (fun _ => 1) (grp i) ⬝ᵥ ones p = count grp (grp i) := by
    simp [u, dotProduct, ones, count, Finset.sum_boole]
  rw [hd, mul_one, inv_mul_cancel₀ (ne_of_gt (count_pos grp hg (grp i)))]

theorem solution :
    ∀ (p s : ℕ) (grp : Fin p → Fin s) (σ : Fin p → ℝ),
  Function.Surjective grp →
  (∀ i, σ i = -1 ∨ σ i = 1) →
  ((∃ R : Matrix (Fin p) (Fin p) ℝ,
      R ∈ FixedPointSet p ∧
      R.rank = s ∧
      ∀ (a : Fin s) (i j : Fin p),
        grp i = a → grp j = a → R i j = σ i * σ j) ↔
    ∃ (a : Fin s) (i j : Fin p),
      grp i = a ∧ grp j = a ∧ σ i = 1 ∧ σ j = -1) := by
  intro p s grp σ hg hσ
  classical
  constructor
  · rintro ⟨R, hR, hr, hb⟩
    by_contra hm
    exact unmixed_impossible grp σ hg hσ R hR hr hb hm
  · intro hm
    let B : Group.Data p := ⟨s, grp, proj grp σ, fun _ => 1⟩
    have hsum : (∑ a, Group.mean (proj grp σ a)) < (p : ℝ) :=
      mean_sum_lt grp σ hg hσ hm
    have hB : B.Valid := by
      refine ⟨fun a => ⟨proj_orth grp σ hg hσ a, proj_supp grp σ a, ?_⟩,
        fun _ => zero_lt_one, hsum⟩
      rw [proj_rank grp σ hg hσ]
    have ht (k : Fin B.J.card) : 0 < B.coreT k := by
      change 0 < Group.mean (B.P (B.coreEmb k))
      have hh := core_mem B k
      simpa only [Group.Data.J, Finset.mem_filter, Finset.mem_univ, true_and] using hh
    have htsum : (∑ k, B.coreT k) < (p : ℝ) := by
      change (∑ k, Group.mean (B.P (B.coreEmb k))) < (p : ℝ)
      rw [core_sum B (fun a => Group.mean (B.P a))
        (fun a ha => (B.not_mem_J_iff a).mp ha)]
      exact hsum
    have hn (k : Fin B.J.card) : 0 < B.coreN k := by
      exact count_pos grp hg (B.coreEmb k)
    obtain ⟨α, hα, hnorm⟩ := FixedPoints.Core.weights_exist B.J.card p B.coreT
      B.coreN (fun _ => 1) ht htsum hn (fun _ => le_rfl)
    let w : Fin s → ℝ := fun a => if ha : a ∈ B.J then
      α ((B.J.orderIsoOfFin rfl).symm ⟨a, ha⟩) else count grp a
    have hw (a) : 0 < w a := by
      dsimp [w]
      split_ifs
      · exact hα _
      · exact count_pos grp hg a
    have hwc (k : Fin B.J.card) : w (B.coreEmb k) = α k := by
      rw [show w (B.coreEmb k) = _ from dite_eq_left (core_mem B k)]
      change α ((B.J.orderIsoOfFin rfl).symm ((B.J.orderIsoOfFin rfl) k)) = α k
      rw [OrderIso.symm_apply_apply]
    let T : Group.Data p := ⟨s, grp, proj grp σ, fun a => Real.sqrt (w a)⟩
    have hT : T.Valid := by
      refine ⟨hB.1, fun a => Real.sqrt_pos.mpr (hw a), hsum⟩
    have hd (a : Fin s) : T.d a ^ 2 = w a := Real.sq_sqrt (hw a).le
    have hca : T.coreAlpha = α := by
      funext k
      exact (hd (T.coreEmb k)).trans (hwc k)
    have hGF (a : Fin s) (ha : a ∈ T.J) : T.Gfull a a = count grp a := by
      have har : a ∈ Set.range T.coreEmb := by rw [core_range]; exact ha
      obtain ⟨k, rfl⟩ := har
      rw [Gfull_core, Group.Data.coreG, hca]
      change Core.G (Core.K0 p B.coreT) α k k = B.coreN k
      have hh := hnorm k
      simpa only [sub_self, zero_mul, zero_add] using hh
    have hblock (a : Fin s) (i j : Fin p) (hi : grp i = a) (hj : grp j = a) :
        T.R i j = σ i * σ j := by
      rw [T.R_apply_same hT hi hj]
      by_cases ha : a ∈ T.J
      · have hp : 0 < Group.mean (proj grp σ a) := by
          simpa only [Group.Data.J, Finset.mem_filter, Finset.mem_univ, true_and] using ha
        have he := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j)
          (proj_dir_outer grp σ hg hσ a hp)
        change Group.dir (T.P a) i * Group.dir (T.P a) j = T.P a i j at he
        rw [he, sub_self, mul_zero, zero_add, hGF a ha]
        change count grp a * proj grp σ a i j = σ i * σ j
        rw [proj_entry grp σ a i j hi hj, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (count_pos grp hg a)), one_mul]
      · have hz := Group.dir_of_mean_eq_zero ((T.not_mem_J_iff a).mp ha)
        rw [hz]
        simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero]
        rw [hd]
        have hwz : w a = count grp a := dite_eq_right ha
        rw [hwz]
        change count grp a * proj grp σ a i j = σ i * σ j
        rw [proj_entry grp σ a i j hi hj, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (count_pos grp hg a)), one_mul]
    have hdiag (i : Fin p) : T.R i i = 1 := by
      rw [hblock (grp i) i i rfl rfl, sign_sq σ hσ]
    have hfixed : T.R ∈ FixedPointSet p :=
      (FixedPoints.Proofs.Normal.local_conditions_for_a_fixed_point.fixed_iff_diag T hT).mpr hdiag
    refine ⟨T.R, hfixed, ?_, hblock⟩
    have heq := data_range_R T hT
    change Module.finrank ℝ (range T.R) = s
    rw [heq]
    exact total_rank grp σ hg hσ

end FixedPoints.Proofs.SignedExistence.existence_of_a_fixed_point_with
