import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.SignedExistence.existence_of_a_fixed_point_with
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.classification_count_rank_one_fixed_points

lemma sign_diag {p : ℕ} (s : Fin p → ℝ) (hs : ∀ i, s i = -1 ∨ s i = 1) :
    ∀ i, vecMulVec s s i i = 1 := by
  intro i
  rcases hs i with h | h <;> simp [vecMulVec_apply, h]

lemma sign_psd {p : ℕ} (s : Fin p → ℝ) : (vecMulVec s s).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star s

lemma canonical {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (a : Fin p) (hR : R.PosSemidef) (hd : ∀ i, R i i = 1) (hr : R.rank = 1) :
    (∀ i, R i a = -1 ∨ R i a = 1) ∧ R = vecMulVec (R.col a) (R.col a) := by
  have hm (j : Fin p) : R.col j ∈ Submodule.span ℝ (Set.range R.col) :=
    Submodule.subset_span (Set.mem_range_self j)
  have hn : R.col a ≠ 0 := by
    intro hz
    have he := congrFun hz a
    simp [Matrix.col, hd] at he
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one
    ((Matrix.rank_eq_finrank_span_cols R).symm.trans hr) (hm a) hn
  have he (i j : Fin p) : R i j = R i a * R j a := by
    have hj := hm j
    rw [hspan, Submodule.mem_span_singleton] at hj
    obtain ⟨c, hc⟩ := hj
    have ha := congrFun hc a
    have hi := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply] at ha hi
    rw [hd] at ha
    have hsym : R a j = R j a := hR.isHermitian.isSymm.apply j a
    rw [mul_one, hsym] at ha
    rw [← hi, ha, mul_comm]
  refine ⟨?_, ?_⟩
  · intro i
    have hi := he i i
    rw [hd] at hi
    have hz : (R i a - 1) * (R i a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h
    · right; linarith
    · left; linarith
  · ext i j
    exact he i j
lemma sign_rank {p : ℕ} (a : Fin p) (s : Fin p → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1) : (vecMulVec s s).rank = 1 := by
  have hsub : (vecMulVec s s).submatrix (fun _ : Fin 1 => a)
      (fun _ : Fin 1 => a) = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    simp [submatrix_apply, sign_diag s hs]
  have hle := rank_submatrix_le (vecMulVec s s) (fun _ : Fin 1 => a)
    (fun _ : Fin 1 => a)
  rw [hsub, rank_one, Fintype.card_fin] at hle
  exact Nat.le_antisymm (rank_vecMulVec_le s s) hle

lemma sign_domain {p : ℕ} (s : Fin p → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1) :
    NaturalDomain (vecMulVec s s) ↔ (∃ i, s i = -1) ∧ (∃ j, s j = 1) := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have hc : ∀ i, s i = 1 := fun i => (hs i).resolve_left (fun hi => hn ⟨i, hi⟩)
      exact h.2.2 (by ext i j; simp [vecMulVec_apply, hc, onesMat])
    · by_contra hn
      have hc : ∀ i, s i = -1 := fun i => (hs i).resolve_right (fun hi => hn ⟨i, hi⟩)
      exact h.2.2 (by ext i j; simp [vecMulVec_apply, hc, onesMat])
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨sign_psd s, sign_diag s hs, ?_⟩
    intro he
    have he' := congrFun (congrFun he i) j
    norm_num [vecMulVec_apply, hi, hj, onesMat] at he'

lemma sign_fixed {p : ℕ} (a : Fin p) (s : Fin p → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1)
    (hm : (∃ i, s i = -1) ∧ (∃ j, s j = 1)) :
    vecMulVec s s ∈ FixedPointSet p := by
  have hsur : Function.Surjective (fun _ : Fin p => (0 : Fin 1)) := by
    intro b
    exact ⟨a, Subsingleton.elim _ _⟩
  obtain ⟨i, hi⟩ := hm.1
  obtain ⟨j, hj⟩ := hm.2
  obtain ⟨R, hR, _, he⟩ :=
    (FixedPoints.SignedExistence.existence_of_a_fixed_point_with p 1
      (fun _ => 0) s hsur hs).mpr ⟨0, j, i, rfl, rfl, hj, hi⟩
  have hr : R = vecMulVec s s := by
    ext k l
    exact he 0 k l rfl rfl
  rwa [hr] at hR

lemma pearson_of_fixed {p : ℕ} (hp : 1 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R ∈ FixedPointSet p) : pearson R = R := by
  have hd := FixedPoints.Goal.every_d_i_is_positive_on p hp R hR.1
  ext i j
  dsimp [pearson]
  rw [hR.2]
  simp only [D, mul_diagonal, diagonal_mul]
  field_simp [ne_of_gt (hd i), ne_of_gt (hd j)]
def signs {n : ℕ} (b : Fin n → Bool) : Fin (n + 1) → ℝ :=
  Fin.cons 1 (fun i => if b i then 1 else -1)

def signMatrix {n : ℕ} (b : Fin n → Bool) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  vecMulVec (signs b) (signs b)

lemma signs_sign {n : ℕ} (b : Fin n → Bool) : ∀ i, signs b i = -1 ∨ signs b i = 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [signs]
  · cases h : b j <;> simp [signs, h]

lemma signMatrix_injective {n : ℕ} : Function.Injective (@signMatrix n) := by
  intro b c he
  funext i
  have h := congrFun (congrFun he 0) i.succ
  simp only [signMatrix, vecMulVec_apply, signs, Fin.cons_zero, Fin.cons_succ, one_mul] at h
  cases hb : b i <;> cases hc : c i <;> simp_all <;> norm_num at h

lemma signMatrix_true (n : ℕ) : signMatrix (fun _ : Fin n => true) = onesMat (n + 1) := by
  have hs : signs (fun _ : Fin n => true) = fun _ => 1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [signs]
  ext i j
  simp [signMatrix, hs, onesMat, vecMulVec_apply]

lemma signMatrix_domain {n : ℕ} (b : Fin n → Bool) :
    NaturalDomain (signMatrix b) ↔ b ≠ (fun _ => true) := by
  have he : signMatrix b = onesMat (n + 1) ↔ b = (fun _ => true) := by
    rw [← signMatrix_true n]
    exact signMatrix_injective.eq_iff
  simp only [NaturalDomain, signMatrix, sign_psd, sign_diag _ (signs_sign b), forall_const, true_and]
  exact not_congr he

lemma count_image (n : ℕ) :
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ | R ∈ FixedPointSet (n + 1) ∧ R.rank = 1} =
    signMatrix '' (Set.univ \ {fun _ : Fin n => true}) := by
  ext R
  constructor
  · rintro ⟨hR, hr⟩
    obtain ⟨hs, he⟩ := canonical R 0 hR.1.1 hR.1.2.1 hr
    let b : Fin n → Bool := fun i => decide (R i.succ 0 = 1)
    have hb : signs b = R.col 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [signs] using (hR.1.2.1 0).symm
      · rcases hs j.succ with hj | hj <;> norm_num [signs, b, Matrix.col, hj]
    have heq : signMatrix b = R := by
      rw [signMatrix, hb, ← he]
    refine ⟨b, ⟨Set.mem_univ _, ?_⟩, heq⟩
    change b ≠ (fun _ => true)
    apply (signMatrix_domain b).mp
    rw [heq]
    exact hR.1
  · rintro ⟨b, hb, rfl⟩
    have hd : NaturalDomain (signMatrix b) := (signMatrix_domain b).mpr hb.2
    refine ⟨?_, sign_rank 0 (signs b) (signs_sign b)⟩
    exact sign_fixed 0 (signs b) (signs_sign b) ((sign_domain _ (signs_sign b)).mp hd)

lemma count (n : ℕ) :
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ | R ∈ FixedPointSet (n + 1) ∧ R.rank = 1}.Finite ∧
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ | R ∈ FixedPointSet (n + 1) ∧ R.rank = 1}.ncard = 2 ^ n - 1 := by
  rw [count_image]
  constructor
  · exact (Set.toFinite _).image _
  · rw [Set.ncard_image_of_injective _ signMatrix_injective,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]
    simp [Nat.card_eq_fintype_card]

theorem solution :
    ∀ (p : ℕ), 2 ≤ p →
  (∀ R : Matrix (Fin p) (Fin p) ℝ,
    (R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R.rank = 1) ↔
      ∃ s : Fin p → ℝ,
        (∀ i, s i = -1 ∨ s i = 1) ∧ R = vecMulVec s s) ∧
  (∀ s : Fin p → ℝ, (∀ i, s i = -1 ∨ s i = 1) →
    (NaturalDomain (vecMulVec s s) ↔
      (∃ i, s i = -1) ∧ (∃ j, s j = 1)) ∧
    (NaturalDomain (vecMulVec s s) →
      pearson (vecMulVec s s) = vecMulVec s s)) ∧
  {R : Matrix (Fin p) (Fin p) ℝ | R ∈ FixedPointSet p ∧ R.rank = 1}.Finite ∧
  {R : Matrix (Fin p) (Fin p) ℝ | R ∈ FixedPointSet p ∧ R.rank = 1}.ncard =
    2 ^ (p - 1) - 1 := by
  intro p hp
  cases p with
  | zero => omega
  | succ n =>
    refine ⟨?_, ?_, (count n).1, ?_⟩
    · intro R
      constructor
      · rintro ⟨hR, hd, hr⟩
        obtain ⟨hs, he⟩ := canonical R 0 hR hd hr
        exact ⟨R.col 0, hs, he⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨sign_psd s, sign_diag s hs, sign_rank 0 s hs⟩
    · intro s hs
      refine ⟨sign_domain s hs, ?_⟩
      intro hd
      exact pearson_of_fixed (by omega) _
        (sign_fixed 0 s hs ((sign_domain s hs).mp hd))
    · simpa using (count n).2

end FixedPoints.Proofs.CFP.classification_count_rank_one_fixed_points
