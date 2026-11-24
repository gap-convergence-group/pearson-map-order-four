import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.Core.G_analytic
import FixedPoints.Cards.Core.G_loewner_bounds
import FixedPoints.Cards.Core.weights_box
import FixedPoints.Cards.PartialCoreFinite.finiteness_of_core_roots_under_partial
open scoped BigOperators
open FixedPoints.EqualWeightMerging
namespace FixedPoints.Proofs.EqualWeightMerging.finiteness_of_repeated_weight_order_three

open Matrix
open scoped MatrixOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 2000000

lemma lift_mul {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ)
    (A D : Matrix (Fin m) (Fin m) ℝ) (B F X Y : Matrix (Fin k) (Fin k) ℝ)
    (hW : Wᵀ * W = 1) (hA : A * W = W * B) (hD : Wᵀ * D = F * Wᵀ) :
    (A + W * (X - B) * Wᵀ) * (D + W * (Y - F) * Wᵀ) =
      A * D + W * (X * Y - B * F) * Wᵀ := by
  have h1 : A * (W * (Y - F) * Wᵀ) = W * (B * (Y - F)) * Wᵀ := by
    simp only [← Matrix.mul_assoc, hA]
  have h2 : W * (X - B) * Wᵀ * D = W * ((X - B) * F) * Wᵀ := by
    simp only [Matrix.mul_assoc, hD]
  have h3 : W * (X - B) * Wᵀ * (W * (Y - F) * Wᵀ) =
      W * ((X - B) * (Y - F)) * Wᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hW, Matrix.one_mul]
  rw [mul_add, add_mul, add_mul, h1, h2, h3]
  have halg : B * (Y - F) + (X - B) * F + (X - B) * (Y - F) = X * Y - B * F := by
    noncomm_ring
  calc
    _ = A * D + W * (B * (Y - F) + (X - B) * F + (X - B) * (Y - F)) * Wᵀ := by
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    _ = _ := by rw [halg]


lemma block_sum {m k : ℕ} (b : Fin m → Fin k) (v : Fin m → ℝ) :
    (∑ a : Fin k, ∑ i : Fin m, if b i = a then v i else 0) = ∑ i, v i := by
  classical
  rw [Finset.sum_comm]
  simp

lemma block_pos {m k : ℕ} (b : Fin m → Fin k) (v : Fin m → ℝ)
    (hb : Function.Surjective b) (hv : ∀ i, 0 < v i) (a : Fin k) :
    0 < ∑ i : Fin m, if b i = a then v i else 0 := by
  classical
  obtain ⟨i, hi⟩ := hb a
  exact Finset.sum_pos' (fun j _ => by split_ifs; exact (hv j).le; exact le_rfl)
    ⟨i, Finset.mem_univ _, by simp [hi, hv i]⟩

noncomputable def blockW {m k : ℕ} (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T : Fin k → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  fun i a => if b i = a then Real.sqrt (t i) / Real.sqrt (T a) else 0

lemma blockW_orth {m k : ℕ} (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T : Fin k → ℝ) (ht : ∀ i, 0 < t i) (hT : ∀ a, 0 < T a)
    (hTs : ∀ a, T a = ∑ i, if b i = a then t i else 0) :
    (blockW b t T)ᵀ * blockW b t T = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockW]
  by_cases hac : a = c
  · subst c
    simp only [Matrix.one_apply_eq]
    have hterm (i : Fin m) :
        (if b i = a then Real.sqrt (t i) / Real.sqrt (T a) else 0) *
        (if b i = a then Real.sqrt (t i) / Real.sqrt (T a) else 0) =
        (if b i = a then t i else 0) / T a := by
      split_ifs
      · rw [div_mul_div_comm, Real.mul_self_sqrt (ht i).le,
          Real.mul_self_sqrt (hT a).le]
      · simp
    simp only [hterm, ← Finset.sum_div, ← hTs a, div_self (hT a).ne']
  · rw [Matrix.one_apply_ne hac]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : b i = a
    · have hic : b i ≠ c := by intro h; exact hac (hi.symm.trans h)
      simp only [if_pos hi, if_neg hic, mul_zero]
    · simp [hi]

lemma blockW_diag {m k : ℕ} (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T v : Fin k → ℝ) :
    diagonal (fun i => v (b i)) * blockW b t T = blockW b t T * diagonal v := by
  ext i a
  simp only [diagonal_mul, mul_diagonal, blockW]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

lemma blockW_q {m k : ℕ} (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T : Fin k → ℝ) (hT : ∀ a, 0 < T a) :
    blockW b t T *ᵥ Core.q T = Core.q t := by
  ext i
  simp only [Matrix.mulVec, dotProduct, blockW, Core.q, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hT (b i))).ne'

lemma blockW_kernel {m k : ℕ} (p : ℕ) (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T : Fin k → ℝ) (hT : ∀ a, 0 < T a) :
    Core.K0 p t = 1 + blockW b t T * (Core.K0 p T - 1) * (blockW b t T)ᵀ := by
  have hq := blockW_q b t T hT
  simp only [Core.K0, Core.K, sub_sub_cancel_left, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hq]
  abel

lemma lift_equation {m k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ)
    (A D : Matrix (Fin m) (Fin m) ℝ) (B F X K : Matrix (Fin k) (Fin k) ℝ)
    (hW : Wᵀ * W = 1) (hA : A * W = W * B) (hAt : Wᵀ * A = B * Wᵀ)
    (hD : D * W = W * F) (hDt : Wᵀ * D = F * Wᵀ)
    (hDA : D * A * D = A * A) (hFB : F * B * F = B * B)
    (hX : X * K * X = F * X * F) :
    (A + W * (X - B) * Wᵀ) * (1 + W * (K - 1) * Wᵀ) *
      (A + W * (X - B) * Wᵀ) = D * (A + W * (X - B) * Wᵀ) * D := by
  have hleft :
      (A + W * (X - B) * Wᵀ) * (1 + W * (K - 1) * Wᵀ) *
        (A + W * (X - B) * Wᵀ) =
      A * A + W * (X * K * X - B * B) * Wᵀ := by
    rw [lift_mul W A 1 B 1 X K hW hA (by simp), mul_one, mul_one]
    exact lift_mul W A A B B (X * K) X hW hA hAt
  have hDAW : (D * A) * W = W * (F * B) := by
    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
  have hright : D * (A + W * (X - B) * Wᵀ) * D =
      D * A * D + W * (F * X * F - F * B * F) * Wᵀ := by
    calc
      _ = (D + W * (F - F) * Wᵀ) * (A + W * (X - B) * Wᵀ) *
          (D + W * (F - F) * Wᵀ) := by simp
      _ = _ := by
        rw [lift_mul W D A F B F X hW hD hAt]
        exact lift_mul W (D * A) D (F * B) F (F * X) F hW hDAW hDt
  rw [hleft, hright, hDA, hFB, hX]

lemma merged_G {m k : ℕ} (p : ℕ) (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T γ : Fin k → ℝ) (ht : ∀ i, 0 < t i) (hs : ∑ i, t i < (p : ℝ))
    (hT : ∀ a, 0 < T a) (hTs : ∀ a, T a = ∑ i, if b i = a then t i else 0)
    (hγ : ∀ a, 0 < γ a) :
    Core.G (Core.K0 p t) (fun i => γ (b i)) =
      diagonal (fun i => γ (b i)) + blockW b t T *
        (Core.G (Core.K0 p T) γ - diagonal γ) * (blockW b t T)ᵀ := by
  let W := blockW b t T
  let A := diagonal (fun i => γ (b i))
  let B := diagonal γ
  let D := Core.E (fun i => γ (b i))
  let F := Core.E γ
  let X := Core.G (Core.K0 p T) γ
  have hW : Wᵀ * W = 1 := blockW_orth b t T ht hT hTs
  have hA : A * W = W * B := blockW_diag b t T γ
  have hD : D * W = W * F := blockW_diag b t T (fun a => Real.sqrt (γ a))
  have hAt : Wᵀ * A = B * Wᵀ := by
    simpa only [transpose_mul, A, B, diagonal_transpose] using congrArg Matrix.transpose hA
  have hDt : Wᵀ * D = F * Wᵀ := by
    simpa only [transpose_mul, D, F, Core.E, diagonal_transpose] using congrArg Matrix.transpose hD
  have hTs' : ∑ a, T a < (p : ℝ) := by
    simpa only [hTs, block_sum] using hs
  have hK := FixedPoints.Proofs.Core.deficit_formula.kernel_pd t ht hs
  have hKb := FixedPoints.Proofs.Core.deficit_formula.kernel_pd T hT hTs'
  have hX := FixedPoints.Proofs.Core.deficit_formula.core_spec (Core.K0 p T) γ hKb hγ
  have hpos : (A + W * (X - B) * Wᵀ).PosDef := by
    apply (Matrix.PosDef.diagonal (fun i => hγ (b i))).add_posSemidef
    have hc : (X - B).PosSemidef := (FixedPoints.Core.G_loewner_bounds p T γ hT hTs' hγ).1
    simpa only [conjTranspose_eq_transpose_of_trivial] using hc.mul_mul_conjTranspose_same W
  have hdiag {l : ℕ} (v : Fin l → ℝ) (hv : ∀ i, 0 < v i) :
      Core.E v * diagonal v * Core.E v = diagonal v * diagonal v := by
    ext i j
    simp only [Core.E, mul_diagonal, diagonal_apply]
    split_ifs with hij
    · subst j
      nlinarith [Real.sq_sqrt (hv i).le]
    · ring
  have heq : (A + W * (X - B) * Wᵀ) * Core.K0 p t *
      (A + W * (X - B) * Wᵀ) = D * (A + W * (X - B) * Wᵀ) * D := by
    rw [blockW_kernel p b t T hT]
    exact lift_equation W A D B F X (Core.K0 p T) hW hA hAt hD hDt
      (hdiag _ fun i => hγ (b i)) (hdiag γ hγ) hX.2
  have huniq := FixedPoints.posEq_existsUnique (Core.K0 p t) D hK
    (Matrix.PosDef.diagonal (fun i => Real.sqrt_pos.mpr (hγ (b i))))
  exact huniq.unique (FixedPoints.Proofs.Core.deficit_formula.core_spec _ _ hK
    (fun i => hγ (b i))) ⟨hpos, heq⟩

lemma blockW_entry {m k : ℕ} (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T : Fin k → ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (i j : Fin m) :
    (blockW b t T * M * (blockW b t T)ᵀ) i j =
      (Real.sqrt (t i) / Real.sqrt (T (b i))) * M (b i) (b j) *
        (Real.sqrt (t j) / Real.sqrt (T (b j))) := by
  simp [Matrix.mul_apply, blockW, ite_mul, mul_ite]

lemma merged_diag {m k : ℕ} (p : ℕ) (b : Fin m → Fin k) (t : Fin m → ℝ)
    (T γ : Fin k → ℝ) (ht : ∀ i, 0 < t i) (hs : ∑ i, t i < (p : ℝ))
    (hT : ∀ a, 0 < T a) (hTs : ∀ a, T a = ∑ i, if b i = a then t i else 0)
    (hγ : ∀ a, 0 < γ a) (i : Fin m) :
    Core.G (Core.K0 p t) (fun i => γ (b i)) i i = γ (b i) +
      (t i / T (b i)) * (Core.G (Core.K0 p T) γ (b i) (b i) - γ (b i)) := by
  rw [merged_G p b t T γ ht hs hT hTs hγ]
  simp only [Matrix.add_apply, diagonal_apply_eq, blockW_entry, Matrix.sub_apply]
  congr 1
  calc
    _ = ((Real.sqrt (t i)) ^ 2 / (Real.sqrt (T (b i))) ^ 2) *
        (Core.G (Core.K0 p T) γ (b i) (b i) - γ (b i)) := by ring
    _ = _ := by rw [Real.sq_sqrt (ht i).le, Real.sq_sqrt (hT (b i)).le]

lemma normalization_iff {m k : ℕ} (p : ℕ) (b : Fin m → Fin k)
    (n r t : Fin m → ℝ) (N R T γ : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i < (p : ℝ))
    (hT : ∀ a, 0 < T a) (hγ : ∀ a, 0 < γ a)
    (hNs : ∀ a, N a = ∑ i, if b i = a then n i else 0)
    (hRs : ∀ a, R a = ∑ i, if b i = a then r i else 0)
    (hTs : ∀ a, T a = ∑ i, if b i = a then t i else 0) :
    Core.Normalized (Core.K0 p t) n r (fun i => γ (b i)) ↔
      Core.Normalized (Core.K0 p T) N R γ ∧
        ∀ i, γ (b i) * (r i - (t i / T (b i)) * R (b i)) =
          n i - (t i / T (b i)) * N (b i) := by
  have hd := merged_diag p b t T γ ht hs hT hTs hγ
  constructor
  · intro h
    have he (i) : r i * γ (b i) + (t i / T (b i)) *
        (Core.G (Core.K0 p T) γ (b i) (b i) - γ (b i)) = n i := by
      have hi := h.2 i
      rw [hd] at hi
      linarith
    have hmerged (a) : (R a - 1) * γ a + Core.G (Core.K0 p T) γ a a = N a := by
      have hsum : N a = R a * γ a + (Core.G (Core.K0 p T) γ a a - γ a) := by
        calc
          N a = ∑ i, if b i = a then n i else 0 := hNs a
          _ = ∑ i, if b i = a then r i * γ a + (t i / T a) *
                (Core.G (Core.K0 p T) γ a a - γ a) else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs with hi
            · simpa only [hi] using (he i).symm
            · rfl
          _ = R a * γ a + (Core.G (Core.K0 p T) γ a a - γ a) := by
            simp only [ite_add_zero, div_eq_mul_inv, ← ite_zero_mul,
              Finset.sum_add_distrib, ← Finset.sum_mul, ← hRs a, ← hTs a,
              mul_inv_cancel₀ (hT a).ne', one_mul]
      linarith
    refine ⟨⟨hγ, hmerged⟩, fun i => ?_⟩
    have hmi := hmerged (b i)
    have hei := he i
    linear_combination hei - (t i / T (b i)) * hmi
  · rintro ⟨h, hf⟩
    refine ⟨fun i => hγ (b i), fun i => ?_⟩
    rw [hd]
    have hm := h.2 (b i)
    have hi := hf i
    linear_combination hi + (t i / T (b i)) * hm

lemma weight_partition (α : Fin 3 → ℝ) (hα : ∀ i, 0 < α i)
    (hrep : ∃ i j, i ≠ j ∧ α i = α j) :
    ∃ (m : ℕ) (b : Fin 3 → Fin m) (γ : Fin m → ℝ),
      1 ≤ m ∧ m ≤ 2 ∧ Function.Surjective b ∧ Function.Injective γ ∧
      (∀ a, 0 < γ a) ∧ (∀ i, α i = γ (b i)) := by
  classical
  let S := Set.range α
  let e := Fintype.equivFin S
  let f : Fin 3 → S := fun i => ⟨α i, ⟨i, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, i, rfl⟩
    exact ⟨i, rfl⟩
  have hnf : ¬ Function.Injective f := by
    intro hinj
    obtain ⟨i, j, hij, heq⟩ := hrep
    exact hij (hinj (Subtype.ext heq))
  have hcard : Fintype.card S < 3 := by
    simpa using Fintype.card_lt_of_surjective_not_injective f hf hnf
  have hpos : 0 < Fintype.card S := by
    haveI : Nonempty S := ⟨f 0⟩
    exact Fintype.card_pos
  refine ⟨Fintype.card S, e ∘ f, fun a => (e.symm a).val, by omega, by omega,
    e.surjective.comp hf, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · intro a
    obtain ⟨i, hi⟩ := (e.symm a).property
    change 0 < (e.symm a).val
    rw [← hi]
    exact hα i
  · intro i
    simp [f]

lemma core_smul {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.PosDef)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (c : ℝ) (hc : 0 < c) :
    Core.G K (fun i => c * a i) = c • Core.G K a := by
  have hE : Core.E (fun i => c * a i) = Real.sqrt c • Core.E a := by
    ext i j
    simp only [Core.E, diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact Real.sqrt_mul hc.le _
    · simp
  have hs := FixedPoints.Proofs.Core.deficit_formula.core_spec K a hK ha
  have heq : (c • Core.G K a) * K * (c • Core.G K a) =
      Core.E (fun i => c * a i) * (c • Core.G K a) * Core.E (fun i => c * a i) := by
    rw [hE]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs.2]
    have hscalar : c * c = Real.sqrt c * (c * Real.sqrt c) := by
      nlinarith [Real.sq_sqrt hc.le]
    rw [hscalar]
  have hu := FixedPoints.posEq_existsUnique K (Core.E (fun i => c * a i)) hK
    (Matrix.PosDef.diagonal (fun i => Real.sqrt_pos.mpr (mul_pos hc (ha i))))
  exact hu.unique (FixedPoints.Proofs.Core.deficit_formula.core_spec _ _ hK
    (fun i => mul_pos hc (ha i))) ⟨hs.1.smul hc, heq⟩

lemma finite_two (p : ℕ) (n r t : Fin 2 → ℝ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i < (p : ℝ)) :
    {α : Fin 2 → ℝ | Core.Normalized (Core.K0 p t) n r α}.Finite := by
  let K := Core.K0 p t
  let w : ℝ → Fin 2 → ℝ := fun z => ![1, Real.exp z]
  let g : ℝ → Fin 2 → ℝ := fun z i => (r i - 1) * w z i + Core.G K (w z) i i
  let f : ℝ → ℝ := fun z => n 1 * g z 0 - n 0 * g z 1
  have hK : K.PosDef := FixedPoints.Proofs.Core.deficit_formula.kernel_pd t ht hs
  have hw (z : ℝ) (i : Fin 2) : 0 < w z i := by
    fin_cases i
    · exact zero_lt_one
    · exact Real.exp_pos z
  have hwa (z : ℝ) : AnalyticAt ℝ w z := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_rexp
  have hga (z : ℝ) (i : Fin 2) : AnalyticAt ℝ (fun x => g x i) z := by
    have hg := (FixedPoints.Core.G_analytic ⟨K, hK.isHermitian⟩ (w z) hK (hw z)).comp_of_eq
      (analyticAt_const.prod (hwa z)) rfl
    exact (analyticAt_const.mul (analyticAt_pi_iff.mp (hwa z) i)).add
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hg i) i)
  have hfa (z) : AnalyticAt ℝ f z := by
    exact (analyticAt_const.mul (hga z 0)).sub (analyticAt_const.mul (hga z 1))
  have heps := (FixedPoints.Proofs.Core.G_loewner_bounds.kernel_bounds p t ht hs).1
  have hglo (z : ℝ) : r 0 ≤ g z 0 := by
    have hb := (FixedPoints.Core.G_diag_bounds t (w z) ht hs (hw z) 0).1
    change 1 ≤ Core.G K (w z) 0 0 at hb
    change r 0 ≤ (r 0 - 1) * 1 + Core.G K (w z) 0 0
    linarith
  have hghi (z : ℝ) : g z 1 ≤ (r 1 - 1 + (Core.eps p t)⁻¹) * Real.exp z := by
    have hb := (FixedPoints.Core.G_diag_bounds t (w z) ht hs (hw z) 1).2
    change Core.G K (w z) 1 1 ≤ Real.exp z / Core.eps p t at hb
    dsimp only [g, w, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_eq_mul_inv] at hb
    nlinarith
  let C := r 1 - 1 + (Core.eps p t)⁻¹
  have hC : 0 < C := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hr 1)) (inv_pos.mpr heps)
  let a := n 1 * r 0 / (2 * n 0 * C)
  have ha : 0 < a := div_pos (mul_pos (hn 1) (lt_of_lt_of_le zero_lt_one (hr 0)))
    (mul_pos (mul_pos (by norm_num) (hn 0)) hC)
  have hfne : ∃ z, f z ≠ 0 := by
    refine ⟨Real.log a, ne_of_gt ?_⟩
    have hlo := hglo (Real.log a)
    have hhi := hghi (Real.log a)
    rw [Real.exp_log ha] at hhi
    have hna : n 0 * C * a = n 1 * r 0 / 2 := by
      dsimp [a]
      field_simp [(hn 0).ne', hC.ne']
    dsimp only [f]
    change g (Real.log a) 1 ≤ C * a at hhi
    nlinarith [mul_le_mul_of_nonneg_left hlo (hn 1).le,
      mul_le_mul_of_nonneg_left hhi (hn 0).le,
      mul_pos (hn 1) (lt_of_lt_of_le zero_lt_one (hr 0))]
  let z : (Fin 2 → ℝ) → ℝ := fun α => Real.log (α 1 / α 0)
  have hrepr (α : Fin 2 → ℝ) (hα : Core.Normalized K n r α) :
      α = fun i => α 0 * w (z α) i := by
    funext i
    fin_cases i
    · simp [w]
    · dsimp [w, z]
      rw [Real.exp_log (div_pos (hα.1 1) (hα.1 0))]
      field_simp [(hα.1 0).ne']
  have hnorm (α : Fin 2 → ℝ) (hα : Core.Normalized K n r α) (i : Fin 2) :
      α 0 * g (z α) i = n i := by
    have hG : Core.G K α = α 0 • Core.G K (w (z α)) := by
      conv_lhs => rw [hrepr α hα]
      exact core_smul K hK (w (z α)) (hw _) (α 0) (hα.1 0)
    have hi := hα.2 i
    rw [hG] at hi
    have hiw := congrFun (hrepr α hα) i
    simp only [Matrix.smul_apply, smul_eq_mul] at hi
    dsimp only [g]
    rw [hiw] at hi
    nlinarith only [hi]
  have hzero (α : Fin 2 → ℝ) (hα : Core.Normalized K n r α) : f (z α) = 0 := by
    have h0 := hnorm α hα 0
    have h1 := hnorm α hα 1
    have hh : α 0 * f (z α) = 0 := by
      dsimp only [f]
      linear_combination n 1 * h0 - n 0 * h1
    exact (mul_eq_zero.mp hh).resolve_left (hα.1 0).ne'
  let L : Fin 2 → ℝ := fun i => n i / (r i - 1 + (Core.eps p t)⁻¹)
  let U : Fin 2 → ℝ := fun i => n i / r i
  have hL (i) : 0 < L i := div_pos (hn i)
    (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hr i)) (inv_pos.mpr heps))
  have hU (i) : 0 < U i := div_pos (hn i) (lt_of_lt_of_le zero_lt_one (hr i))
  have hbound (α : Fin 2 → ℝ) (hα : Core.Normalized K n r α) :
      z α ∈ Set.Icc (Real.log (L 1 / U 0)) (Real.log (U 1 / L 0)) := by
    have hb := FixedPoints.Core.weights_box p t n r ht hs hn hr α hα
    constructor
    · apply Real.log_le_log (div_pos (hL 1) (hU 0))
      exact div_le_div₀ (hα.1 1).le (hb 1).1 (hα.1 0) (hb 0).2
    · apply Real.log_le_log (div_pos (hα.1 1) (hα.1 0))
      exact div_le_div₀ (hU 1).le (hb 1).2 (hL 0) (hb 0).1
  have hinj : Set.InjOn z {α : Fin 2 → ℝ | Core.Normalized K n r α} := by
    intro α hα β hβ heq
    have h0 := hnorm α hα 0
    have h1 := hnorm β hβ 0
    rw [← heq] at h1
    have hgpos : 0 < g (z α) 0 := (lt_of_lt_of_le zero_lt_one (hr 0)).trans_le (hglo _)
    have hab : α 0 = β 0 := mul_right_cancel₀ hgpos.ne' (h0.trans h1.symm)
    calc
      α = fun i => α 0 * w (z α) i := hrepr α hα
      _ = fun i => β 0 * w (z β) i := by rw [hab, heq]
      _ = β := (hrepr β hβ).symm
  have hfin := FixedPoints.Proofs.PartialCoreFinite.finiteness_of_core_roots_under_partial.finite_analytic_zeros
    f hfa hfne (Real.log (L 1 / U 0)) (Real.log (U 1 / L 0))
  exact Set.Finite.of_injOn (f := z)
    (t := {x | f x = 0} ∩ Set.Icc (Real.log (L 1 / U 0)) (Real.log (U 1 / L 0)))
    (fun α hα => ⟨hzero α hα, hbound α hα⟩) hinj hfin

lemma finite_one (p : ℕ) (n r t : Fin 1 → ℝ)
    (hn : ∀ i, 0 < n i) (_hr : ∀ i, 1 ≤ r i)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i < (p : ℝ)) :
    {α : Fin 1 → ℝ | Core.Normalized (Core.K0 p t) n r α}.Finite := by
  let K := Core.K0 p t
  have hK : K.PosDef := FixedPoints.Proofs.Core.deficit_formula.kernel_pd t ht hs
  have heq (α : Fin 1 → ℝ) (hα : Core.Normalized K n r α) :
      α 0 * (r 0 - 1 + Core.G K (fun _ => 1) 0 0) = n 0 := by
    have hre : α = fun _ => α 0 * 1 := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    have hG : Core.G K α = α 0 • Core.G K (fun _ => 1) := by
      conv_lhs => rw [hre]
      exact core_smul K hK (fun _ => 1) (fun _ => zero_lt_one) (α 0) (hα.1 0)
    have h := hα.2 0
    rw [hG] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    nlinarith only [h]
  apply Set.Subsingleton.finite
  intro α hα β hβ
  have h0 := heq α hα
  have h1 := heq β hβ
  have hc : r 0 - 1 + Core.G K (fun _ => 1) 0 0 ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at h0
    exact (hn 0).ne' h0.symm
  have hab : α 0 = β 0 := mul_right_cancel₀ hc (h0.trans h1.symm)
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa only [hi] using hab

lemma finite_small (m p : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (n r t : Fin m → ℝ) (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i < (p : ℝ)) :
    {α : Fin m → ℝ | Core.Normalized (Core.K0 p t) n r α}.Finite := by
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · exact finite_one p n r t hn hr ht hs
  · exact finite_two p n r t hn hr ht hs

lemma block_rank {m k : ℕ} (b : Fin m → Fin k) (r : Fin m → ℝ)
    (hb : Function.Surjective b) (hr : ∀ i, 1 ≤ r i) (a : Fin k) :
    1 ≤ ∑ i : Fin m, if b i = a then r i else 0 := by
  classical
  obtain ⟨i, hi⟩ := hb a
  have hs := Finset.single_le_sum
    (s := Finset.univ) (f := fun j => if b j = a then r j else 0)
    (fun j _ => by split_ifs; exact le_trans zero_le_one (hr j); exact le_rfl)
    (Finset.mem_univ i)
  have hsi : r i ≤ ∑ j : Fin m, if b j = a then r j else 0 := by
    simpa only [if_pos hi] using hs
  exact (hr i).trans hsi

lemma finite_repeated (p : ℕ) (n r t : Fin 3 → ℝ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 1 ≤ r i)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i < (p : ℝ)) :
    {α : Fin 3 → ℝ | (∀ i, 0 < α i) ∧ Core.Normalized (Core.K0 p t) n r α ∧
      ∃ i j, i ≠ j ∧ α i = α j}.Finite := by
  classical
  let block {m : ℕ} (b : Fin 3 → Fin m) (v : Fin 3 → ℝ) : Fin m → ℝ :=
    fun a => ∑ i, if b i = a then v i else 0
  let branch (m : Fin 3) (b : Fin 3 → Fin m.val) : Set (Fin 3 → ℝ) :=
    {α | Function.Surjective b ∧ ∃ γ : Fin m.val → ℝ,
      Core.Normalized (Core.K0 p (block b t)) (block b n) (block b r) γ ∧
      α = fun i => γ (b i)}
  have hbranch (m : Fin 3) (b : Fin 3 → Fin m.val) : (branch m b).Finite := by
    by_cases hb : Function.Surjective b
    · have hm1 : 1 ≤ m.val := by have := (b 0).isLt; omega
      have hT : ∀ a, 0 < block b t a := block_pos b t hb ht
      have hsum : ∑ a, block b t a < (p : ℝ) := by
        simpa only [block, block_sum] using hs
      have hfin := finite_small m.val p hm1 (by omega)
        (block b n) (block b r) (block b t) (block_pos b n hb hn)
        (block_rank b r hb hr) hT hsum
      apply (hfin.image (fun γ : Fin m.val → ℝ => fun i : Fin 3 => γ (b i))).subset
      rintro α ⟨_, γ, hg, rfl⟩
      exact ⟨γ, hg, rfl⟩
    · have he : branch m b = ∅ := by
        ext α
        simp [branch, hb]
      rw [he]
      exact Set.finite_empty
  have hall : (⋃ m : Fin 3, ⋃ b : Fin 3 → Fin m.val, branch m b).Finite :=
    Set.finite_iUnion (fun m => Set.finite_iUnion (hbranch m))
  apply hall.subset
  rintro α ⟨hα, hnorm, hrep⟩
  obtain ⟨m, b, γ, hm1, hm2, hb, hginj, hg, ha⟩ := weight_partition α hα hrep
  have hT : ∀ a, 0 < block b t a := block_pos b t hb ht
  have hαeq : α = fun i => γ (b i) := funext ha
  have hm := (normalization_iff p b n r t (block b n) (block b r) (block b t) γ
    ht hs hT hg (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mp (hαeq ▸ hnorm)
  exact Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, Set.mem_iUnion.mpr ⟨b, hb, γ, hm.1, hαeq⟩⟩

theorem solution :
    ∀ (p : ℕ) (n r t : Fin 3 → ℝ),
  (∀ i, 0 < n i) →
  (∀ i, 1 ≤ r i) →
  (∀ i, 0 < t i) →
  (∑ i, t i) < (p : ℝ) →
  (∀ (α : Fin 3 → ℝ), (∀ i, 0 < α i) →
    ((Core.Normalized (Core.K0 p t) n r α ∧
        ∃ i j : Fin 3, i ≠ j ∧ α i = α j) ↔
      ∃ (m : ℕ) (b : Fin 3 → Fin m) (γ N R T : Fin m → ℝ),
        1 ≤ m ∧ m ≤ 2 ∧
        Function.Surjective b ∧ Function.Injective γ ∧
        (∀ a, 0 < γ a) ∧
        (∀ i, α i = γ (b i)) ∧
        (∀ a,
          N a = ∑ i : Fin 3, if b i = a then n i else 0) ∧
        (∀ a,
          R a = ∑ i : Fin 3, if b i = a then r i else 0) ∧
        (∀ a,
          T a = ∑ i : Fin 3, if b i = a then t i else 0) ∧
        (∀ a, 0 < T a) ∧ (∑ a, T a) < (p : ℝ) ∧
        Core.Normalized (Core.K0 p T) N R γ ∧
        (∀ i : Fin 3,
          γ (b i) * (r i - (t i / T (b i)) * R (b i)) =
            n i - (t i / T (b i)) * N (b i)))) ∧
  Set.Finite {α : Fin 3 → ℝ |
    (∀ i, 0 < α i) ∧
    Core.Normalized (Core.K0 p t) n r α ∧
    ∃ i j : Fin 3, i ≠ j ∧ α i = α j} := by
  classical
  intro p n r t hn hr ht hs
  constructor
  · intro α hα
    constructor
    · rintro ⟨h, hrep⟩
      obtain ⟨m, b, γ, hm1, hm2, hb, hginj, hg, ha⟩ := weight_partition α hα hrep
      let N := fun a => ∑ i, if b i = a then n i else 0
      let R := fun a => ∑ i, if b i = a then r i else 0
      let T := fun a => ∑ i, if b i = a then t i else 0
      have hT : ∀ a, 0 < T a := block_pos b t hb ht
      have hTs : ∑ a, T a < (p : ℝ) := by
        simpa only [T, block_sum] using hs
      have heq : α = fun i => γ (b i) := funext ha
      have hm := (normalization_iff p b n r t N R T γ ht hs hT hg
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mp (heq ▸ h)
      exact ⟨m, b, γ, N, R, T, hm1, hm2, hb, hginj, hg, ha,
        (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), hT, hTs, hm⟩
    · rintro ⟨m, b, γ, N, R, T, hm1, hm2, hb, hginj, hg, ha,
        hNs, hRs, hTs, hT, hsum, hm, hf⟩
      have heq : α = fun i => γ (b i) := funext ha
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact (normalization_iff p b n r t N R T γ ht hs hT hg hNs hRs hTs).mpr ⟨hm, hf⟩
      · by_contra hno
        have hinj : Function.Injective b := by
          intro i j hij
          by_contra hne
          exact hno ⟨i, j, hne, (ha i).trans ((congrArg γ hij).trans (ha j).symm)⟩
        have hc := Fintype.card_le_of_injective b hinj
        simp only [Fintype.card_fin] at hc
        omega
  · exact finite_repeated p n r t hn hr ht hs

end FixedPoints.Proofs.EqualWeightMerging.finiteness_of_repeated_weight_order_three
