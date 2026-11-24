import FixedPoints.Defs
import FixedPoints.TwoCore
import FixedPoints.Cards.posEq_existsUnique
open FixedPoints.TwoCoreAlgebraic
namespace FixedPoints.Proofs.TwoCoreAlgebraic.explicit_reconstruction_of_the_order_two

open Matrix FixedPoints

lemma pd_two (a b c : ℝ) (ha : 0 < a) (hd : 0 < a*c-b^2) :
    (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  · intro x hx
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, of_apply,
      cons_val_zero, cons_val_one]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, h1]
      have hpos := mul_pos ha (sq_pos_of_ne_zero h0)
      simpa [h1, pow_two, mul_comm, mul_left_comm] using hpos
    · have hpos := mul_pos hd (sq_pos_of_ne_zero h1)
      have hsq := sq_nonneg (a*x 0+b*x 1)
      have heq : a * (x 0*(a*x 0+b*x 1)+x 1*(b*x 0+c*x 1)) =
          (a*x 0+b*x 1)^2+(a*c-b^2)*(x 1)^2 := by ring
      have hm : 0 < a * (x 0*(a*x 0+b*x 1)+x 1*(b*x 0+c*x 1)) := by linarith
      exact (mul_pos_iff_of_pos_left ha).mp hm

lemma scalar (u v e q z w : ℝ) (he : e ≠ 0) (hl : 1+w ≠ 0)
    (hm : z^2+w ≠ 0) (hd : z^2-z+1+w ≠ 0)
    (huv : u*v=e+q^2)
    (hc : e*w*(z^2-z+1+w)^2=q^2*z^2*(z-1)^2) :
    let a := v/e*z^2/(1+w)
    let b := z^2*q/(e*(z^2-z+1+w))
    let c := u/e*z^2/(z^2+w)
    a*c-b^2=z^2/e ∧ u*a+v*c-2*q*b=z^2+1+w := by
  have hd' : z*(z-1)+1+w ≠ 0 := by convert hd using 1; ring
  dsimp
  constructor
  · field_simp [he, hl, hm, hd']
    linear_combination z^4*(z^2-z+1+w)^2 * huv - z^2*(z^2+1+w)*hc
  · field_simp [he, hl, hm, hd']
    linear_combination z^2*(z^2-z+1+w)*(z^2+1+2*w)*huv -
      (w+z^2+z+1)*hc

lemma unscaled (u v e q z w : ℝ) (hu : 0 < u) (hv : 0 < v)
    (he : 0 < e) (hz : 0 < z) (hw : 0 ≤ w)
    (huv : u*v=e+q^2)
    (hc : e*w*(z^2-z+1+w)^2=q^2*z^2*(z-1)^2) :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![v/e*z^2/(1+w), z^2*q/(e*(z^2-z+1+w));
         z^2*q/(e*(z^2-z+1+w)), u/e*z^2/(z^2+w)]
    M.PosDef ∧ M * !![u,-q;-q,v] * M =
      diagonal ![z,1] * M * diagonal ![z,1] := by
  have hl : 0 < 1+w := by linarith
  have hm : 0 < z^2+w := by positivity
  have hd : 0 < z^2-z+1+w := by nlinarith [sq_nonneg (z-1/2)]
  obtain ⟨hdet, htr⟩ := scalar u v e q z w he.ne' hl.ne' hm.ne' hd.ne' huv hc
  dsimp at hdet htr ⊢
  set a := v/e*z^2/(1+w)
  set b := z^2*q/(e*(z^2-z+1+w))
  set c := u/e*z^2/(z^2+w)
  have ha : (1+w)*a=v*z^2/e := by dsimp [a]; field_simp
  have hb : (z^2-z+1+w)*b=q*z^2/e := by
    dsimp [b]
    have hd' : z*(z-1)+1+w ≠ 0 := by nlinarith
    field_simp [he.ne', hd']
  have hc' : (z^2+w)*c=u*z^2/e := by dsimp [c]; field_simp
  constructor
  · apply pd_two
    · dsimp [a]; positivity
    · rw [hdet]; positivity
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] 
    · linear_combination a*htr-v*hdet+ha
    · linear_combination b*htr-q*hdet+hb
    · linear_combination b*htr-q*hdet+hb
    · linear_combination c*htr-u*hdet+hc'

lemma scaled (K M : Matrix (Fin 2) (Fin 2) ℝ) (s z : ℝ)
    (hs : 0 < s) (hz : 0 < z)
    (hM : M * K * M = diagonal ![z,1] * M * diagonal ![z,1]) :
    (s • M) * K * (s • M) =
      Core.E ![s*z^2,s] * (s • M) * Core.E ![s*z^2,s] := by
  have hE : Core.E ![s*z^2,s] = Real.sqrt s • diagonal ![z,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Core.E, Matrix.diagonal, Real.sqrt_mul hs.le, Real.sqrt_sq hz.le]
  rw [hE]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hM]
  have hr : Real.sqrt s * (s * Real.sqrt s) = s*s := by
    nlinarith [Real.sq_sqrt hs.le]
  rw [hr]

lemma kernel_form (p : ℕ) (t : Fin 2 → ℝ) (hp : 0 < p)
    (ht0 : 0 < t 0) (ht1 : 0 < t 1) :
    Core.K0 p t = !![1-TwoCore.A p t, -Real.sqrt (TwoCore.A p t * TwoCore.B p t);
      -Real.sqrt (TwoCore.A p t * TwoCore.B p t), 1-TwoCore.B p t] := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq : Real.sqrt (TwoCore.A p t * TwoCore.B p t) =
      Real.sqrt (t 0) * Real.sqrt (t 1) / (p : ℝ) := by
    rw [TwoCore.A, TwoCore.B, div_mul_div_comm]
    rw [Real.sqrt_div (mul_nonneg ht0.le ht1.le), Real.sqrt_mul ht0.le]
    rw [← pow_two, Real.sqrt_sq hp'.le]
  rw [hq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Core.K0, Core.K, Core.q, TwoCore.A, TwoCore.B, Matrix.vecMulVec,
      mul_comm, Real.mul_self_sqrt ht0.le,
      Real.mul_self_sqrt ht1.le, div_eq_mul_inv]

theorem solution :
    ∀ (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ) (z w : ℝ),
  0 < p →
  0 < t 0 → 0 < t 1 → t 0 + t 1 < (p : ℝ) →
  0 < n 0 → 0 < n 1 → (∀ i, 1 ≤ r i) →
  0 < z → 0 ≤ w →
  TwoCore.cubic p t z w = 0 →
  TwoCore.normResidual p t n r z w = 0 →
  Core.G (Core.K0 p t) (TwoCore.alpha p t n r z w) =
      TwoCore.explicitCore p t n r z w ∧
    (TwoCore.explicitCore p t n r z w).PosDef := by
  intro p t n r z w hp ht0 ht1 hsum hn0 _hn1 hr hz hw hc _hnorm
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let A := TwoCore.A p t
  let B := TwoCore.B p t
  let e := Core.eps p t
  let q := Real.sqrt (A*B)
  have hA : 0 < A := div_pos ht0 hp'
  have hB : 0 < B := div_pos ht1 hp'
  have hAB : A+B < 1 := by
    dsimp [A, B, TwoCore.A, TwoCore.B]
    rw [← add_div]
    exact (div_lt_one hp').mpr hsum
  have heq : e=1-A-B := by
    dsimp [e, Core.eps, A, B, TwoCore.A, TwoCore.B]
    rw [Fin.sum_univ_two, add_div]
    ring
  have he : 0 < e := by rw [heq]; linarith
  have hu : 0 < 1-A := by linarith
  have hv : 0 < 1-B := by linarith
  have hq : q^2=A*B := Real.sq_sqrt (mul_pos hA hB).le
  have huv : (1-A)*(1-B)=e+q^2 := by rw [heq, hq]; ring
  have hpoly : e*w*(z^2-z+1+w)^2=q^2*z^2*(z-1)^2 := by
    change w*(z^2-z+1+w)^2-A*B/e*z^2*(z-1)^2=0 at hc
    have hc' := sub_eq_zero.mp hc
    rw [hq]
    calc
      e*w*(z^2-z+1+w)^2 = e*(w*(z^2-z+1+w)^2) := by ring
      _ = e*(A*B/e*z^2*(z-1)^2) := by rw [hc']
      _ = A*B*z^2*(z-1)^2 := by field_simp
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![TwoCore.g1 p t z w, z^2*q/(e*(TwoCore.C z+w));
       z^2*q/(e*(TwoCore.C z+w)), TwoCore.g2 p t z w]
  have hM := unscaled (1-A) (1-B) e q z w hu hv he hz hw huv hpoly
  change M.PosDef ∧ M * !![1-A,-q;-q,1-B] * M =
    diagonal ![z,1] * M * diagonal ![z,1] at hM
  have hKform := kernel_form p t hp ht0 ht1
  change Core.K0 p t = !![1-A,-q;-q,1-B] at hKform
  rw [← hKform] at hM
  have hK : (Core.K0 p t).PosDef := by
    rw [hKform]
    apply pd_two _ _ _ hu
    nlinarith [huv]
  have hg1 : 0 < TwoCore.g1 p t z w := by
    change 0 < (1-B)/e*z^2/(1+w)
    positivity
  have hs : 0 < TwoCore.s p t n r z w := by
    apply div_pos hn0
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (TwoCore.rho_nonneg r 0 (hr 0)) (sq_nonneg z)) hg1
  have hX : (TwoCore.explicitCore p t n r z w).PosDef := hM.1.smul hs
  have hXeq := scaled (Core.K0 p t) M (TwoCore.s p t n r z w) z hs hz hM.2
  change TwoCore.explicitCore p t n r z w * Core.K0 p t *
    TwoCore.explicitCore p t n r z w =
    Core.E (TwoCore.alpha p t n r z w) * TwoCore.explicitCore p t n r z w *
      Core.E (TwoCore.alpha p t n r z w) at hXeq
  have hα : ∀ i, 0 < TwoCore.alpha p t n r z w i := by
    intro i
    fin_cases i <;> simp only [TwoCore.alpha, cons_val_zero, cons_val_one]
    · exact mul_pos hs (sq_pos_of_pos hz)
    · exact hs
  have hE : (Core.E (TwoCore.alpha p t n r z w)).PosDef :=
    Matrix.PosDef.diagonal fun i => Real.sqrt_pos.mpr (hα i)
  have huniq := FixedPoints.posEq_existsUnique (Core.K0 p t)
    (Core.E (TwoCore.alpha p t n r z w)) hK hE
  refine ⟨?_, hX⟩
  unfold Core.G
  rw [dif_pos huniq]
  exact huniq.unique (Classical.choose_spec huniq.exists) ⟨hX, hXeq⟩

end FixedPoints.Proofs.TwoCoreAlgebraic.explicit_reconstruction_of_the_order_two
