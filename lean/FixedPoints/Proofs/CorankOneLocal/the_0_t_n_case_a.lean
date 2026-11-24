import FixedPoints.Defs
open Matrix
open scoped BigOperators
open FixedPoints.CorankOneLocal
namespace FixedPoints.Proofs.CorankOneLocal.the_0_t_n_case_a

lemma kernel_vector {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : FixedPoints.IsOrthProj P) (hr : P.rank = n-1) :
    ∃ u : Fin n → ℝ, (∑ i, u i ^ 2) = 1 ∧ P = 1 - Matrix.vecMulVec u u := by
  classical
  let K := LinearMap.ker P.mulVecLin
  have hdim : Module.finrank ℝ K = 1 := by
    have hh := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    change P.rank + Module.finrank ℝ K = Module.finrank ℝ (Fin n → ℝ) at hh
    simp only [Module.finrank_pi, Fintype.card_fin] at hh
    omega
  obtain ⟨v, hv, hspan⟩ := (finrank_eq_one_iff').mp hdim
  let w : Fin n → ℝ := v.val
  have hw : w ≠ 0 := by
    intro hh
    apply hv
    exact Subtype.ext hh
  have hPw : P *ᵥ w = 0 := v.property
  let s : ℝ := ∑ i, w i ^ 2
  have hs : 0 < s := by
    have hnonneg : 0 ≤ s := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
    have hnz : s ≠ 0 := by
      intro hz
      apply hw
      funext i
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (w i))).mp hz i (Finset.mem_univ i)
      exact eq_zero_of_pow_eq_zero hh
    exact lt_of_le_of_ne hnonneg (Ne.symm hnz)
  have hcol (j : Fin n) : ∃ c : ℝ, ∀ i, (1 - P) i j = c * w i := by
    let x : Fin n → ℝ := (1-P) *ᵥ Pi.single j 1
    have hx : x ∈ K := by
      change P *ᵥ ((1-P) *ᵥ Pi.single j 1) = 0
      rw [mulVec_mulVec, mul_sub, mul_one, hP.1, sub_self, zero_mulVec]
    obtain ⟨c, hc⟩ := hspan ⟨x,hx⟩
    refine ⟨c, fun i => ?_⟩
    have hi := congrArg (fun z : K => z.val i) hc
    simpa [x, w, mulVec_single_one] using hi.symm
  have hentry (i j : Fin n) : (1-P) i j = w i * w j / s := by
    obtain ⟨c,hc⟩ := hcol j
    have hsum : ∑ k, w k * ((1-P) k j) = w j := by
      have hpj := congrFun hPw j
      have hsym (k : Fin n) : P k j = P j k := congrFun (congrFun hP.2 j) k
      simp only [mulVec, dotProduct, Pi.zero_apply] at hpj
      simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hone : (∑ k, w k * (1 : Matrix (Fin n) (Fin n) ℝ) k j) = w j := by
        simp [Matrix.one_apply, mul_ite]
      rw [hone]
      have hp : (∑ k, w k * P k j) = 0 := by
        simpa only [hsym, mul_comm] using hpj
      rw [hp, sub_zero]
    have hcs : c * s = w j := by
      rw [← hsum]
      simp only [s, Finset.mul_sum, hc]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hc]
    field_simp
    calc
      c * w i * s = w i * (c * s) := by ring
      _ = w i * w j := by rw [hcs]
  let u : Fin n → ℝ := fun i => w i / Real.sqrt s
  refine ⟨u, ?_, ?_⟩
  · simp only [u, div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt (le_of_lt hs)]
    exact div_self (ne_of_gt hs)
  · ext i j
    have he := hentry i j
    simp only [Matrix.sub_apply, vecMulVec_apply]
    have hu : u i * u j = w i * w j / s := by
      dsimp [u]
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (le_of_lt hs)]
    rw [hu]
    simp only [Matrix.sub_apply] at he
    linarith

lemma projection_ones_formula {n : ℕ} (u : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P = 1 - vecMulVec u u) :
    ∀ i, (P *ᵥ FixedPoints.ones n) i = 1 - (∑ j, u j) * u i := by
  intro i
  rw [hP, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp [FixedPoints.ones, dotProduct, mul_comm]

lemma projection_t_formula {n : ℕ} (u : Fin n → ℝ)
    (hu : (∑ i, u i ^ 2) = 1)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P = 1 - vecMulVec u u)
    (t : ℝ) (ht : (∑ i, ((P *ᵥ FixedPoints.ones n) i) ^ 2) = t) :
    t = (n : ℝ) - (∑ i, u i) ^ 2 := by
  have hsum : (∑ i, (1 - (∑ j, u j) * u i) ^ 2) =
      (n : ℝ) - 2 * (∑ j, u j) * (∑ i, u i) + (∑ j, u j) ^ 2 * (∑ i, u i ^ 2) := by
    simp_rw [show ∀ x s : ℝ, (1 - s * x) ^ 2 = 1 - 2 * s * x + s ^ 2 * x ^ 2 by intros; ring]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [projection_ones_formula u P hP] at ht
  rw [hu] at hsum
  linarith

lemma quadratic_two_values {n : ℕ} (u : Fin n → ℝ)
    (hu : (∑ i, u i ^ 2) = 1) (hs : 0 < ∑ i, u i)
    (ht : (∑ i, u i) ^ 2 < (n : ℝ))
    (A B C : ℝ) (hA : A ≤ 0) (hB : B < 0)
    (hq : ∀ i, A * u i ^ 2 + B * u i + C = 0) :
    ∃ a b : ℝ, 0 < a ∧ b < -a ∧
      (∀ i, u i = a ∨ u i = b) ∧
      (∃ i, u i = a) ∧ (∃ i, u i = b) ∧ A * (a + b) + B = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < u i := by
    by_contra h
    push_neg at h
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    linarith
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ u i := by
    by_contra h
    push_neg at h
    have hs' : (∑ j, u j) = (n : ℝ) * u i := by simp [h]
    have hu' : (n : ℝ) * u i ^ 2 = 1 := by simpa [h] using hu
    rw [hs'] at ht
    nlinarith [mul_eq_mul_left_iff.mp (congrArg (fun x : ℝ => (n : ℝ) * x) hu')]
  have hij : u i - u j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
  have hfactor : (u i - u j) * (A * (u i + u j) + B) = 0 := by
    nlinarith [hq i, hq j]
  have hsum : A * (u i + u j) + B = 0 := (mul_eq_zero.mp hfactor).resolve_left hij
  have hsumneg : u i + u j < 0 := by
    by_contra h
    have : A * (u i + u j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (le_of_not_gt h)
    linarith
  have hAn : A ≠ 0 := by intro hz; rw [hz] at hsum; linarith
  refine ⟨u i, u j, hi, by linarith, ?_, ⟨i, rfl⟩, ⟨j, rfl⟩, hsum⟩
  intro l
  have hf : A * (u l - u i) * (u l - u j) = 0 := by
    calc
      A * (u l - u i) * (u l - u j) =
          (A * u l ^ 2 + B * u l + C) - (A * u i ^ 2 + B * u i + C) -
            (u l - u i) * (A * (u i + u j) + B) := by ring
      _ = 0 := by rw [hq l, hq i, hsum]; ring
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hAn))
  · exact Or.inr (sub_eq_zero.mp h)

lemma orient_vector {n : ℕ} (u : Fin n → ℝ)
    (hu : (∑ i, u i ^ 2) = 1)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P = 1 - vecMulVec u u)
    (t : ℝ) (ht : (∑ i, ((P *ᵥ FixedPoints.ones n) i) ^ 2) = t)
    (htn : t < (n : ℝ)) :
    ∃ v : Fin n → ℝ, (∑ i, v i ^ 2) = 1 ∧ P = 1 - vecMulVec v v ∧
      0 < ∑ i, v i ∧ t = (n : ℝ) - (∑ i, v i) ^ 2 := by
  have htf := projection_t_formula u hu P hP t ht
  by_cases hs : 0 < ∑ i, u i
  · exact ⟨u, hu, hP, hs, htf⟩
  · refine ⟨fun i => -u i, ?_, ?_, ?_, ?_⟩
    · simpa only [neg_sq] using hu
    · rw [hP]
      congr 1
      ext i j
      simp [vecMulVec]
    · rw [Finset.sum_neg_distrib]
      have : (∑ i, u i) ≠ 0 := by intro h; rw [h] at htf; linarith
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hs) this)
    · simpa only [Finset.sum_neg_distrib, neg_sq] using htf

lemma rows_quadratic {n : ℕ} (u : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P = 1 - vecMulVec u u)
    (g α t : ℝ) (ht : 0 < t)
    (hrow : ∀ i, α * P i i + (g - α) * ((P *ᵥ FixedPoints.ones n) i / Real.sqrt t) ^ 2 = 1) :
    ∀ i, ((g - α) * (∑ j, u j) ^ 2 - α * t) * u i ^ 2 -
      2 * (g - α) * (∑ j, u j) * u i + (α * t + (g - α) - t) = 0 := by
  intro i
  have hr := hrow i
  have hd : P i i = 1 - u i ^ 2 := by
    rw [hP]
    simp [Matrix.sub_apply, vecMulVec, pow_two]
  rw [hd, projection_ones_formula u P hP, div_pow, Real.sq_sqrt ht.le] at hr
  field_simp [ne_of_gt ht] at hr
  nlinarith only [hr]

theorem two_values_counts {n : ℕ} (u : Fin n → ℝ) (a b : ℝ)
    (hab : a ≠ b) (hv : ∀ i, u i = a ∨ u i = b)
    (ha : ∃ i, u i = a) (hb : ∃ i, u i = b) :
    ∃ m k : ℕ, 1 ≤ m ∧ 1 ≤ k ∧ m + k = n ∧
      (∑ i, u i) = (m : ℝ) * a + (k : ℝ) * b ∧
      (∑ i, u i ^ 2) = (m : ℝ) * a ^ 2 + (k : ℝ) * b ^ 2 ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i, u (σ i) = if i.val < m then a else b := by
  classical
  let A := {i : Fin n // u i = a}
  let B := {i : Fin n // u i ≠ a}
  let m := Fintype.card A
  let k := Fintype.card B
  have hm : 1 ≤ m := by
    obtain ⟨i, hi⟩ := ha
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have hk : 1 ≤ k := by
    obtain ⟨i, hi⟩ := hb
    exact Fintype.card_pos_iff.mpr ⟨⟨i, by simpa [hi] using hab.symm⟩⟩
  have htotal : m + k = n := by
    simpa [m, k, A, B] using Fintype.card_congr (Equiv.sumCompl (fun i : Fin n => u i = a))
  have hA : ∀ i : A, u i = a := fun i => i.property
  have hB : ∀ i : B, u i = b := fun i => (hv i).resolve_left i.property
  have hsum : (∑ i, u i) = (m : ℝ) * a + (k : ℝ) * b := by
    calc
      (∑ i, u i) = (∑ i : A, u i) + ∑ i : B, u i :=
        (Fintype.sum_subtype_add_sum_subtype (fun i => u i = a) u).symm
      _ = (m : ℝ) * a + (k : ℝ) * b := by simp [hA, hB, m, k]
  have hsq : (∑ i, u i ^ 2) = (m : ℝ) * a ^ 2 + (k : ℝ) * b ^ 2 := by
    calc
      (∑ i, u i ^ 2) = (∑ i : A, u i ^ 2) + ∑ i : B, u i ^ 2 :=
        (Fintype.sum_subtype_add_sum_subtype (fun i => u i = a) (fun i => u i ^ 2)).symm
      _ = (m : ℝ) * a ^ 2 + (k : ℝ) * b ^ 2 := by simp [hA, hB, m, k]
  have hmn : m ≤ n := by omega
  let eT : {i : Fin n // i.val < m} ≃ Fin m :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, i.isLt⟩
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
  let e : {i : Fin n // i.val < m} ≃ {i : Fin n // u i = a} :=
    eT.trans (Fintype.equivFin A).symm
  refine ⟨m, k, hm, hk, htotal, hsum, hsq, e.extendSubtype, ?_⟩
  intro i
  by_cases hi : i.val < m
  · rw [if_pos hi]
    exact e.extendSubtype_mem i hi
  · rw [if_neg hi]
    exact (hv (e.extendSubtype i)).resolve_left (e.extendSubtype_not_mem i hi)

lemma parameter_algebra (n m k : ℕ) (a b s α g t : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (hb : b < -a) (hs : 0 < s)
    (hα : 0 < α) (hmk : m + k = n)
    (hsdef : s = (m : ℝ)*a + (k : ℝ)*b)
    (hnorm : (m : ℝ)*a^2 + (k : ℝ)*b^2 = 1)
    (ht : t = (n : ℝ) - s^2)
    (htrace : g + ((n : ℝ)-2)*α = (n : ℝ))
    (hroot : ((g-α)*s^2 - α*t)*(a+b) - 2*(g-α)*s = 0) :
    ∃ h J : ℝ,
      k < m ∧ 1 < h ∧ h < (m : ℝ)/(k : ℝ) ∧
      a = 1 / Real.sqrt ((m : ℝ)+(k : ℝ)*h^2) ∧ b = -h*a ∧
      t = ((m : ℝ)*(k : ℝ)*(1+h)^2)/((m : ℝ)+(k : ℝ)*h^2) ∧
      J = ((m : ℝ)*(k : ℝ)*(h^2-1))/((m : ℝ)^2-(k : ℝ)^2*h^2) ∧
      α = (n : ℝ)/((n : ℝ)-1+J) ∧
      α = ((m : ℝ)^2-(k : ℝ)^2*h^2)/
        ((m : ℝ)*((m : ℝ)-1)-(k : ℝ)*((k : ℝ)-1)*h^2) := by
  let h : ℝ := -b/a
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hn : (n : ℝ) = (m : ℝ)+(k : ℝ) := by exact_mod_cast hmk.symm
  have hbdef : b = -h*a := by dsimp [h]; field_simp
  have hh : 1 < h := by dsimp [h]; apply (lt_div_iff₀ ha).2; linarith
  have hsform : s = a*((m : ℝ)-(k : ℝ)*h) := by rw [hsdef, hbdef]; ring
  have hL : 0 < (m : ℝ)-(k : ℝ)*h := by nlinarith only [hsform, hs, ha]
  have hkm : (k : ℝ) < m := by nlinarith only [hL, hkpos, hh]
  have hkmnat : k < m := by exact_mod_cast hkm
  have hmpos : (0 : ℝ) < m := lt_trans hkpos hkm
  have hbound : h < (m : ℝ)/(k : ℝ) := (lt_div_iff₀ hkpos).2 (by linarith)
  let D : ℝ := (m : ℝ)+(k : ℝ)*h^2
  let L : ℝ := (m : ℝ)-(k : ℝ)*h
  let F : ℝ := (m : ℝ)^2-(k : ℝ)^2*h^2
  let E : ℝ := (m : ℝ)*((m : ℝ)-1)-(k : ℝ)*((k : ℝ)-1)*h^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hDa : D*a^2 = 1 := by rw [hbdef] at hnorm; dsimp [D]; nlinarith only [hnorm]
  have hsL : s = a*L := hsform
  have hF : 0 < F := by
    have hplus : 0 < (m : ℝ)+(k : ℝ)*h := by positivity
    have hf : F = ((m : ℝ)-(k : ℝ)*h)*((m : ℝ)+(k : ℝ)*h) := by dsimp [F]; ring
    rw [hf]; exact mul_pos hL hplus
  have haform : a = 1 / Real.sqrt D := by
    have hsq : Real.sqrt D * a = 1 := by
      have hz := Real.sq_sqrt (le_of_lt hD)
      have hp : 0 < Real.sqrt D * a := mul_pos (Real.sqrt_pos.2 hD) ha
      have hsq2 : (Real.sqrt D*a)^2 = 1 := by
        rw [mul_pow, hz, hDa]
      nlinarith only [hsq2, hp]
    apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.2 hD))).2
    simpa [mul_comm] using hsq
  have htD : t*D = (m : ℝ)*(k : ℝ)*(1+h)^2 := by
    rw [ht, hsL, hn]
    dsimp [D, L] at *
    linear_combination -((m : ℝ)-(k : ℝ)*h)^2*hDa
  have hq : (g*L^2 - α*(n : ℝ)*D)*(1-h)-2*(g-α)*L*D = 0 := by
    have htemp : a*((g*L^2 - α*(n : ℝ)*D)*(1-h)-2*(g-α)*L*D) = 0 := by
      rw [ht, hsL, hbdef] at hroot
      linear_combination D*hroot - (g*L^2*a*(1-h))*hDa
    exact (mul_eq_zero.mp htemp).resolve_left ha0
  have hαE : α*E = F := by
    have hfactor : (h+1)*(n : ℝ)*(α*E-F) = 0 := by
      dsimp [D, L, E, F] at *
      rw [hn] at htrace hq ⊢
      linear_combination hq - ((1-h)*((m : ℝ)-(k : ℝ)*h)^2-2*((m : ℝ)-(k : ℝ)*h)*((m : ℝ)+(k : ℝ)*h^2))*htrace
    have hnp : (0 : ℝ) < n := by rw [hn]; positivity
    exact (mul_eq_zero.mp hfactor).resolve_left (ne_of_gt (mul_pos (by linarith) hnp)) |> eq_of_sub_eq_zero
  have hE : 0 < E := by nlinarith only [hαE, hα, hF]
  let J : ℝ := (m : ℝ)*(k : ℝ)*(h^2-1)/F
  have hJF : J*F = (m : ℝ)*(k : ℝ)*(h^2-1) := by
    dsimp [J]; field_simp
  have hdenid : ((n : ℝ)-1+J)*F = (n : ℝ)*E := by
    rw [hn]
    dsimp [E, F] at *
    linear_combination hJF
  have hdenpos : 0 < (n : ℝ)-1+J := by
    have hnp : (0 : ℝ) < n := by rw [hn]; positivity
    have := mul_pos hnp hE
    nlinarith only [hdenid, this, hF]
  refine ⟨h, J, hkmnat, hh, hbound, haform, hbdef, ?_, rfl, ?_, ?_⟩
  · exact (eq_div_iff (ne_of_gt hD)).2 htD
  · apply (eq_div_iff (ne_of_gt hdenpos)).2
    apply mul_right_cancel₀ (ne_of_gt hF)
    calc
      (α*((n : ℝ)-1+J))*F = α*(((n : ℝ)-1+J)*F) := by ring
      _ = α*((n : ℝ)*E) := by rw [hdenid]
      _ = (n : ℝ)*(α*E) := by ring
      _ = (n : ℝ)*F := by rw [hαE]
  · exact (eq_div_iff (ne_of_gt hE)).2 hαE

theorem solution :
    ∀ (n : ℕ) (g α t : ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
  2 ≤ n →
  α < g →
  0 < α →
  g + ((n : ℝ) - 2) * α = (n : ℝ) →
  0 < t →
  t ≤ (n : ℝ) →
  (n : ℝ) * (g - α) ≤ g * t →
  IsOrthProj P →
  P.rank = n - 1 →
  (∑ i : Fin n, ((P *ᵥ ones n) i) ^ 2) = t →
  (∀ i : Fin n,
    α * P i i + (g - α) * ((P *ᵥ ones n) i / Real.sqrt t) ^ 2 = 1) →
  t < (n : ℝ) →
  ∃ (m k : ℕ) (h J : ℝ) (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    k < m ∧ 1 ≤ k ∧ m + k = n ∧
    1 < h ∧ h < (m : ℝ) / (k : ℝ) ∧
    (∀ i : Fin n,
      u (σ i) = (1 / Real.sqrt ((m : ℝ) + (k : ℝ) * h ^ 2)) *
        (if i.val < m then 1 else -h)) ∧
    P = 1 - vecMulVec u u ∧
    t = ((m : ℝ) * (k : ℝ) * (1 + h) ^ 2) /
      ((m : ℝ) + (k : ℝ) * h ^ 2) ∧
    J = ((m : ℝ) * (k : ℝ) * (h ^ 2 - 1)) /
      ((m : ℝ) ^ 2 - (k : ℝ) ^ 2 * h ^ 2) ∧
    α = (n : ℝ) / ((n : ℝ) - 1 + J) ∧
    α = ((m : ℝ) ^ 2 - (k : ℝ) ^ 2 * h ^ 2) /
      ((m : ℝ) * ((m : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1) * h ^ 2) ∧
    g = (n : ℝ) - ((n : ℝ) - 2) * α := by
  classical
  intro n g α t P hn hαg hα htrace ht htn hscatter hP hrank hpt hrow hlt
  obtain ⟨u, hu, hPu⟩ := kernel_vector hn P hP hrank
  obtain ⟨v, hv, hPv, hs, htf⟩ := orient_vector u hu P hPu t hpt hlt
  have hA : (g - α) * (∑ i, v i) ^ 2 - α * t ≤ 0 := by
    have hnexpr : (n : ℝ) = t + (∑ i, v i) ^ 2 := by linarith [htf]
    rw [hnexpr] at hscatter
    nlinarith only [hscatter]
  have hB : -2 * (g - α) * (∑ i, v i) < 0 := by
    nlinarith [mul_pos (sub_pos.mpr hαg) hs]
  have hsmall : (∑ i, v i) ^ 2 < (n : ℝ) := by linarith
  have hquad : ∀ i, ((g - α) * (∑ j, v j) ^ 2 - α * t) * v i ^ 2 +
      (-2 * (g - α) * (∑ j, v j)) * v i + (α * t + (g - α) - t) = 0 := by
    intro i
    nlinarith only [rows_quadratic v P hPv g α t ht hrow i]
  obtain ⟨a, b, ha, hb, hvals, hea, heb, hroot⟩ :=
    quadratic_two_values v hv hs hsmall _ _ _ hA hB hquad
  have hab : a ≠ b := by linarith
  obtain ⟨m, k, hm, hk, hmk, hsum, hnorm, σ, hσ⟩ :=
    two_values_counts v a b hab hvals hea heb
  have hnorm' : (m : ℝ) * a ^ 2 + (k : ℝ) * b ^ 2 = 1 := by
    rw [← hnorm, hv]
  have hroot' : ((g - α) * (∑ i, v i) ^ 2 - α * t) * (a + b) -
      2 * (g - α) * (∑ i, v i) = 0 := by nlinarith only [hroot]
  obtain ⟨h, J, hkm, hh, hbound, haform, hbform, htform, hJ, hαfirst, hαsecond⟩ :=
    parameter_algebra n m k a b (∑ i, v i) α g t hk ha hb hs hα hmk
      hsum hnorm' htf htrace hroot'
  refine ⟨m, k, h, J, v, σ, hkm, hk, hmk, hh, hbound, ?_, hPv,
    htform, hJ, hαfirst, hαsecond, by linarith⟩
  intro i
  rw [hσ]
  split_ifs
  · rw [haform, mul_one]
  · rw [hbform, haform]
    ring

end FixedPoints.Proofs.CorankOneLocal.the_0_t_n_case_a
