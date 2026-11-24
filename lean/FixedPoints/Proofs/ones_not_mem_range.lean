import FixedPoints.Defs
open Matrix Filter Topology
open FixedPoints
namespace FixedPoints.Proofs.ones_not_mem_range

private noncomputable def qip {p : ℕ} (x y : Fin p → ℝ) : ℝ :=
  ∑ i, x i * y i

private noncomputable def evec {p : ℕ} (i : Fin p) : Fin p → ℝ :=
  fun j => if j = i then 1 else 0

private lemma qi_comm {p : ℕ} (x y : Fin p → ℝ) :
    qip x y = qip y x := by
  unfold qip
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma qi_add_l {p : ℕ} (x y z : Fin p → ℝ) :
    qip (x + y) z = qip x z + qip y z := by
  simp only [qip, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma qi_add_r {p : ℕ} (x y z : Fin p → ℝ) :
    qip x (y + z) = qip x y + qip x z := by
  simp only [qip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma qi_sub_l {p : ℕ} (x y z : Fin p → ℝ) :
    qip (x - y) z = qip x z - qip y z := by
  simp only [qip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma qi_sub_r {p : ℕ} (x y z : Fin p → ℝ) :
    qip x (y - z) = qip x y - qip x z := by
  simp only [qip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma qi_smul_l {p : ℕ} (t : ℝ) (x y : Fin p → ℝ) :
    qip (t • x) y = t * qip x y := by
  simp only [qip, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma qi_smul_r {p : ℕ} (t : ℝ) (x y : Fin p → ℝ) :
    qip x (t • y) = t * qip x y := by
  rw [qi_comm x (t • y), qi_smul_l, qi_comm y x]

private lemma qi_zero_r {p : ℕ} (x : Fin p → ℝ) :
    qip x 0 = 0 := by
  simp [qip]

private lemma mv_add_aux {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (x y : Fin p → ℝ) :
    A *ᵥ (x + y) = A *ᵥ x + A *ᵥ y := by
  change A.mulVecLin (x + y) = A.mulVecLin x + A.mulVecLin y
  exact map_add A.mulVecLin x y

private lemma mv_sub_aux {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (x y : Fin p → ℝ) :
    A *ᵥ (x - y) = A *ᵥ x - A *ᵥ y := by
  change A.mulVecLin (x - y) = A.mulVecLin x - A.mulVecLin y
  exact map_sub A.mulVecLin x y

private lemma mv_smul_aux {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (x : Fin p → ℝ) :
    A *ᵥ (t • x) = t • (A *ᵥ x) := by
  change A.mulVecLin (t • x) = t • A.mulVecLin x
  exact map_smul A.mulVecLin t x

private lemma mv_zero_aux {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    A *ᵥ (0 : Fin p → ℝ) = 0 := by
  change A.mulVecLin 0 = 0
  exact map_zero A.mulVecLin

private lemma mv_mul_aux {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) :
    (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma qi_evec_l {p : ℕ} (i : Fin p) (x : Fin p → ℝ) :
    qip (evec i) x = x i := by
  simp [qip, evec, ite_mul]

private lemma mv_evec {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    (A *ᵥ evec j) i = A i j := by
  simp [Matrix.mulVec, dotProduct, evec, mul_ite]

private lemma qi_evec_mv_evec {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    qip (evec i) (A *ᵥ evec j) = A i j := by
  rw [qi_evec_l, mv_evec]

private lemma qi_symm {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hs : ∀ i j, A i j = A j i) (x y : Fin p → ℝ) :
    qip x (A *ᵥ y) = qip (A *ᵥ x) y := by
  simp only [qip, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

private lemma qi_self_zero {p : ℕ} {x : Fin p → ℝ}
    (hx : qip x x = 0) : x = 0 := by
  ext i
  have hle : x i * x i ≤ qip x x :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  rw [hx] at hle
  have hz : x i * x i = 0 := le_antisymm hle (mul_self_nonneg _)
  change x i = 0
  rcases mul_eq_zero.mp hz with h | h <;> exact h

private lemma qi_null {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hs : ∀ i j, A i j = A j i)
    (hpos : ∀ x, 0 ≤ qip x (A *ᵥ x))
    (hd : ∀ i, A i i = 1)
    {x : Fin p → ℝ} (hx : qip x (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  ext i
  let a : ℝ := (A *ᵥ x) i
  have he : qip (evec i) (A *ᵥ evec i) = 1 := by
    rw [qi_evec_mv_evec, hd]
  have hel : qip (evec i) (A *ᵥ x) = a := by
    exact qi_evec_l i (A *ᵥ x)
  have her : qip x (A *ᵥ evec i) = a := by
    rw [qi_symm hs, qi_comm, qi_evec_l]
  have h := hpos (x + (-a) • evec i)
  have hexpand :
      qip (x + (-a) • evec i) (A *ᵥ (x + (-a) • evec i)) = -(a * a) := by
    simp only [mv_add_aux, mv_smul_aux, qi_add_l, qi_add_r,
      qi_smul_l, qi_smul_r, hx, he, hel, her]
    ring
  rw [hexpand] at h
  have hz : a * a = 0 := le_antisymm (by linarith) (mul_self_nonneg a)
  change a = 0
  rcases mul_eq_zero.mp hz with ha | ha <;> exact ha

private lemma h_mv (p : ℕ) (v : Fin p → ℝ) :
    H p *ᵥ v = v - ((∑ i, v i) / (p : ℝ)) • ones p := by
  ext i
  simp [H, onesMat, ones, Matrix.mulVec, dotProduct, Matrix.one_apply,
    sub_mul, ite_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, div_eq_mul_inv]
  <;> ring

private lemma variance_identity {p : ℕ} (hp : (p : ℝ) ≠ 0)
    (v : Fin p → ℝ) :
    qip v (H p *ᵥ v) =
      ∑ j, (v j - (∑ k, v k) / (p : ℝ)) ^ 2 := by
  let m : ℝ := (∑ k, v k) / (p : ℝ)
  have hm : (p : ℝ) * m = ∑ k, v k := by
    dsimp [m]
    field_simp [hp] <;> ring
  rw [h_mv]
  simp only [qip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
  change (∑ j, v j * (v j - m)) = ∑ j, (v j - m) ^ 2
  have ha :
      (∑ j, (v j - m) ^ 2) =
        (∑ j, v j * v j) - 2 * m * (∑ j, v j) + (p : ℝ) * (m * m) := by
    calc
      _ = ∑ j, (v j * v j - (2 * m) * v j + m * m) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        <;> ring
  have hb :
      (∑ j, v j * (v j - m)) =
        (∑ j, v j * v j) - m * (∑ j, v j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hb, ha, ← mul_assoc (p : ℝ) m m, hm]
  ring

private lemma row_sq_as_qi {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hs : ∀ i j, R i j = R j i) (i : Fin p) :
    rowLenSq R i = qip (R i) (H p *ᵥ R i) := by
  unfold rowLenSq
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, qip, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun t : ℝ => R i j * t)
  apply Finset.sum_congr rfl
  intro k _
  rw [hs k i]

private lemma positive_lengths {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hp : (p : ℝ) ≠ 0)
    (hs : ∀ i j, R i j = R j i)
    (hpos : ∀ x, 0 ≤ qip x (R *ᵥ x))
    (hd : ∀ i, R i i = 1)
    (hne : R ≠ onesMat p) :
    ∀ i, 0 < rowLen R i := by
  intro i
  let m : ℝ := (∑ k, R i k) / (p : ℝ)
  have hvar : rowLenSq R i = ∑ j, (R i j - m) ^ 2 :=
    (row_sq_as_qi hs i).trans (variance_identity hp (R i))
  have hn : 0 ≤ rowLenSq R i := by
    rw [hvar]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hstrict : 0 < rowLenSq R i := by
    by_contra hnot
    have hz : rowLenSq R i = 0 := le_antisymm (le_of_not_gt hnot) hn
    have hc : ∀ j, R i j = m := by
      intro j
      have hle : (R i j - m) ^ 2 ≤ rowLenSq R i := by
        rw [hvar]
        exact Finset.single_le_sum
          (fun k _ => sq_nonneg (R i k - m)) (Finset.mem_univ j)
      rw [hz] at hle
      have hz' : (R i j - m) * (R i j - m) = 0 := by
        nlinarith [sq_nonneg (R i j - m)]
      rcases mul_eq_zero.mp hz' with hj | hj <;> linarith
    have hm1 : m = 1 := (hc i).symm.trans (hd i)
    have hrow : ∀ j, R i j = 1 := fun j => (hc j).trans hm1
    apply hne
    ext j k
    change R j k = 1
    have hq : qip (evec i - evec k) (R *ᵥ (evec i - evec k)) = 0 := by
      calc
        _ = R i i - R i k - (R k i - R k k) := by
          simp only [mv_sub_aux, qi_sub_l, qi_sub_r, qi_evec_mv_evec]
          ring
        _ = 0 := by
          rw [hd i, hd k, hs k i, hrow k]
          ring
    have hv := qi_null hs hpos hd hq
    have hj : R j i - R j k = 0 := by
      simpa only [mv_sub_aux, Pi.sub_apply, mv_evec, Pi.zero_apply] using
        congrFun hv j
    have hji : R j i = 1 := (hs j i).trans (hrow j)
    linarith
  change 0 < Real.sqrt (rowLenSq R i)
  exact Real.sqrt_pos.mpr hstrict

private lemma d_symm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    ∀ i j, D R i j = D R j i := by
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · simp [D, Matrix.diagonal, hij, Ne.symm hij]

private lemma d_mv {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → ℝ) (i : Fin p) :
    (D R *ᵥ v) i = rowLen R i * v i := by
  simp [D, Matrix.mulVec, dotProduct, Matrix.diagonal, ite_mul]

theorem solution :
    ∀ {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R ∈ FixedPointSet p), ones p ∉ range R := by
  classical
  intro p R hR hmem
  change (R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R ≠ onesMat p) ∧
    R * H p * R = D R * R * D R at hR
  rcases hR with ⟨⟨hPSD, hd, hne⟩, hfix⟩
  have hs : ∀ i j, R i j = R j i := by
    have hh : Rᴴ = R := hPSD.1
    intro i j
    have he := congrArg
      (fun M : Matrix (Fin p) (Fin p) ℝ => M j i) hh
    simpa using he
  have hpos : ∀ x, 0 ≤ qip x (R *ᵥ x) := by
    intro x
    first
    | simpa [qip, dotProduct] using hPSD.dotProduct_mulVec_nonneg x
    | let xf : Fin p →₀ ℝ := Finsupp.equivFunOnFinite.symm x
      have hxf : (xf : Fin p → ℝ) = x :=
        Finsupp.equivFunOnFinite.apply_symm_apply x
      have h := hPSD.2 xf
      simpa [Finsupp.sum_fintype, hxf, qip, dotProduct,
        Matrix.mulVec, Finset.mul_sum, mul_assoc] using h
  have hpNat : 0 < p := by
    by_contra h
    have hpz : p = 0 := by omega
    subst p
    apply hne
    ext i j
    exact Fin.elim0 i
  have hpReal : (p : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hpNat)
  have hlen : ∀ i, 0 < rowLen R i :=
    positive_lengths hpReal hs hpos hd hne

  let S : Submodule ℝ (Fin p → ℝ) := FixedPoints.range R
  let f : S →ₗ[ℝ] S :=
    { toFun := fun x => ⟨R *ᵥ x.val, by
        change ∃ y, R *ᵥ y = R *ᵥ x.val
        exact ⟨x.val, rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact mv_add_aux R x.val y.val
      map_smul' := by
        intro t x
        apply Subtype.ext
        exact mv_smul_aux R t x.val }
  have hf0 : ∀ x : S, f x = 0 → x = 0 := by
    intro x hx
    have hRx0 : R *ᵥ x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (show ∃ y, R *ᵥ y = x.val from x.property)
    have hsq : qip x.val x.val = 0 := by
      calc
        _ = qip (R *ᵥ y) x.val := by rw [hy]
        _ = qip y (R *ᵥ x.val) := (qi_symm hs y x.val).symm
        _ = 0 := by rw [hRx0, qi_zero_r]
    exact Subtype.ext (qi_self_zero hsq)
  have hfinj : Function.Injective f := by
    intro x y h
    have hz : f (x - y) = 0 := by
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hf0 (x - y) hz)
  have hfsurj : Function.Surjective f := by
    first
    | exact (LinearMap.injective_iff_surjective (f := f)).mp hfinj
    | exact (LinearMap.injective_iff_surjective f).mp hfinj
    | exact LinearMap.surjective_of_injective hfinj
  obtain ⟨x, hx⟩ := hfsurj (⟨ones p, hmem⟩ : S)
  have hRx : R *ᵥ x.val = ones p := congrArg Subtype.val hx

  have hH : H p *ᵥ ones p = 0 := by
    have hsumones : (∑ i : Fin p, ones p i) = (p : ℝ) := by
      simp [ones]
    rw [h_mv, hsumones, div_self hpReal, one_smul, sub_self]
  have hDx : qip (D R *ᵥ x.val) (R *ᵥ (D R *ᵥ x.val)) = 0 := by
    calc
      _ = qip x.val (D R *ᵥ (R *ᵥ (D R *ᵥ x.val))) :=
        (qi_symm (d_symm R) x.val (R *ᵥ (D R *ᵥ x.val))).symm
      _ = qip x.val ((D R * R * D R) *ᵥ x.val) := by
        simp only [mv_mul_aux]
      _ = qip x.val ((R * H p * R) *ᵥ x.val) := by
        rw [hfix]
      _ = 0 := by
        simp only [mv_mul_aux, hRx, hH, mv_zero_aux, qi_zero_r]
  have hRDx : R *ᵥ (D R *ᵥ x.val) = 0 :=
    qi_null hs hpos hd hDx
  obtain ⟨y, hy⟩ := (show ∃ y, R *ᵥ y = x.val from x.property)
  have horth : qip x.val (D R *ᵥ x.val) = 0 := by
    calc
      _ = qip (R *ᵥ y) (D R *ᵥ x.val) := by rw [hy]
      _ = qip y (R *ᵥ (D R *ᵥ x.val)) :=
        (qi_symm hs y (D R *ᵥ x.val)).symm
      _ = 0 := by rw [hRDx, qi_zero_r]
  have hsum : (∑ i, rowLen R i * (x.val i) ^ 2) = 0 := by
    calc
      _ = qip x.val (D R *ᵥ x.val) := by
        unfold qip
        apply Finset.sum_congr rfl
        intro i _
        rw [d_mv]
        ring
      _ = 0 := horth
  have hxzero : x.val = 0 := by
    ext i
    have hle :
        rowLen R i * (x.val i) ^ 2 ≤ ∑ j, rowLen R j * (x.val j) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (le_of_lt (hlen j)) (sq_nonneg _))
        (Finset.mem_univ i)
    rw [hsum] at hle
    have hterm : rowLen R i * (x.val i) ^ 2 = 0 :=
      le_antisymm hle (mul_nonneg (le_of_lt (hlen i)) (sq_nonneg _))
    have hi : (x.val i) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hlen i))
    have hi' : x.val i * x.val i = 0 := by
      simpa only [pow_two] using hi
    change x.val i = 0
    rcases mul_eq_zero.mp hi' with h | h <;> exact h
  have hone : ones p = (0 : Fin p → ℝ) := by
    rw [hxzero, mv_zero_aux] at hRx
    exact hRx.symm
  have hone0 := congrFun hone ⟨0, hpNat⟩
  norm_num [ones] at hone0

end FixedPoints.Proofs.ones_not_mem_range
