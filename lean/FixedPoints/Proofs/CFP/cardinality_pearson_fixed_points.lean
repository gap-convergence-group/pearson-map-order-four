import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.ones_not_mem_range
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Cards.EqualLength.correspondence
import FixedPoints.Cards.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields
import FixedPoints.Helpers.Dim.FixedGe
namespace FixedPoints.CFP
end FixedPoints.CFP
open FixedPoints.CFP
namespace FixedPoints.Proofs.CFP.cardinality_pearson_fixed_points

open Matrix Set Cardinal
open FixedPoints
lemma rank_lt {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) : R.rank < p := by
  have hn : FixedPoints.range R ≠ ⊤ := by
    intro he
    exact ones_not_mem_range hR (he ▸ Submodule.mem_top)
  convert! Submodule.finrank_lt hn using 1
  simp
lemma det_zero {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) : R.det = 0 := by
  by_contra h
  have he := Matrix.rank_of_det_ne_zero h
  have hl := rank_lt hR
  simp only [Fintype.card_fin] at he
  omega
lemma symm {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (i j : Fin p) : R j i = R i j := by
  have h := congrFun (congrFun hR.1.1.isHermitian.eq i) j
  simpa using h
lemma Dker {p : ℕ} (hp : 1 ≤ p) {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (v : Fin p → ℝ) (hv : R *ᵥ v = 0) :
    R *ᵥ (fun i => rowLen R i * v i) = 0 := by
  have hh : D R *ᵥ (R *ᵥ (D R *ᵥ v)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hR.2,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  ext i
  have hi := congrFun hh i
  simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
  have he : D R *ᵥ v = fun i => rowLen R i * v i := by
    ext j
    exact Matrix.mulVec_diagonal _ _ _
  simpa only [← he, D] using (mul_eq_zero.mp hi).resolve_left
    (FixedPoints.Goal.every_d_i_is_positive_on p hp R hR.1 i).ne'
noncomputable def mat (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,a,b; a,1,c; b,c,1]
lemma shape (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ FixedPointSet 3) :
    R = mat (R 0 1) (R 0 2) (R 1 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, hR.1.2.1, symm hR 0 1, symm hR 0 2, symm hR 1 2]
lemma bound {a b c : ℝ} (hR : mat a b c ∈ FixedPointSet 3) :
    a ^ 2 ≤ 1 ∧ b ^ 2 ≤ 1 ∧ c ^ 2 ≤ 1 := by
  have ha := (hR.1.1.submatrix (![0,1] : Fin 2 → Fin 3)).det_nonneg
  have hb := (hR.1.1.submatrix (![0,2] : Fin 2 → Fin 3)).det_nonneg
  have hc := (hR.1.1.submatrix (![1,2] : Fin 2 → Fin 3)).det_nonneg
  norm_num [Matrix.det_fin_two, Matrix.submatrix, mat] at ha hb hc
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
lemma det_relation {a b c : ℝ} (hR : mat a b c ∈ FixedPointSet 3) :
    1 + 2*a*b*c - a^2 - b^2 - c^2 = 0 := by
  have h := det_zero hR
  simp [Matrix.det_fin_three, mat] at h
  nlinarith
lemma entry_equation {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (i j : Fin p) :
    (R * H p * R) i j = rowLen R i * R i j * rowLen R j := by
  simpa [D, Matrix.diagonal_mul, Matrix.mul_diagonal] using congrFun (congrFun hR.2 i) j
lemma center00 (a b c : ℝ) :
    (mat a b c * H 3 * mat a b c) 0 0 = 2/3*(1+a^2+b^2-a-b-a*b) := by
  norm_num [mat, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply]
  ring
lemma center22 (a b c : ℝ) :
    (mat a b c * H 3 * mat a b c) 2 2 = 2/3*(1+b^2+c^2-b-c-b*c) := by
  norm_num [mat, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply]
  ring
lemma center02 (a b c : ℝ) :
    (mat a b c * H 3 * mat a b c) 0 2 = 2*b+a*c-(1+a+b)*(1+b+c)/3 := by
  norm_num [mat, H, onesMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply]
  ring
lemma boundary {a b c : ℝ} (hR : mat a b c ∈ FixedPointSet 3) (ha : a^2=1) :
    (a=1 ∧ b = -1 ∧ c = -1) ∨
    (a = -1 ∧ ((b=0 ∧ c=0) ∨ (b=1 ∧ c = -1) ∨ (b = -1 ∧ c=1))) := by
  have hd := det_relation hR
  have hb := (bound hR).2.1
  have hac : b = a*c := by nlinarith [sq_nonneg (b-a*c)]
  have hapos := FixedPoints.Goal.every_d_i_is_positive_on 3 (by norm_num) _ hR.1
  have h00 := entry_equation hR 0 0
  have h22 := entry_equation hR 2 2
  have h02 := entry_equation hR 0 2
  rw [center00, show mat a b c 0 0 = 1 from rfl, mul_one] at h00
  rw [center22, show mat a b c 2 2 = 1 from rfl, mul_one] at h22
  rw [center02, show mat a b c 0 2 = b from rfl] at h02
  rcases (sq_eq_one_iff).mp ha with ha | ha
  · subst a
    have hbc : b=c := by simpa using hac
    subst c
    have he : rowLen (mat 1 b b) 0 = rowLen (mat 1 b b) 2 := by
      nlinarith [hapos 0, hapos 2]
    rw [← he] at h02
    have hh : rowLen (mat 1 b b) 0 ^ 2 * (b+1)=0 := by nlinarith
    have hb' : b = -1 := by
      have hz := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 (hapos 0).ne')
      linarith
    exact Or.inl ⟨rfl,hb',hb'⟩
  · subst a
    have hbc : c = -b := by linarith
    subst c
    right
    refine ⟨rfl, ?_⟩
    by_cases hz : b=0
    · exact Or.inl ⟨hz, by simp [hz]⟩
    have hp : rowLen (mat (-1) b (-b)) 0 * rowLen (mat (-1) b (-b)) 2 = 8/3 := by
      apply mul_right_cancel₀ hz
      nlinarith [h02]
    have hs : b^2=1 := by
      have hh : (rowLen (mat (-1) b (-b)) 0 * rowLen (mat (-1) b (-b)) 2)^2 = (8/3:ℝ)^2 := congrArg (fun x : ℝ => x^2) hp
      rw [mul_pow] at hh
      have hs0 : rowLen (mat (-1) b (-b)) 0 ^ 2 = 2+2/3*b^2 := by nlinarith [h00]
      have hs2 : rowLen (mat (-1) b (-b)) 2 ^ 2 = 2/3+2*b^2 := by nlinarith [h22]
      rw [hs0,hs2] at hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg b)]
    rcases sq_eq_one_iff.mp hs with hs | hs
    · exact Or.inr (Or.inl ⟨hs, by simp [hs]⟩)
    · exact Or.inr (Or.inr ⟨hs, by simp [hs]⟩)
lemma interior_case {a b c : ℝ} (hR : mat a b c ∈ FixedPointSet 3)
    (ha : a^2≠1) (hb : b^2≠1) (hc : c^2≠1) :
    a = -1/2 ∧ b = -1/2 ∧ c = -1/2 := by
  have hd := det_relation hR
  obtain ⟨ha',hb',hc'⟩ := bound hR
  have hz : 1-a^2 ≠ 0 := by intro h; apply ha; linarith
  have hx : a*c-b ≠ 0 := by
    intro h
    have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne ha' ha)) (sub_pos.mpr (lt_of_le_of_ne hc' hc))
    nlinarith [sq_nonneg (a*c-b)]
  have hy : a*b-c ≠ 0 := by
    intro h
    have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne ha' ha)) (sub_pos.mpr (lt_of_le_of_ne hb' hb))
    nlinarith [sq_nonneg (a*b-c)]
  have hv : mat a b c *ᵥ ![a*c-b,a*b-c,1-a^2] = 0 := by
    ext i
    fin_cases i <;> simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · ring
    · nlinarith
  have hk := Dker (by norm_num : 1 ≤ 3) hR _ hv
  have e0 := congrFun hk 0
  have e1 := congrFun hk 1
  simp [mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
  have h0 : (1-a^2)*(a*c-b)*(rowLen (mat a b c) 0-rowLen (mat a b c) 2)=0 := by
    dsimp only [mat]
    linear_combination e0-a*e1
  have h1 : (1-a^2)*(a*b-c)*(rowLen (mat a b c) 1-rowLen (mat a b c) 2)=0 := by
    dsimp only [mat]
    linear_combination e1-a*e0
  have e02 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hz hx))
  have e12 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hz hy))
  have heq : EqualRowLengths (mat a b c) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e02,e12]
  have hr : (mat a b c).rank = 2 := by
    have hm : ((mat a b c).submatrix (![0,1] : Fin 2 → Fin 3) ![0,1]).det ≠ 0 := by
      simpa [mat, Matrix.det_fin_two, Matrix.submatrix, pow_two] using hz
    have hr := Matrix.rank_of_det_ne_zero hm
    have hl := Matrix.rank_submatrix_le (mat a b c) (![0,1] : Fin 2 → Fin 3) (![0,1] : Fin 2 → Fin 3)
    have hu := rank_lt hR
    simp only [Fintype.card_fin] at hr
    omega
  obtain ⟨Q,hQ,_⟩ := (EqualLength.correspondence (by norm_num : 2 ≤ 3) 2
    (by norm_num) (by norm_num)).2 _ hR hr heq
  have hm := (FixedPoints.AllEqualLengthQuadraticAtlas.the_degenerate_l_0_case_yields
    3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (mat a b c)).mp ⟨Q,hQ⟩
  have h01 := congrFun (congrFun hm 0) 1
  have h02 := congrFun (congrFun hm 0) 2
  have h12 := congrFun (congrFun hm 1) 2
  norm_num [mat, H, onesMat] at h01 h02 h12
  exact ⟨by linarith,by linarith,by linarith⟩
lemma H_perm {p : ℕ} (π : Equiv.Perm (Fin p)) : (H p).submatrix π π = H p := by
  ext i j
  simp [H, Matrix.submatrix_apply, Matrix.one_apply, Matrix.sub_apply,
    onesMat, π.injective.eq_iff]
lemma centered_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) :
    R.submatrix π π * H p * R.submatrix π π = (R * H p * R).submatrix π π := by
  conv_lhs => rw [← H_perm π]
  simp only [Matrix.submatrix_mul_equiv]
lemma rowLen_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (i : Fin p) :
    rowLen (R.submatrix π π) i = rowLen R (π i) := by
  simp only [rowLen, rowLenSq, centered_perm, Matrix.submatrix_apply]
lemma fixed_perm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (hR : R ∈ FixedPointSet p) :
    R.submatrix π π ∈ FixedPointSet p := by
  refine ⟨⟨hR.1.1.submatrix π, fun i => hR.1.2.1 (π i), ?_⟩, ?_⟩
  · intro he
    apply hR.1.2.2
    ext i j
    have hij := congrFun (congrFun he (π.symm i)) (π.symm j)
    simpa [Matrix.submatrix, onesMat] using hij
  · have hD : D (R.submatrix π π) = (D R).submatrix π π := by
      simp [D, Matrix.submatrix_diagonal_equiv, rowLen_perm, Function.comp_def]
    rw [centered_perm, hD]
    simp only [Matrix.submatrix_mul_equiv, hR.2]
lemma swap12 (a b c : ℝ) :
    (mat a b c).submatrix (Equiv.swap 1 2) (Equiv.swap 1 2) = mat b a c := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mat, Matrix.submatrix, Equiv.swap_apply_def]
lemma swap02 (a b c : ℝ) :
    (mat a b c).submatrix (Equiv.swap 0 2) (Equiv.swap 0 2) = mat c b a := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mat, Matrix.submatrix, Equiv.swap_apply_def]
noncomputable def candidates : Fin 7 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![mat 1 (-1) (-1), mat (-1) 1 (-1), mat (-1) (-1) 1,
    mat (-1) 0 0, mat 0 (-1) 0, mat 0 0 (-1), mat (-1/2) (-1/2) (-1/2)]
lemma classified (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ FixedPointSet 3) :
    ∃ i : Fin 7, R = candidates i := by
  have hs := shape R hR
  rw [hs] at hR ⊢
  generalize R 0 1 = a, R 0 2 = b, R 1 2 = c at hR ⊢
  by_cases ha : a^2=1
  · rcases boundary hR ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact ⟨0,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  by_cases hb : b^2=1
  · have h := fixed_perm _ (Equiv.swap 1 2) hR
    rw [swap12] at h
    rcases boundary h hb with ⟨rfl,rfl,rfl⟩ | ⟨rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  by_cases hc : c^2=1
  · have h := fixed_perm _ (Equiv.swap 0 2) hR
    rw [swap02] at h
    rcases boundary h hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact ⟨2,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := interior_case hR ha hb hc
  exact ⟨6,rfl⟩
lemma candidates_pos (k : Fin 7) : (candidates k).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [candidates,mat]
  · intro x
    fin_cases k <;> norm_num [candidates, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    all_goals nlinarith [sq_nonneg (x 0+x 1-x 2), sq_nonneg (x 0-x 1+x 2),
      sq_nonneg (x 0-x 1-x 2), sq_nonneg (x 0-x 1), sq_nonneg (x 0-x 2),
      sq_nonneg (x 1-x 2), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
noncomputable def centeredCandidates : Fin 7 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![(8/3:ℝ) • mat 1 (-1) (-1), (8/3:ℝ) • mat (-1) 1 (-1),
    (8/3:ℝ) • mat (-1) (-1) 1,
    !![2,-2,0; -2,2,0; 0,0,2/3],
    !![2,0,-2; 0,2/3,0; -2,0,2],
    !![2/3,0,0; 0,2,-2; 0,-2,2],
    (3/2:ℝ) • mat (-1/2) (-1/2) (-1/2)]
lemma candidates_centered (k : Fin 7) :
    candidates k * H 3 * candidates k = centeredCandidates k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [candidates, centeredCandidates, mat, H, onesMat, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply]
set_option maxHeartbeats 2000000 in
lemma candidates_fixed (k : Fin 7) : candidates k ∈ FixedPointSet 3 := by
  refine ⟨⟨candidates_pos k, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases k <;> fin_cases i <;> norm_num [candidates,mat]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    clear h
    fin_cases k <;> norm_num [candidates,mat,onesMat] at h01
    all_goals norm_num [candidates,mat,onesMat] at h02
  · have hl (i : Fin 3) : rowLen (candidates k) i = Real.sqrt (centeredCandidates k i i) := by
      rw [rowLen, rowLenSq, candidates_centered]
    ext i j
    rw [candidates_centered]
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, hl]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [candidates, centeredCandidates, mat, ← pow_two, div_pow, Real.sq_sqrt]
    all_goals ring_nf
    all_goals norm_num [Real.sq_sqrt]
lemma candidates_injective : Function.Injective candidates := by
  intro i j h
  have he := congrArg (fun R : Matrix (Fin 3) (Fin 3) ℝ => (R 0 1,R 0 2,R 1 2)) h
  fin_cases i <;> fin_cases j <;> norm_num [candidates,mat] at he
  all_goals rfl
lemma three_card : Cardinal.mk ↥(FixedPointSet 3) = 7 := by
  have he : FixedPointSet 3 = Set.range candidates := by
    ext R
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := classified R h
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact candidates_fixed i
  rw [he, Cardinal.mk_range_eq candidates candidates_injective]
  simp
noncomputable def twoMat : Matrix (Fin 2) (Fin 2) ℝ := !![1,-1;-1,1]
lemma two_fixed : twoMat ∈ FixedPointSet 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [twoMat]
    · intro x
      norm_num [twoMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0-x 1)]
  · intro i
    fin_cases i <;> norm_num [twoMat]
  · intro h
    have he := congrFun (congrFun h 0) 1
    norm_num [twoMat,onesMat] at he
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twoMat,D,rowLen,rowLenSq,H,onesMat,Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        ← pow_two, Real.sq_sqrt]
lemma two_unique (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R ∈ FixedPointSet 2) : R=twoMat := by
  have hs : R = !![1,R 0 1;R 0 1,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hR.1.2.1,symm hR 0 1]
  have hd := det_zero hR
  rw [hs] at hd
  norm_num [Matrix.det_fin_two] at hd
  have ha : (R 0 1)^2=1 := by nlinarith
  rcases sq_eq_one_iff.mp ha with ha | ha
  · have he : R=onesMat 2 := by
      rw [hs,ha]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [onesMat]
    exact (hR.1.2.2 he).elim
  · rw [hs,ha]
    rfl
lemma two_card : Cardinal.mk ↥(FixedPointSet 2) = 1 := by
  have he : FixedPointSet 2 = {twoMat} := by
    ext R
    constructor
    · exact two_unique R
    · rintro rfl
      exact two_fixed
  rw [he, Cardinal.mk_singleton]

open FixedPoints.SemialgDim
lemma large_card (p : ℕ) (hp : 4 ≤ p) : Cardinal.mk ↥(FixedPointSet p) = Cardinal.mk ℝ := by
  apply le_antisymm
  · calc
      Cardinal.mk ↥(FixedPointSet p) ≤ Cardinal.mk (Matrix (Fin p) (Fin p) ℝ) := Cardinal.mk_subtype_le _
      _ = Cardinal.mk ℝ := by
        simp [Matrix, Cardinal.mk_real,
          Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by omega : 1 ≤ p)]
  · obtain ⟨n,rfl⟩ : ∃ n, p=n+3 := ⟨p-3,by omega⟩
    let k : Fin n := ⟨0,by omega⟩
    let e := FixedPoints.Helpers.Dim.AuxFixedGe.tailCoord n
    let U := interior (coordProj e '' fixedSet (n+3))
    have hU : U.Nonempty := FixedPoints.Helpers.Dim.AuxFixedGe.projection_interior n
    have ho : IsOpen ((fun x : Fin n → ℝ => x k) '' U) := isOpenMap_eval k _ isOpen_interior
    obtain ⟨a,b,hab,hsub⟩ := ho.exists_Ioo_subset (hU.image (fun x => x k))
    have hsub' : Set.Ioo a b ⊆ (fun R : Matrix (Fin (n+3)) (Fin (n+3)) ℝ =>
        coordProj e (matVec R) k) '' FixedPointSet (n+3) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := hsub hx
      obtain ⟨v,hv,rfl⟩ := interior_subset hy
      obtain ⟨R,⟨hR,_,_⟩,rfl⟩ := hv
      exact ⟨R,hR,rfl⟩
    calc
      Cardinal.mk ℝ = Cardinal.mk ↥(Set.Ioo a b) := by rw [Cardinal.mk_real,Cardinal.mk_Ioo_real hab]
      _ ≤ Cardinal.mk ↥((fun R : Matrix (Fin (n+3)) (Fin (n+3)) ℝ =>
        coordProj e (matVec R) k) '' FixedPointSet (n+3)) := Cardinal.mk_le_mk_of_subset hsub'
      _ ≤ Cardinal.mk ↥(FixedPointSet (n+3)) := Cardinal.mk_image_le

theorem solution :
    ∀ (p : ℕ) (_hp : 2 ≤ p),
  (p = 2 → Cardinal.mk ↥(FixedPointSet p) = 1) ∧
  (p = 3 → Cardinal.mk ↥(FixedPointSet p) = 7) ∧
  (4 ≤ p → Cardinal.mk ↥(FixedPointSet p) = Cardinal.mk ℝ) := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact two_card
  · rintro rfl
    exact three_card
  · exact large_card p

end FixedPoints.Proofs.CFP.cardinality_pearson_fixed_points
