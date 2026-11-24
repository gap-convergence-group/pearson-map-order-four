import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.ones_not_mem_range
import FixedPoints.Cards.rangeProj_ones_sq_lt
open FixedPoints.MaxrankLocalReduction
namespace FixedPoints.Proofs.MaxrankLocalReduction.the_corank_one_block_s_average

open Matrix

lemma emb_transpose_mul {n p : ℕ} (e : Fin n → Fin p)
    (M : Matrix (Fin p) (Fin p) ℝ) :
    (Group.embMat e)ᵀ * M = M.submatrix e id := by
  ext i j
  simp [Group.embMat, Matrix.mul_apply, ite_mul]

lemma emb_transpose_self {n p : ℕ} (e : Fin n → Fin p)
    (he : Function.Injective e) :
    (Group.embMat e)ᵀ * Group.embMat e = 1 := by
  ext i j
  simp [Group.embMat, Matrix.mul_apply, he.eq_iff, Matrix.one_apply, eq_comm]

lemma emb_transpose_ones {n p : ℕ} (e : Fin n → Fin p) :
    (Group.embMat e)ᵀ *ᵥ ones p = ones n := by
  ext i
  simp [Group.embMat, Matrix.mulVec, dotProduct, ones]

lemma projection_fixes_ones {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsOrthProj P) (hm : Group.mean P = (n : ℝ)) :
    P *ᵥ ones n = ones n := by
  have hmem : ones n ∈ range P := by
    by_contra h
    have hlt := (FixedPoints.rangeProj_ones_sq_lt P hP rfl).mp h
    change Group.mean P < (n : ℝ) at hlt
    rw [hm] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨v, hv⟩ := hmem
  change P *ᵥ v = ones n at hv
  rw [← hv, Matrix.mulVec_mulVec, hP.1]

lemma range_eq_kernel {p n : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (hr : R.rank = p - 1)
    (hL : L ≠ 0) (hLR : L * R = 0) :
    range R = LinearMap.ker L.mulVecLin := by
  have hproper : LinearMap.ker L.mulVecLin ≠ ⊤ := by
    intro h
    apply hL
    apply Matrix.toLin'.injective
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_zero] using
      (LinearMap.ker_eq_top.mp h)
  have hdim : Module.finrank ℝ (LinearMap.ker L.mulVecLin) < p := by
    simpa using Submodule.finrank_lt hproper
  apply Submodule.eq_of_le_of_finrank_le
  · exact LinearMap.range_le_ker_iff.mpr (by
      rw [← Matrix.mulVecLin_mul, hLR, Matrix.mulVecLin_zero])
  · change Module.finrank ℝ (LinearMap.ker L.mulVecLin) ≤ R.rank
    rw [hr]
    omega

theorem solution :
    ∀ {p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (hRank : R.rank = p - 1)
    (D : Group.Data p) (hD : D.GroupedByRowLength R)
    (a : Fin D.s) (hn : 1 ≤ D.size a)
    (ha : (D.localP a).rank = D.size a - 1),
    Group.mean (D.localP a) ≠ (D.size a : ℝ) := by
  classical
  intro p hp R hR hRank D hD a hn ha hm
  have hvalid := hD.1.1
  have hsupp := fun b => (hvalid.1 b).2.1
  have hproj := D.isOrthProj_localP (hsupp a) (hvalid.1 a).1
  let E := Group.embMat (D.coords a)
  let P := D.localP a
  let L := (1 - P) * Eᵀ
  have hEE : Eᵀ * E = 1 := emb_transpose_self _ (D.coords a).injective
  have hPa : D.P a = E * P * Eᵀ :=
    Group.eq_embMat_of_supp _ (D.coords a).injective _ (D.supp_range (hsupp a))
  have hEP : Eᵀ * D.P a = P * Eᵀ := by
    rw [hPa, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.one_mul]
  have hLP : ∀ b, L * D.P b = 0 := by
    intro b
    by_cases hb : b = a
    · subst b
      dsimp [L]
      rw [Matrix.mul_assoc, hEP, ← Matrix.mul_assoc]
      simp [Matrix.sub_mul, hproj.1, P]
    · have hcross : Eᵀ * D.P b = 0 := by
        rw [emb_transpose_mul]
        ext i j
        change D.P b (D.coords a i) j = 0
        by_contra h
        have heq := (hsupp b _ _ h).1
        rw [D.grp_coords] at heq
        exact hb heq.symm
      dsimp [L]
      rw [Matrix.mul_assoc, hcross, Matrix.mul_zero]
  have hLdir : ∀ b, L *ᵥ Group.dir (D.P b) = 0 := by
    intro b
    simp [Group.dir, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hLP]
  have hLR : L * R = 0 := by
    rw [← hD.1.2.1]
    simp [Group.Data.R, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_vecMulVec, hLP, hLdir]
  have hLne : L ≠ 0 := by
    intro hzero
    have hPE : 1 - P = 0 := by
      have hz := congrArg (fun M => M * E) hzero
      simpa [L, Matrix.mul_assoc, hEE] using hz
    have hPone : P = 1 := (sub_eq_zero.mp hPE).symm
    have hfull : P.rank = D.size a := by simp [hPone]
    change P.rank = D.size a - 1 at ha
    omega
  have hLones : L *ᵥ ones p = 0 := by
    dsimp [L]
    rw [← Matrix.mulVec_mulVec, emb_transpose_ones, Matrix.sub_mulVec,
      Matrix.one_mulVec, projection_fixes_ones P hproj hm, sub_self]
  apply FixedPoints.ones_not_mem_range hR
  rw [range_eq_kernel R L hRank hLne hLR]
  exact hLones

end FixedPoints.Proofs.MaxrankLocalReduction.the_corank_one_block_s_average
