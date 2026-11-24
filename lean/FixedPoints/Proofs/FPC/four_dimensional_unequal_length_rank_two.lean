import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.FPCDefs
import FixedPoints.Cards.FPC.structural_description_rank_two_fixed_points
import FixedPoints.Cards.FPC.selection_coupled_fixed_point_root
import FixedPoints.Cards.FPC.six_orthogonal_repeated_point_fixed_points
import FixedPoints.Cards.FPC.twelve_nonorthogonal_two_line_fixed_points
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.four_dimensional_unequal_length_rank_two

open Matrix
open scoped BigOperators

def sg (s : Fin 4 → Bool) (i : Fin 4) : ℤ := if s i then 1 else -1
def cnt (g : Fin 4 → Fin 2) (a : Fin 2) : ℕ :=
  (Finset.univ.filter (fun i => g i = a)).card
def sm (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (a : Fin 2) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = a), sg s i
def wt (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (a : Fin 2) : ℤ :=
  4 * (cnt g a : ℤ) - sm g s a ^ 2
def ac (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (i j : Fin 4) : ℤ :=
  if g i = g j then sg s i * sg s j else 0
def bc (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (i j : Fin 4) : ℤ :=
  if g i = g j then 0 else sg s i * sg s j
def qz : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,-1,0,0; -1,1,0,0; 0,0,1,1; 0,0,1,1]
def wz0 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,0; 0,1,1,-1; 0,1,1,-1; 0,-1,-1,1]
def wz1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,1,1,-1; 1,0,0,0; 1,0,0,0; -1,0,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumeration : ∀ (g : Fin 4 → Fin 2) (s : Fin 4 → Bool),
    0 < cnt g 0 → 0 < cnt g 1 →
    (∃ i j, g i = g j ∧ s i = true ∧ s j = false) →
    wt g s 0 ≠ wt g s 1 →
    (sm g s 0 * sm g s 1 = 0 ∧
      ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧ ∀ i j, ac g s i j = qz (π i) (π j)) ∨
    ((wt g s 0 = 3 ∧ wt g s 1 = 11 ∨ wt g s 0 = 11 ∧ wt g s 1 = 3) ∧
      (sm g s 0 * sm g s 1 = 1 ∨ sm g s 0 * sm g s 1 = -1) ∧
      ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧ ∀ i j,
        ac g s i j = wz0 (π i) (π j) ∧
        sm g s 0 * sm g s 1 * bc g s i j = wz1 (π i) (π j)) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

lemma coupled_unique
    (hroot : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
    (q : ℝ) (hq : 0 < q ∧ q < 1 ∧
      (1 / 4 : ℝ) = q / (1 + q ^ 2) *
        (7 / 2 - Real.sqrt 2 * Real.sqrt (1 - q ^ 2))) : q = FPC.cStar := by
  have hu := (FPC.structural_description_rank_two_fixed_points 4 (by norm_num)).2.2
    1 3 (![0,1,1,1] : Fin 4 → Fin 2) (![1,1,1,-1] : Fin 4 → ℤ)
    1 1 (3/4) (11/4) (1/4) (Real.sqrt 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
    (by intro i; fin_cases i <;> simp)
    (by exact ⟨1, 3, by decide, by decide, by decide⟩)
    (by norm_num [Finset.sum_filter, Fin.sum_univ_succ])
    (by norm_num [Finset.sum_filter, Fin.sum_univ_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at hu
  obtain ⟨r, ⟨hl, hh⟩, hp⟩ := hroot.exists
  obtain ⟨⟨hr0, hr1⟩, he, hrs⟩ :=
    (FPC.selection_coupled_fixed_point_root hroot).2 r hl hh hp
  have hr : (1/4 : ℝ) = r / (1+r^2) *
      (7/2 - Real.sqrt 2 * Real.sqrt (1-r^2)) := by
    have hn : 1+r^2 ≠ 0 := by positivity
    field_simp
    nlinarith [he]
  exact (hu.unique hq ⟨hr0, hr1, hr⟩).trans hrs

lemma gram_entries (R : Matrix (Fin 4) (Fin 4) ℝ)
    (g : Fin 4 → Fin 2) (s : Fin 4 → Bool) (a b : Fin 2 → ℝ) (c : ℝ)
    (x : Matrix (Fin 4) (Fin 2) ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : a ⬝ᵥ b = c)
    (hx : ∀ i, x i = (sg s i : ℝ) • (if g i = 0 then a else b))
    (hR : ∀ i j, R i j = x i ⬝ᵥ x j) :
    ∀ i j, R i j = (ac g s i j : ℝ) + (bc g s i j : ℝ) * c := by
  intro i j
  rw [hR, hx, hx, smul_dotProduct, dotProduct_smul]
  have hba : b ⬝ᵥ a = c := by rw [dotProduct_comm, hc]
  by_cases hi : g i = 0 <;> by_cases hj : g j = 0
  · simp [ac, bc, hi, hj, ha]
  · have hj1 : g j = 1 := by omega
    simp [ac, bc, hi, hj1, hc, mul_assoc]
  · have hi1 : g i = 1 := by omega
    simp [ac, bc, hi1, hj, hba, mul_assoc]
  · have hi1 : g i = 1 := by omega
    have hj1 : g j = 1 := by omega
    simp [ac, bc, hi1, hj1, hb]

lemma qz_cast (i j : Fin 4) : (qz i j : ℝ) = FPC.Q i j := by
  fin_cases i <;> fin_cases j <;> norm_num [qz, FPC.Q]
lemma wz_cast (c : ℝ) (i j : Fin 4) :
    (wz0 i j : ℝ) + (wz1 i j : ℝ) * c = FPC.W c i j := by
  fin_cases i <;> fin_cases j <;> norm_num [wz0, wz1, FPC.W]

lemma classify
    (hroot : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
      33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hfixed : R ∈ FixedPointSet 4) (hd : ∀ i, 0 < rowLen R i)
    (hrank : R.rank = 2) (huneq : ¬ EqualRowLengths R) :
    R ∈ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) := by
  classical
  obtain ⟨n₁,n₂,g,σ,m₁,m₂,α,β,γ,k, hn₁,hn₂,hn,hg₁,hg₂,hσ,hmix,
    hm₁,hm₂,hα,hβ,hγ,hk,hneq,a,b,c,x,ha,hb,hc,hcouple,hx,hGram⟩ :=
    ((FPC.structural_description_rank_two_fixed_points 4 (by norm_num)).2.1 R).mp
      ⟨hfixed, hd, hrank, huneq⟩
  let s : Fin 4 → Bool := fun i => decide (σ i = 1)
  have hs : σ = sg s := by
    funext i
    rcases hσ i with hi | hi <;> simp [sg, s, hi]
  rw [hs] at hm₁ hm₂ hmix hx
  change cnt g 0 = n₁ at hg₁
  change cnt g 1 = n₂ at hg₂
  change m₁ = sm g s 0 at hm₁
  change m₂ = sm g s 1 at hm₂
  have hw0 : (wt g s 0 : ℝ) = 4 * α := by
    simp only [wt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_pow, hg₁, ← hm₁]
    rw [hα]
    ring
  have hw1 : (wt g s 1 : ℝ) = 4 * β := by
    simp only [wt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_pow, hg₂, ← hm₂]
    rw [hβ]
    ring
  have hwi : wt g s 0 ≠ wt g s 1 := by
    intro he
    have hh := congrArg (fun z : ℤ => (z : ℝ)) he
    rw [hw0, hw1] at hh
    exact hneq (by linarith)
  have hmixed : ∃ i j, g i = g j ∧ s i = true ∧ s j = false := by
    obtain ⟨i,j,hij,hi,hj⟩ := hmix
    refine ⟨i,j,hij,?_,?_⟩
    · cases hsi : s i <;> simp [sg, hsi] at hi ⊢
    · cases hsj : s j <;> simp [sg, hsj] at hj ⊢
  have hentries := gram_entries R g s a b c x ha hb hc hx hGram
  have hprod : ((sm g s 0 * sm g s 1 : ℤ) : ℝ) = 4 * γ := by
    push_cast
    rw [← hm₁, ← hm₂, hγ]
    ring
  rcases enumeration g s (by omega) (by omega) hmixed hwi with hQ | hW
  · obtain ⟨hm,π,hπ,hA⟩ := hQ
    have hγ0 : γ = 0 := by rw [hm] at hprod; norm_num at hprod; linarith
    have hc0 : c = 0 := by
      rcases hcouple with hh | ⟨hh, _⟩
      · exact hh.2
      · exact (hh hγ0).elim
    left
    refine ⟨Equiv.ofBijective π hπ, ?_⟩
    ext i j
    simpa only [hentries i j, hc0, mul_zero, add_zero, hA,
      Matrix.submatrix_apply, Equiv.ofBijective_apply] using qz_cast (π i) (π j)
  · obtain ⟨hw, hm, π, hπ, hAB⟩ := hW
    have hab : α + β = 7/2 ∧ α*β - γ^2 = 2 := by
      rcases hw with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
        rw [h0] at hw0 <;> rw [h1] at hw1 <;> norm_num at hw0 hw1
      all_goals
        rcases hm with hm | hm <;> rw [hm] at hprod <;> norm_num at hprod
        all_goals constructor <;> nlinarith
    have habs : |γ| = 1/4 := by
      rcases hm with hm | hm <;> rw [hm] at hprod <;> norm_num at hprod
      · rw [abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_neg (by linarith)]
        linarith
    have hγne : γ ≠ 0 := by intro he; simp [he] at habs
    rcases hcouple with ⟨he,_⟩ | ⟨_,q,hq0,hq1,hq,hcq⟩
    · exact (hγne he).elim
    · have hqs : q = FPC.cStar := by
        apply coupled_unique hroot q
        refine ⟨hq0,hq1,?_⟩
        simpa only [habs, hk, hab.1, hab.2] using hq
      right
      refine ⟨Equiv.ofBijective π hπ, ?_⟩
      ext i j
      have hA := congrArg (fun z : ℤ => (z : ℝ)) (hAB i j).1
      have hB := congrArg (fun z : ℤ => (z : ℝ)) (hAB i j).2
      push_cast at hB
      have hprod' : (sm g s 0 : ℝ) * (sm g s 1 : ℝ) = 4*γ := by
        exact_mod_cast hprod
      rw [hprod'] at hB
      change R i j = FPC.W FPC.cStar (π i) (π j)
      rw [hentries, hcq, habs, ← hqs, ← wz_cast, ← hA, ← hB]
      ring

lemma rowLen_perm (A : Matrix (Fin 4) (Fin 4) ℝ)
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rowLen (A.submatrix π π) i = rowLen A (π i) := by
  have hH : (H 4).submatrix π π = H 4 := by
    ext i j
    simp [H, onesMat, Matrix.one_apply]
  have hm : A.submatrix π π * H 4 * A.submatrix π π =
      (A * H 4 * A).submatrix π π := by
    calc
      _ = A.submatrix π π * (H 4).submatrix π π * A.submatrix π π := by rw [hH]
      _ = _ := by simp only [Matrix.submatrix_mul_equiv]
  simp only [rowLen, rowLenSq, hm, Matrix.submatrix_apply]

lemma Q_unequal (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R ∈ FPC.Orb FPC.Q) : ¬ EqualRowLengths R := by
  obtain ⟨π, rfl⟩ := hR
  intro he
  have h := he (π.symm 0) (π.symm 2)
  simp only [rowLen_perm, Equiv.apply_symm_apply] at h
  have h0 : rowLen FPC.Q 0 = Real.sqrt 2 := by
    norm_num [rowLen, rowLenSq, FPC.Q, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.vecMul, dotProduct]
  have h2 : rowLen FPC.Q 2 = 1 := by
    norm_num [rowLen, rowLenSq, FPC.Q, H, onesMat, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Matrix.vecMul, dotProduct]
    norm_num [Finset.filter_singleton]
  rw [h0, h2] at h
  have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h] at hh
  norm_num at hh

theorem solution :
    ∀ (hroot : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0)
  (R : Matrix (Fin 4) (Fin 4) ℝ),
  (R.PosSemidef ∧
    (∀ i : Fin 4, R i i = 1) ∧
    R.rank = 2 ∧
    (∀ i : Fin 4, 0 < rowLen R i) ∧
    R * H 4 * R = D R * R * D R ∧
    ¬ EqualRowLengths R) ↔
  R ∈ FPC.Orb FPC.Q ∪ FPC.Orb (FPC.W FPC.cStar) := by
  intro hroot R
  constructor
  · rintro ⟨hp, hdiag, hr, hd, heq, huneq⟩
    have hn : R ≠ onesMat 4 := by
      intro hh
      have hz := hd 0
      rw [hh] at hz
      norm_num [rowLen, rowLenSq, onesMat, H, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.one_apply, Matrix.vecMul, dotProduct] at hz
    exact classify hroot R ⟨⟨hp,hdiag,hn⟩,heq⟩ hd hr huneq
  · intro hR
    rcases hR with hQ | hW
    · obtain ⟨hf, hd, hr, _⟩ :=
        (FPC.six_orthogonal_repeated_point_fixed_points (by norm_num)).2 R hQ
      exact ⟨hf.1.1,hf.1.2.1,hr,hd,hf.2,Q_unequal R hQ⟩
    · obtain ⟨hf, hr, hd, hu, _⟩ :=
        (FPC.twelve_nonorthogonal_two_line_fixed_points (by norm_num) hroot).2 R hW
      exact ⟨hf.1.1,hf.1.2.1,hr,hd,hf.2,hu⟩

end FixedPoints.Proofs.FPC.four_dimensional_unequal_length_rank_two
