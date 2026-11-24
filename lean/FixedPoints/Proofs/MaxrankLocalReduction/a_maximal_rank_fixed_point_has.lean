import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.FullrankLocal.full_rank_blocks_are_forced_to
open FixedPoints.MaxrankLocalReduction
namespace FixedPoints.Proofs.MaxrankLocalReduction.a_maximal_rank_fixed_point_has

open Matrix

lemma sum_size {p : ℕ} (G : Group.Data p) : ∑ a, G.size a = p := by
  simpa [Group.Data.size] using
    Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin p)) (Finset.univ : Finset (Fin G.s)) G.grp

lemma rank_sum_le {p s : ℕ} (P : Fin s → Matrix (Fin p) (Fin p) ℝ) :
    (∑ a, P a).rank ≤ ∑ a, (P a).rank := by
  have heq : (∑ a, P a).mulVecLin = ∑ a, (P a).mulVecLin := by
    ext v i
    simp
  have h := LinearMap.rank_finset_sum_le Finset.univ (fun a => (P a).mulVecLin)
  rw [← heq] at h
  have h' : ((∑ a, P a).rank : Cardinal.{0}) ≤ ∑ a, ((P a).rank : Cardinal.{0}) := by
    simp only [Matrix.rank]
    simp_rw [Module.finrank_eq_rank]
    exact h
  exact_mod_cast h'

lemma sumP_mul {p : ℕ} (G : Group.Data p) (hG : G.Valid) (b : Fin G.s) :
    (∑ a, G.P a) * G.P b = G.P b := by
  rw [Finset.sum_mul]
  refine (Finset.sum_eq_single b ?_ (by simp)).trans (hG.1 b).1.1
  intro a _ hab
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases ha : G.P a i k = 0
  · simp [ha]
  · have hb : G.P b k j = 0 := by
      by_contra hb
      exact hab (((hG.1 a).2.1 i k ha).2.symm.trans ((hG.1 b).2.1 k j hb).1)
    simp [hb]

lemma sumP_mul_R {p : ℕ} (G : Group.Data p) (hG : G.Valid) :
    (∑ a, G.P a) * G.R = G.R := by
  have hd : ∀ a, (∑ b, G.P b) *ᵥ Group.dir (G.P a) = Group.dir (G.P a) := by
    intro a
    rw [Group.dir, Matrix.mulVec_smul, Matrix.mulVec_mulVec, sumP_mul G hG]
  simp only [Group.Data.R, mul_add, Finset.mul_sum, Matrix.mul_smul,
    mul_sub, Matrix.mul_vecMulVec, hd, sumP_mul G hG]

lemma rank_le_sum_local {p : ℕ} (G : Group.Data p) (hG : G.Valid) :
    G.R.rank ≤ ∑ a, (G.localP a).rank := by
  calc
    G.R.rank = ((∑ a, G.P a) * G.R).rank := congrArg Matrix.rank (sumP_mul_R G hG).symm
    _ ≤ (∑ a, G.P a).rank := Matrix.rank_mul_le_left _ _
    _ ≤ ∑ a, (G.P a).rank := rank_sum_le G.P
    _ = ∑ a, (G.localP a).rank := by
      apply Finset.sum_congr rfl
      intro a _
      exact (G.rank_localP (hG.1 a).2.1).symm

lemma exists_deficient {p : ℕ} (G : Group.Data p) (hG : G.Valid)
    (hsize : ∀ a, 1 ≤ G.size a) : ∃ a, (G.localP a).rank < G.size a := by
  by_contra! h
  have hm : ∀ a, Group.mean (G.P a) = (G.size a : ℝ) := by
    intro a
    have hr : (G.localP a).rank = G.size a :=
      Nat.le_antisymm (by simpa using (G.localP a).rank_le_card_width) (h a)
    have ht := (FixedPoints.FullrankLocal.full_rank_blocks_are_forced_to
      (G.size a) (hsize a) (G.localP a) (Group.mean (G.localP a))
      (Group.dir (G.localP a))
      (G.isOrthProj_localP (hG.1 a).2.1 (hG.1 a).1) hr
      (by simp [Group.mean, dotProduct, pow_two]) rfl).2.1
    unfold Group.Data.localP at ht
    rw [Group.mean_submatrix (G.coords a) (G.coords a).injective (G.P a)
      (G.supp_range (hG.1 a).2.1)] at ht
    exact ht
  have hs : (∑ a, Group.mean (G.P a)) = (p : ℝ) := by
    simp_rw [hm]
    exact_mod_cast sum_size G
  exact (ne_of_lt hG.2.2) hs

theorem solution :
    ∀ {p : ℕ} (hp : 1 ≤ p)
    {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R ∈ FixedPointSet p) (hrank : R.rank = p - 1)
    (G : Group.Data p) (hGrouped : G.GroupedByRowLength R)
    (hsize : ∀ a : Fin G.s, 1 ≤ G.size a),
  ∃ a : Fin G.s,
    (G.localP a).rank = G.size a - 1 ∧
    (∀ b : Fin G.s, (G.localP b).rank = G.size b - 1 → b = a) ∧
    (∀ b : Fin G.s, b ≠ a → (G.localP b).rank = G.size b) := by
  classical
  intro p hp R hR hrank G hGrouped hsize
  have hG : G.Valid := hGrouped.1.1
  have hr : ∀ a, (G.localP a).rank ≤ G.size a := by
    intro a
    simpa using (G.localP a).rank_le_card_width
  have hsum : p - 1 ≤ ∑ a, (G.localP a).rank := by
    rw [← hrank, ← hGrouped.1.2.1]
    exact rank_le_sum_local G hG
  let d : Fin G.s → ℕ := fun a => G.size a - (G.localP a).rank
  have hdsum : ∑ a, d a ≤ 1 := by
    dsimp [d]
    rw [Finset.sum_tsub_distrib _ (fun a _ => hr a), sum_size]
    omega
  obtain ⟨a, ha⟩ := exists_deficient G hG hsize
  have hapos : 0 < d a := Nat.sub_pos_of_lt ha
  have hale : d a ≤ 1 := (Finset.single_le_sum (fun b _ => Nat.zero_le (d b))
    (Finset.mem_univ a)).trans hdsum
  have haone : d a = 1 := by omega
  have hz : ∀ b, b ≠ a → d b = 0 := by
    intro b hba
    have hpair := Finset.sum_le_sum_of_subset
      (f := d) (Finset.subset_univ ({a, b} : Finset (Fin G.s)))
    simp only [Finset.sum_pair hba.symm] at hpair
    omega
  refine ⟨a, ?_, ?_, ?_⟩
  · dsimp [d] at haone
    omega
  · intro b hb
    by_contra hba
    have hbzero := hz b hba
    have hbsize := hsize b
    dsimp [d] at hbzero
    omega
  · intro b hba
    have hbzero := hz b hba
    have hbr := hr b
    dsimp [d] at hbzero
    omega

end FixedPoints.Proofs.MaxrankLocalReduction.a_maximal_rank_fixed_point_has
