import FixedPoints.Defs
import FixedPoints.Group
import FixedPoints.Cards.FPC.convergence_reconstruction_iteration
import FixedPoints.Cards.FPC.normalized_reconstruction_produces_pearson_fixed_points
import FixedPoints.Cards.ones_not_mem_range
import FixedPoints.Cards.D_comm_rangeProj
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
open Matrix Topology
namespace FixedPoints.FPC
end FixedPoints.FPC
open FixedPoints.FPC
namespace FixedPoints.Proofs.FPC.every_pearson_fixed_point_arises_reconstruction

set_option maxHeartbeats 1000000
lemma exists_basis (p : ℕ) (R : Matrix (Fin p) (Fin p) ℝ) :
    ∃ U : Matrix (Fin p) (Fin R.rank) ℝ, Uᵀ * U = 1 ∧ range U = range R := by
  classical
  let V := LinearMap.range R.toEuclideanLin
  have hdim : Module.finrank ℝ V = R.rank :=
    (R.rank_eq_finrank_range_toLin (PiLp.basisFun 2 ℝ (Fin p))
      (PiLp.basisFun 2 ℝ (Fin p))).symm
  let b : OrthonormalBasis (Fin R.rank) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let U : Matrix (Fin p) (Fin R.rank) ℝ := fun i j => (b j).val i
  refine ⟨U, ?_, le_antisymm ?_ ?_⟩
  · ext i j
    have hh := orthonormal_iff_ite.mp b.orthonormal j i
    simp only [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
    change (fun l => U l i) ⬝ᵥ (fun l => U l j) = if j = i then 1 else 0 at hh
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct,
      eq_comm] using hh
  · change LinearMap.range U.mulVecLin ≤ range R
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := (b j).property
    exact ⟨v.ofLp, congrArg WithLp.ofLp hv⟩
  · intro v hv
    have hmem : WithLp.toLp 2 v ∈ V := by
      obtain ⟨w, hw⟩ := hv
      exact ⟨WithLp.toLp 2 w, congrArg (WithLp.toLp 2) hw⟩
    let z : V := ⟨WithLp.toLp 2 v, hmem⟩
    refine ⟨fun j => inner ℝ (b j) z, ?_⟩
    ext i
    have he := congrArg (fun x : V => x.val i) (b.sum_repr' z)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] at he
    change (∑ j, U i j * inner ℝ (b j) z) = v i at he
    exact he

lemma basis_properties {p r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) :
    IsOrthProj (U * Uᵀ) ∧ range (U * Uᵀ) = range U ∧
      Module.finrank ℝ (range U) = r := by
  have hinj : Function.Injective U.mulVec := by
    intro x y h
    have hh := congrArg (fun v => Uᵀ *ᵥ v) h
    simpa only [mulVec_mulVec, hU, one_mulVec] using hh
  refine ⟨⟨?_, by simp⟩, ?_, ?_⟩
  · calc
      (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨Uᵀ *ᵥ v, mulVec_mulVec v U Uᵀ⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨U *ᵥ v, ?_⟩
      change (U * Uᵀ) *ᵥ (U *ᵥ v) = U *ᵥ v
      rw [mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
  · change Module.finrank ℝ (LinearMap.range U.mulVecLin) = r
    simpa only [FixedPoints.range, Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] using
      (LinearMap.finrank_range_of_inj (f := U.mulVecLin) hinj)

lemma basis_fixes_matrix {p r s : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (A : Matrix (Fin p) (Fin s) ℝ)
    (hA : range A ≤ range U) : (U * Uᵀ) * A = A := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨v, hv⟩ := hA (LinearMap.mem_range_self A.mulVecLin (Pi.single j 1))
  change U *ᵥ v = A *ᵥ Pi.single j 1 at hv
  rw [← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hU, Matrix.mul_one]

lemma restriction_posDef {p r : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R.PosSemidef) (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hRange : range U = range R) :
    (Uᵀ * R * U).PosDef := by
  have hRT : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hpsd : (Uᵀ * R * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.conjTranspose_mul_mul_same U
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hpsd.isHermitian, ?_⟩
  intro x hx
  apply lt_of_le_of_ne' (hpsd.dotProduct_mulVec_nonneg x)
  intro hz
  have hzero : R *ᵥ (U *ᵥ x) = 0 := by
    apply hR.dotProduct_mulVec_zero_iff.mp
    simpa only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] using hz
  have hm : U *ᵥ x ∈ range R := hRange ▸ (show U *ᵥ x ∈ range U from ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := hm
  change R *ᵥ y = U *ᵥ x at hy
  have hUx : U *ᵥ x = 0 := by
    apply dotProduct_self_eq_zero.mp
    calc
      (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = (U *ᵥ x) ⬝ᵥ (R *ᵥ y) := by rw [hy]
      _ = (R *ᵥ (U *ᵥ x)) ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRT]
      _ = 0 := by rw [hzero, zero_dotProduct]
  apply hx
  have hh := congrArg (fun v => Uᵀ *ᵥ v) hUx
  simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] using hh

lemma restriction_equation {p r : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R ∈ FixedPointSet p) (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hRange : range U = range R) :
    (Uᵀ * R * U) * (Uᵀ * H p * U) * (Uᵀ * R * U) =
      (Uᵀ * D R * U) * (Uᵀ * R * U) * (Uᵀ * D R * U) := by
  have hPR := basis_fixes_matrix U hU R (le_of_eq hRange.symm)
  have hRT : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.1.1.isHermitian.eq
  have hRP : R * (U * Uᵀ) = R := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hRT] using
      congrArg Matrix.transpose hPR
  calc
    _ = Uᵀ * ((R * (U * Uᵀ)) * H p * ((U * Uᵀ) * R)) * U := by
      simp only [Matrix.mul_assoc]
    _ = Uᵀ * (R * H p * R) * U := by rw [hRP, hPR]
    _ = Uᵀ * (D R * R * D R) * U := by rw [hR.2]
    _ = Uᵀ * (D R * (((U * Uᵀ) * R) * (U * Uᵀ)) * D R) * U := by
      rw [hPR, hRP]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma reconstruct_of_limit {p r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin r) ℝ)
    (hY : Filter.Tendsto (PosEq.Y (Uᵀ * H p * U) (Uᵀ * A * U))
      Filter.atTop (nhds Y)) :
    FPC.reconstruct U A = U * PosEq.G (Uᵀ * H p * U) Y * Uᵀ := by
  classical
  have hex : ∃ Z, Filter.Tendsto (PosEq.Y (Uᵀ * H p * U) (Uᵀ * A * U))
      Filter.atTop (nhds Z) := ⟨Y, hY⟩
  have he := tendsto_nhds_unique (Classical.choose_spec hex) hY
  simp only [FPC.reconstruct, dite_eq_left hex, he]

lemma rank_bounds {p : ℕ} (hp : 2 ≤ p) (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R ∈ FixedPointSet p) : 1 ≤ R.rank ∧ R.rank ≤ p - 1 := by
  have hones := FixedPoints.ones_not_mem_range hR
  have htop : range R ≠ ⊤ := by
    intro h
    apply hones
    rw [h]
    trivial
  have hlt : R.rank < p := by
    change Module.finrank ℝ (range R) < p
    simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_lt htop
  refine ⟨?_, by omega⟩
  by_contra h
  have hz : Module.finrank ℝ (range R) = 0 := by change R.rank = 0; omega
  have hbot := Submodule.finrank_eq_zero.mp hz
  let i : Fin p := ⟨0, by omega⟩
  have hm : R *ᵥ Pi.single i 1 ∈ range R := ⟨Pi.single i 1, rfl⟩
  rw [hbot] at hm
  have hzero : R *ᵥ Pi.single i 1 = 0 := hm
  have hii := congrFun hzero i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, hR.1.2.1 i, Pi.zero_apply,
    one_ne_zero] using hii

lemma fixed_reconstruction (p : ℕ) (hp : 2 ≤ p)
    (R : Matrix (Fin p) (Fin p) ℝ) (hR : R ∈ FixedPointSet p) :
    1 ≤ R.rank ∧ R.rank ≤ p - 1 ∧
    ones p ∉ range R ∧ (∀ i, 0 < rowLen R i) ∧
    ∃ (U : Matrix (Fin p) (Fin R.rank) ℝ)
      (Ystar : Matrix (Fin R.rank) (Fin R.rank) ℝ),
      Uᵀ * U = 1 ∧ range U = range R ∧
      D R * (U * Uᵀ) = (U * Uᵀ) * D R ∧
      Filter.Tendsto
        (PosEq.Y (Uᵀ * H p * U) (Uᵀ * D R * U))
        Filter.atTop (nhds Ystar) ∧
      U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ = R ∧
      ∀ i, (U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ) i i = 1 := by
  obtain ⟨hr, hrp⟩ := rank_bounds hp R hR
  have hones := FixedPoints.ones_not_mem_range hR
  have hd := FixedPoints.Goal.every_d_i_is_positive_on p (by omega) R hR.1
  obtain ⟨U, hU, hUR⟩ := exists_basis p R
  obtain ⟨hP, hPU, hdim⟩ := basis_properties U hU
  have hPR := hPU.trans hUR
  have hc := FixedPoints.D_comm_rangeProj hR (U * Uᵀ) hP hPR
  have hconv := FixedPoints.FPC.convergence_reconstruction_iteration p R.rank
    (range R) (U * Uᵀ) (D R) U (Uᵀ * H p * U) (Uᵀ * D R * U)
    (PosEq.Bmat (Uᵀ * H p * U) (Uᵀ * D R * U)) hp hr hrp rfl hones
    hP hPR (by simp [D]) (by simpa only [D, diagonal_apply_eq] using hd)
    hc hU hUR rfl rfl rfl
  obtain ⟨Y, hlim, hG, heq⟩ := FixedPoints.posEq_construction
    (Uᵀ * H p * U) (Uᵀ * D R * U) hconv.1 hconv.2.1
  have hsame : PosEq.G (Uᵀ * H p * U) Y = Uᵀ * R * U :=
    (FixedPoints.posEq_existsUnique _ _ hconv.1 hconv.2.1).unique
      ⟨hG, heq⟩ ⟨restriction_posDef R hR.1.1 U hU hUR,
        restriction_equation R hR U hU hUR⟩
  have hfix := basis_fixes_matrix U hU R (le_of_eq hUR.symm)
  have hRT : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.1.1.isHermitian.eq
  have hfixR : R * (U * Uᵀ) = R := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hRT] using
      congrArg Matrix.transpose hfix
  have hrec : U * PosEq.G (Uᵀ * H p * U) Y * Uᵀ = R := by
    rw [hsame]
    calc
      U * (Uᵀ * R * U) * Uᵀ = ((U * Uᵀ) * R) * (U * Uᵀ) := by
        simp only [Matrix.mul_assoc]
      _ = R := by rw [hfix, hfixR]
  refine ⟨hr, hrp, hones, hd, U, Y, hU, hUR, hc, hlim, hrec, ?_⟩
  intro i
  rw [hrec]
  exact hR.1.2.1 i

theorem solution :
    ∀ (p : ℕ), 2 ≤ p →
  (∀ R : Matrix (Fin p) (Fin p) ℝ, R ∈ FixedPointSet p →
    1 ≤ R.rank ∧ R.rank ≤ p - 1 ∧
    ones p ∉ range R ∧ (∀ i, 0 < rowLen R i) ∧
    ∃ (U : Matrix (Fin p) (Fin R.rank) ℝ)
      (Ystar : Matrix (Fin R.rank) (Fin R.rank) ℝ),
      Uᵀ * U = 1 ∧ range U = range R ∧
      D R * (U * Uᵀ) = (U * Uᵀ) * D R ∧
      Filter.Tendsto
        (PosEq.Y (Uᵀ * H p * U) (Uᵀ * D R * U))
        Filter.atTop (nhds Ystar) ∧
      U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ = R ∧
      ∀ i, (U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ) i i = 1) ∧
  FixedPointSet p =
    {R : Matrix (Fin p) (Fin p) ℝ |
      ∃ (r : ℕ) (U : Matrix (Fin p) (Fin r) ℝ)
        (d : Fin p → ℝ) (κ : ℝ)
        (Ystar : Matrix (Fin r) (Fin r) ℝ),
        1 ≤ r ∧ r ≤ p - 1 ∧ Uᵀ * U = 1 ∧
        ones p ∉ range U ∧ (∀ i, 0 < d i) ∧
        diagonal d * (U * Uᵀ) = (U * Uᵀ) * diagonal d ∧
        Filter.Tendsto
          (PosEq.Y (Uᵀ * H p * U) (Uᵀ * diagonal d * U))
          Filter.atTop (nhds Ystar) ∧
        0 < κ ∧
        (∀ i, (U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ) i i = κ) ∧
        R = κ⁻¹ • (U * PosEq.G (Uᵀ * H p * U) Ystar * Uᵀ)} := by
  intro p hp
  refine ⟨fixed_reconstruction p hp, ?_⟩
  ext R
  constructor
  · intro hR
    obtain ⟨hr, hrp, hones, hd, U, Y, hU, hUR, hc, hlim, hrec, hdiag⟩ :=
      fixed_reconstruction p hp R hR
    refine ⟨R.rank, U, rowLen R, 1, Y, hr, hrp, hU, ?_, hd, hc,
      hlim, zero_lt_one, hdiag, ?_⟩
    · rwa [hUR]
    · simpa only [inv_one, one_smul] using hrec.symm
  · rintro ⟨r, U, d, κ, Y, hr, hrp, hU, hones, hd, hc, hlim, hκ, hdiag, hR⟩
    obtain ⟨hP, hPU, hdim⟩ := basis_properties U hU
    have hconv := FixedPoints.FPC.convergence_reconstruction_iteration p r
      (range U) (U * Uᵀ) (diagonal d) U (Uᵀ * H p * U) (Uᵀ * diagonal d * U)
      (PosEq.Bmat (Uᵀ * H p * U) (Uᵀ * diagonal d * U)) hp hr hrp hdim hones
      hP hPU (by simp) (by simpa only [diagonal_apply_eq] using hd)
      hc hU rfl rfl rfl rfl
    have hrec := reconstruct_of_limit U (diagonal d) Y hlim
    have hfixed := FixedPoints.FPC.normalized_reconstruction_produces_pearson_fixed_points
      p r (range U) (U * Uᵀ) d U κ hp hr hrp hdim hones hP hPU hd hc hU rfl
      hconv.1 hconv.2.1 ⟨Y, hlim⟩ (by simpa only [hrec] using hdiag) hκ
    rwa [hrec, ← hR] at hfixed

end FixedPoints.Proofs.FPC.every_pearson_fixed_point_arises_reconstruction
