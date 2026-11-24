import FixedPoints.Defs
import FixedPoints.GC4Angular
import FixedPoints.GC4NormalForm
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.angChart
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.normalCoordInv
import FixedPoints.Cards.GC4.angular_coordinates_rank_two
import FixedPoints.Cards.GC4.derivative_block_form_rank_two
import FixedPoints.Cards.GC4.other_fixed_points_rank_at_most_two
import FixedPoints.Cards.GC4.spectra_at_fixed_points
import FixedPoints.Cards.FPC.complete_four_dimensional_fixed_point_classification
import FixedPoints.Cards.FPC.tetrahedral_fixed_point
import FixedPoints.Cards.FPC.four_triangle_orthogonal_point_fixed_points
import FixedPoints.Cards.FPC.six_antipodal_correlated_pair_fixed_points
import FixedPoints.Cards.FPC.isolating_intervals_coupled_quartic
import FixedPoints.Cards.Goal.every_d_i_is_positive_on
import FixedPoints.Helpers.N4.CurveCover
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.Angular
import FixedPoints.Helpers.N4.NormalSplit

/-! Proof of card `normal_form_rank_two` (01a2067e-72d6).

Manuscript `global_convergence_n4`, L4053–L4091.

* The type of the fixed point (L4044–L4051): a rank-two fixed point of the natural domain lies in
  `Orb Q`, `Orb W(c*)` or `A` (classification of the fixed points of order four), and `A` is covered
  by the relabelled `curveC t`, `0 ≤ t ≤ 1/3` (`curve_cover`). Card 72d5 then gives the
  characteristic polynomial of `A₂` as a product of three real linear factors, one of them with root
  of modulus greater than one (`charpoly_A2`).
* Translation and derivative block form (L4055–L4065): `x = ξ - ξ_*`, `e = E` (`E_* = 0`); the
  lower blocks of `L` vanish (card 72d5), so `L (x, e) = (A₂ x + B₀ e, 0)` (`L_append`).
* The shear `x̂ = x + A₂⁻¹ B₀ e` (L4066–L4074): `Λ` (`normLin`) maps normal-form coordinates to the
  displacement of the angular parameters, `Ψ` (`normInv`) is its inverse; `Ψ ∘ L ∘ Λ` is
  `(v, y) ↦ (C v, A y)` (`normInv_L_normLin`).
* The splitting of `x̂` along the generalized eigenspaces (L4077–L4080): `split_by_modulus`
  (`Helpers/N4/NormalSplit.lean`) gives `u ≥ 1`, `Q`, `C_s`, `A`, `ρ(C) ≤ 1`, `ρ(A⁻¹) < 1`.
* The normal form (L4081–L4091): `G = Ψ ∘ (· - w₀) ∘ chart⁻¹ ∘ F ∘ chart ∘ (w₀ + Λ ·)` with the
  analytic inverse chart of card 72d2; `f = G₁ - C`, `g = G₂ - A`. They are smooth on a ball where
  all the compositions are defined, vanish at `0`, and `DG(0) = Ψ ∘ L ∘ Λ` because
  `D(chart⁻¹)(v₀) ∘ Dc = id`, so `Df(0) = Dg(0) = 0`.
-/

open Matrix Polynomial Topology
open scoped ContDiff

namespace FixedPoints.Proofs.GC4.normal_form_rank_two

open FixedPoints.GC4

/-! ### The type of the fixed point and the spectrum of `A₂` -/

lemma fixed_of_pearson (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : NaturalDomain M) (hf : pearson M = M) : M ∈ FixedPointSet 4 := by
  refine ⟨hM, ?_⟩
  have hpos : ∀ i, rowLen M i ≠ 0 := fun i =>
    (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) M hM i).ne'
  ext i j
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hf
  simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  field_simp [hpos] at h
  nlinarith only [h]

lemma coupled_root_unique : ∃! c : ℝ, (121 / 1000 < c ∧ c < 122 / 1000) ∧
    33 * c ^ 4 - 28 * c ^ 3 + 166 * c ^ 2 - 28 * c + 1 = 0 := by
  have h := (FixedPoints.FPC.isolating_intervals_coupled_quartic
    (Polynomial.C 33 * Polynomial.X ^ 4 - Polynomial.C 28 * Polynomial.X ^ 3 +
      Polynomial.C 166 * Polynomial.X ^ 2 - Polynomial.C 28 * Polynomial.X + Polynomial.C 1)
    rfl).2
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using h

/-- A rank-two fixed point of the natural domain is of type `A`, `B` or `𝒞` (L4044–L4051). -/
lemma rank_two_fixed_type (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : NaturalDomain M)
    (hf : pearson M = M) (hr : M.rank = 2) :
    M ∈ FPC.Orb FPC.Q ∨ M ∈ FPC.Orb (FPC.W FPC.cStar) ∨
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 3 ∧ M ∈ FPC.Orb (GC4.curveC t) := by
  have hfp := fixed_of_pearson M hM hf
  have hc := (FixedPoints.FPC.complete_four_dimensional_fixed_point_classification
    (by norm_num) coupled_root_unique SignFixed rfl).1
  rw [hc] at hfp
  rcases hfp with ((((((hA | hs) | hQ) | hW) | hT) | hU) | hV)
  · exact Or.inr (Or.inr (FixedPoints.Helpers.N4CurveCover.curve_cover M hA))
  · have h1 := ((FixedPoints.GC4.other_fixed_points_rank_at_most_two M).2.2 hs).2.2.1
    omega
  · exact Or.inl hQ
  · exact Or.inr (Or.inl hW)
  · have ht := (FixedPoints.FPC.tetrahedral_fixed_point (by norm_num)).2.2.2.1
    have he : M = FPC.T := hT
    change FPC.T.rank = 3 at ht
    rw [he, ht] at hr
    omega
  · have ht := ((FixedPoints.FPC.four_triangle_orthogonal_point_fixed_points
      (by norm_num)).2 M hU).1
    omega
  · have ht := ((FixedPoints.FPC.six_antipodal_correlated_pair_fixed_points
      (by norm_num)).2 M hV).2.2.1
    omega

/-- The characteristic polynomial of `A₂` splits over `ℝ`, with a root of modulus greater than one
(L4044–L4053). -/
lemma charpoly_A2 (v₀ : Fin 6 → ℝ) (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    (hN : NaturalDomain (corrOfVec v₀)) (hfix : pearson (corrOfVec v₀) = corrOfVec v₀)
    (hrank : (corrOfVec v₀).rank = 2)
    (hQ : corrOfVec v₀ ∈ FPC.Orb FPC.Q →
        (blockA2 L).charpoly =
          (Polynomial.X - Polynomial.C (1 / Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (3 / Real.sqrt 2)))
    (hW : corrOfVec v₀ ∈ FPC.Orb (FPC.W FPC.cStar) →
        ∃ η ℓ : ℝ, 0 < η ∧ η < 1 ∧ 1 < ℓ ∧
          (blockA2 L).charpoly =
            (Polynomial.X - Polynomial.C η) ^ 2 * (Polynomial.X - Polynomial.C ℓ))
    (hC : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → corrOfVec v₀ ∈ FPC.Orb (curveC t) →
        (blockA2 L).charpoly =
          (Polynomial.X - Polynomial.C 1) *
            (Polynomial.X - Polynomial.C (1 + 6 * t ^ 2)) *
            (Polynomial.X - Polynomial.C (2 - 6 * t ^ 2)) ∧
        4 / 3 ≤ 2 - 6 * t ^ 2) :
    ∃ lam : Fin 3 → ℝ, (blockA2 L).charpoly = ∏ i, (X - C (lam i)) ∧ ∃ i, 1 < |lam i| := by
  rcases rank_two_fixed_type _ hN hfix hrank with hq | hw | ⟨t, ht0, ht1, ht⟩
  · refine ⟨![1 / Real.sqrt 2, Real.sqrt 2, 3 / Real.sqrt 2], ?_, 1, ?_⟩
    · rw [hQ hq, Fin.prod_univ_three]; rfl
    · have h2 : 1 < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simpa [abs_of_pos (lt_trans one_pos h2)] using h2
  · obtain ⟨η, ℓ, -, -, hℓ, hp⟩ := hW hw
    refine ⟨![η, η, ℓ], ?_, 2, ?_⟩
    · rw [hp, Fin.prod_univ_three, sq]; rfl
    · simpa [abs_of_pos (lt_trans one_pos hℓ)] using hℓ
  · obtain ⟨hp, hb⟩ := hC t ht0 ht1 ht
    refine ⟨![1, 1 + 6 * t ^ 2, 2 - 6 * t ^ 2], ?_, 2, ?_⟩
    · rw [hp, Fin.prod_univ_three]; rfl
    · have : 1 < 2 - 6 * t ^ 2 := by linarith
      simpa [abs_of_pos (lt_trans one_pos this)] using this

/-! ### The shear and the splitting as linear maps -/

lemma append_add (a b c d : Fin 3 → ℝ) :
    Fin.append (a + b) (c + d) = Fin.append a c + Fin.append b d := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

lemma append_smul (t : ℝ) (a c : Fin 3 → ℝ) :
    Fin.append (t • a) (t • c) = t • Fin.append a c := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.smul_apply, Fin.append_left, Fin.append_right]

/-- The upper three angular coordinates `ξ`. -/
def upper (z : Fin 6 → ℝ) : Fin 3 → ℝ := fun i => z (Fin.castAdd 3 i)

/-- The lower three angular coordinates `e = E`. -/
def lower (z : Fin 6 → ℝ) : Fin 3 → ℝ := fun i => z (Fin.natAdd 3 i)

lemma upper_append (x e : Fin 3 → ℝ) : upper (Fin.append x e) = x := by
  ext i; simp [upper]

lemma lower_append (x e : Fin 3 → ℝ) : lower (Fin.append x e) = e := by
  ext i; simp only [lower, Fin.append_right]

lemma append_upper_lower (z : Fin 6 → ℝ) : Fin.append (upper z) (lower z) = z :=
  Fin.append_castAdd_natAdd

/-! ### The block form of `L` -/

/-- `L (x, e) = (A₂ x + B₀ e, 0)` once the lower blocks of `L` vanish (L4060–L4065). -/
lemma L_append (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (hL : ∀ z, eCoord (L z) = 0)
    (x e : Fin 3 → ℝ) :
    L (Fin.append x e) = Fin.append (blockA2 L *ᵥ x + blockB0 L *ᵥ e) (0 : Fin 3 → ℝ) := by
  have hsum : L (Fin.append x e) =
      ∑ j : Fin 3, x j • L (Pi.single (Fin.castAdd 3 j) 1) +
        ∑ j : Fin 3, e j • L (Pi.single (Fin.natAdd 3 j) 1) := by
    have h1 : Fin.append x e = ∑ k : Fin 6, Fin.append x e k • Pi.single k (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have h2 := Fin.sum_univ_add (a := 3) (b := 3)
      (fun k => Fin.append x e k • L (Pi.single k (1 : ℝ)))
    simp only [Fin.append_left, Fin.append_right] at h2
    rw [h1, map_sum]
    simp only [map_smul]
    exact h2
  have hup : upper (L (Fin.append x e)) = blockA2 L *ᵥ x + blockB0 L *ᵥ e := by
    ext j
    simp [upper, hsum, Finset.sum_apply, Matrix.mulVec, dotProduct, blockA2, blockB0, mul_comm]
  have hlo : lower (L (Fin.append x e)) = 0 := by
    have h := hL (Fin.append x e)
    ext j
    have hj := congrFun h j
    fin_cases j <;> simpa [eCoord, lower] using hj
  rw [← append_upper_lower (L (Fin.append x e)), hup, hlo]

section Normal

variable (L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) {u : ℕ}
  (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))

/-- `A₂⁻¹ B₀ e`, the shear (L4066). -/
noncomputable def shear (e : Fin 3 → ℝ) : Fin 3 → ℝ := (blockA2 L)⁻¹ *ᵥ (blockB0 L *ᵥ e)

lemma shear_add (e e' : Fin 3 → ℝ) : shear L (e + e') = shear L e + shear L e' := by
  simp [shear, Matrix.mulVec_add]

lemma shear_smul (t : ℝ) (e : Fin 3 → ℝ) : shear L (t • e) = t • shear L e := by
  simp [shear, Matrix.mulVec_smul]

lemma shear_zero : shear L 0 = 0 := by simp [shear]

/-- `Λ`: normal-form coordinates `((s, e), y)` to the displacement `(x, e)` of the angular
parameters, `x = Q⁻¹ (s, y) - A₂⁻¹ B₀ e` (L4066–L4080). -/
noncomputable def normLinₗ :
    (((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun p := Fin.append (Q.symm (p.1.1, p.2) - shear L p.1.2) p.1.2
  map_add' p q := by
    rw [← append_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, shear_add]
    rw [← Prod.mk_add_mk, map_add]
    abel
  map_smul' t p := by
    simp only [RingHom.id_apply]
    rw [← append_smul]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, shear_smul]
    rw [← Prod.smul_mk, map_smul, smul_sub]

/-- `Λ` as a continuous linear map. -/
noncomputable def normLin :
    (((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap (normLinₗ L Q)

lemma normLin_apply (p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :
    normLin L Q p = Fin.append (Q.symm (p.1.1, p.2) - shear L p.1.2) p.1.2 := rfl

lemma normalParam_eq (w₀ : Fin 6 → ℝ) (p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :
    normalParam w₀ L Q p = w₀ + normLin L Q p := rfl

/-- `Ψ`: the inverse of `Λ`, `x̂ = x + A₂⁻¹ B₀ e` and `(s, y) = Q x̂`. -/
noncomputable def normInvₗ :
    (Fin 6 → ℝ) →ₗ[ℝ] (((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) where
  toFun z := (((Q (upper z + shear L (lower z))).1, lower z), (Q (upper z + shear L (lower z))).2)
  map_add' z z' := by
    have hu : upper (z + z') = upper z + upper z' := rfl
    have hl : lower (z + z') = lower z + lower z' := rfl
    rw [hu, hl, shear_add,
      show upper z + upper z' + (shear L (lower z) + shear L (lower z')) =
        (upper z + shear L (lower z)) + (upper z' + shear L (lower z')) by abel, map_add]
    rfl
  map_smul' t z := by
    have hu : upper (t • z) = t • upper z := rfl
    have hl : lower (t • z) = t • lower z := rfl
    rw [hu, hl, shear_smul, ← smul_add, map_smul]
    rfl

/-- `Ψ` as a continuous linear map. -/
noncomputable def normInv :
    (Fin 6 → ℝ) →L[ℝ] (((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :=
  LinearMap.toContinuousLinearMap (normInvₗ L Q)

lemma normInv_apply (z : Fin 6 → ℝ) :
    normInv L Q z =
      (((Q (upper z + shear L (lower z))).1, lower z), (Q (upper z + shear L (lower z))).2) := rfl

lemma normInv_normLin (p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :
    normInv L Q (normLin L Q p) = p := by
  rw [normInv_apply, normLin_apply, upper_append, lower_append, sub_add_cancel,
    ContinuousLinearEquiv.apply_symm_apply]

lemma normLin_normInv (z : Fin 6 → ℝ) : normLin L Q (normInv L Q z) = z := by
  rw [normInv_apply, normLin_apply]
  simp only [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel_right]
  exact append_upper_lower z

/-- `Ψ ∘ L ∘ Λ = C ⊕ A` (L4066–L4080). -/
lemma normInv_L_normLin (hL : ∀ z, eCoord (L z) = 0) (hdet : IsUnit (blockA2 L).det)
    (Cs : (Fin (3 - u) → ℝ) →L[ℝ] (Fin (3 - u) → ℝ)) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
    (hblock : ∀ x : Fin 3 → ℝ, Q (blockA2 L *ᵥ x) = (Cs (Q x).1, A (Q x).2))
    (p : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :
    normInv L Q (L (normLin L Q p)) = ((Cs p.1.1, 0), A p.2) := by
  rw [normLin_apply, L_append L hL, normInv_apply, upper_append, lower_append, shear_zero,
    add_zero]
  have hA : blockA2 L *ᵥ (Q.symm (p.1.1, p.2) - shear L p.1.2) + blockB0 L *ᵥ p.1.2 =
      blockA2 L *ᵥ Q.symm (p.1.1, p.2) := by
    rw [Matrix.mulVec_sub, shear, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, sub_add_cancel]
  rw [hA, hblock, ContinuousLinearEquiv.apply_symm_apply]

end Normal

/-! ### The normal form -/

theorem solution :
    ∀ (v₀ : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 4)) (w₀ : Fin 6 → ℝ)
      (Dc L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)),
      NaturalDomain (GC4.corrOfVec v₀) → pearson (GC4.corrOfVec v₀) = GC4.corrOfVec v₀ →
      (GC4.corrOfVec v₀).rank = 2 →
      0 < w₀ 0 → w₀ 0 < Real.pi → GC4.eCoord w₀ = 0 → GC4.angChart σ w₀ = v₀ →
      HasFDerivAt (GC4.angChart σ) Dc w₀ →
      HasFDerivAt (fun w => GC4.coordMap (GC4.angChart σ w)) (Dc.comp L) w₀ →
      ∃ (u : ℕ) (Q : (Fin 3 → ℝ) ≃L[ℝ] (Fin (3 - u) → ℝ) × (Fin u → ℝ))
        (C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (A : (Fin u → ℝ) ≃L[ℝ] (Fin u → ℝ))
        (f : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ))) (g : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin u → ℝ))
        (r : ℝ),
        GC4.IsNormalForm σ w₀ L u Q C A f g r := by
  intro v₀ σ w₀ Dc L hN hfix hrank hw0 hwpi he hchart hDc hDF
  -- the block form and the spectrum of `A₂` (card 72d5) and the splitting by modulus
  obtain ⟨hL1, -, hdet, hQt, hWt, hCt⟩ :=
    FixedPoints.GC4.derivative_block_form_rank_two v₀ σ w₀ Dc L hN hfix hrank hw0 hwpi he
      hchart hDc hDF
  obtain ⟨lam, hchar, hbig⟩ := charpoly_A2 v₀ L hN hfix hrank hQt hWt hCt
  obtain ⟨u, Q, Cs, A, hu1, hblock, hρC, hρA⟩ :=
    FixedPoints.Helpers.N4NormalSplit.split_by_modulus (blockA2 L) lam hchar hdet hbig
  -- the analytic chart with explicit inverse (card 72d2)
  obtain ⟨-, hloc⟩ := FixedPoints.GC4.angular_coordinates_rank_two v₀ hN.1 hrank
  obtain ⟨e, hw₀s, hsrc, heq, hanC, hanInv, -⟩ := hloc σ w₀ hw0 hwpi he hchart
  -- the fixed point in coordinates
  have hv₀dom : v₀ ∈ coordDomain := FixedPoints.Helpers.N4Coord.legal_coord v₀ hN
  have hdomOpen : IsOpen coordDomain :=
    (FixedPoints.GC4.spectra_at_fixed_points (corrOfVec v₀) v₀).1
  have hFv : coordMap v₀ = v₀ := FixedPoints.Helpers.N4Angular.corrOfVec_injective
    (by rw [FixedPoints.Helpers.N4Iterate.coordMap_corr v₀ hN, hfix])
  have hew : e w₀ = v₀ := (heq hw₀s).trans hchart
  have hv₀t : v₀ ∈ e.target := hew ▸ e.map_source hw₀s
  have hsymm : e.symm v₀ = w₀ := by rw [← hew]; exact e.left_inv hw₀s
  -- the data of the normal form
  set C : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) :=
    (Cs.comp (ContinuousLinearMap.fst ℝ _ _)).prod 0 with hCdef
  have hCv : ∀ v, C v = (Cs v.1, 0) := fun v => rfl
  set Λ := normLin L Q with hΛ
  set Ψ := normInv L Q with hΨ
  set φ : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) → (Fin 6 → ℝ) :=
    fun p => w₀ + Λ p with hφ
  set G : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) →
      ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ) :=
    fun p => Ψ (e.symm (coordMap (angChart σ (φ p))) - w₀) with hG
  have hφ0 : φ 0 = w₀ := by simp [hφ]
  have hφc : Continuous φ := continuous_const.add Λ.continuous
  -- a ball on which every composition is defined
  have hnhds : {p | φ p ∈ e.source ∧ angChart σ (φ p) ∈ coordDomain ∧
      coordMap (angChart σ (φ p)) ∈ e.target} ∈ 𝓝 (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) ×
        (Fin u → ℝ)) := by
    have h1 : ∀ᶠ p in 𝓝 (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)),
        φ p ∈ e.source :=
      hφc.continuousAt.preimage_mem_nhds (by rw [hφ0]; exact e.open_source.mem_nhds hw₀s)
    have hA : ContinuousAt (fun p => angChart σ (φ p))
        (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :=
      ContinuousAt.comp_of_eq (hanC w₀ hw₀s).continuousAt hφc.continuousAt hφ0
    have hA0 : angChart σ (φ 0) = v₀ := by rw [hφ0, hchart]
    have h2 : ∀ᶠ p in 𝓝 (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)),
        angChart σ (φ p) ∈ coordDomain :=
      hA.preimage_mem_nhds (by rw [hA0]; exact hdomOpen.mem_nhds hv₀dom)
    have hB : ContinuousAt (fun p => coordMap (angChart σ (φ p)))
        (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) :=
      ContinuousAt.comp_of_eq
        (FixedPoints.Helpers.N4Iterate.coordMap_analytic v₀ hv₀dom).continuousAt hA hA0
    have h3 : ∀ᶠ p in 𝓝 (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)),
        coordMap (angChart σ (φ p)) ∈ e.target :=
      hB.preimage_mem_nhds (by rw [hA0, hFv]; exact e.open_target.mem_nhds hv₀t)
    filter_upwards [h1, h2, h3] with p a b c using ⟨a, b, c⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  -- `D(chart⁻¹)(v₀) ∘ Dc = id`
  set D' := fderiv ℝ e.symm v₀ with hD'
  have hD'd : HasFDerivAt e.symm D' v₀ := (hanInv v₀ hv₀t).differentiableAt.hasFDerivAt
  have hid : D'.comp Dc = ContinuousLinearMap.id ℝ (Fin 6 → ℝ) := by
    have h1 : HasFDerivAt (fun w => e.symm (angChart σ w)) (D'.comp Dc) w₀ := by
      have h := hD'd
      rw [← hchart] at h
      exact h.comp w₀ hDc
    have h2 : (fun w => e.symm (angChart σ w)) =ᶠ[𝓝 w₀] id := by
      filter_upwards [e.open_source.mem_nhds hw₀s] with w hw
      rw [← heq hw]
      exact e.left_inv hw
    exact h1.unique ((hasFDerivAt_id w₀).congr_of_eventuallyEq h2)
  -- the derivative of `G` at `0`
  have hGd : HasFDerivAt G (Ψ.comp (D'.comp ((Dc.comp L).comp Λ))) 0 := by
    have hφd : HasFDerivAt φ Λ 0 := Λ.hasFDerivAt.const_add w₀
    have hF : HasFDerivAt (fun w => coordMap (angChart σ w)) (Dc.comp L) (φ 0) := by
      rw [hφ0]; exact hDF
    have hsy : HasFDerivAt e.symm D' (coordMap (angChart σ (φ 0))) := by
      rw [hφ0, hchart, hFv]; exact hD'd
    exact Ψ.hasFDerivAt.comp 0 ((hsy.comp 0 (hF.comp 0 hφd)).sub_const w₀)
  have hDG : ∀ p, (Ψ.comp (D'.comp ((Dc.comp L).comp Λ))) p = ((Cs p.1.1, 0), A p.2) := by
    intro p
    have hz : ∀ z, D' (Dc z) = z := fun z => by
      simpa using congrArg (fun T : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) => T z) hid
    simp only [ContinuousLinearMap.comp_apply, hz]
    exact normInv_L_normLin L Q hL1 hdet Cs A hblock p
  have hG0 : G 0 = 0 := by
    simp only [hG, hφ0, hchart, hFv, hsymm, sub_self, map_zero]
  -- smoothness of `G` on the ball
  have hGsmooth : ∀ p ∈ Metric.ball (0 : ((Fin (3 - u) → ℝ) × (Fin 3 → ℝ)) × (Fin u → ℝ)) r,
      ContDiffAt ℝ ∞ G p := by
    intro p hp
    obtain ⟨hs, hd, ht⟩ := hball hp
    have hφs : ContDiffAt ℝ ∞ φ p := (contDiff_const.add Λ.contDiff).contDiffAt
    have hac : ContDiffAt ℝ ∞ (angChart σ) (φ p) := (hanC _ hs).contDiffAt
    have hcm : ContDiffAt ℝ ∞ coordMap (angChart σ (φ p)) :=
      (FixedPoints.Helpers.N4Iterate.coordMap_analytic _ hd).contDiffAt
    have hes : ContDiffAt ℝ ∞ e.symm (coordMap (angChart σ (φ p))) := (hanInv _ ht).contDiffAt
    exact Ψ.contDiff.contDiffAt.comp p
      ((hes.comp p (hcm.comp p (hac.comp p hφs))).sub contDiffAt_const)
  refine ⟨u, Q, C, A, fun p => (G p).1 - C p.1, fun p => (G p).2 - A p.2, r,
    hu1, hdet, ⟨Cs, hblock, hCv⟩, hρC C hCv, hρA, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ((hGsmooth p hp).fst.sub (C.contDiff.comp contDiff_fst).contDiffAt).contDiffWithinAt
  · intro p hp
    exact ((hGsmooth p hp).snd.sub
      ((A : (Fin u → ℝ) →L[ℝ] (Fin u → ℝ)).contDiff.comp contDiff_snd).contDiffAt).contDiffWithinAt
  · simp [hG0]
  · simp [hG0]
  · have h := ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp 0 hGd).sub
      (C.comp (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp [hDG, hCv]
  · have h := ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp 0 hGd).sub
      ((A : (Fin u → ℝ) →L[ℝ] (Fin u → ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp [hDG]
  · intro p hp q hq hpq
    have hp' := (hball hp).1
    have hq' := (hball hq).1
    change angChart σ (normalParam w₀ L Q p) = angChart σ (normalParam w₀ L Q q) at hpq
    rw [normalParam_eq, normalParam_eq] at hpq
    rw [← heq hp', ← heq hq'] at hpq
    have hφe := e.injOn hp' hq' hpq
    have hΛe : Λ p = Λ q := add_left_cancel hφe
    rw [← normInv_normLin L Q p, ← normInv_normLin L Q q]
    exact congrArg Ψ hΛe
  · intro p hp
    obtain ⟨hs, hd, ht⟩ := hball hp
    refine ⟨?_, ?_, ?_⟩
    · rw [normalParam_eq]; exact hsrc hs
    · change angChart σ (normalParam w₀ L Q p) ∈ coordDomain
      rw [normalParam_eq]; exact hd
    · simp only [add_sub_cancel, Prod.mk.eta]
      change coordMap (angChart σ (normalParam w₀ L Q p)) =
        angChart σ (normalParam w₀ L Q (G p))
      rw [normalParam_eq, normalParam_eq]
      have hy : e.symm (coordMap (angChart σ (φ p))) ∈ e.source := e.map_target ht
      have hΛG : w₀ + Λ (G p) = e.symm (coordMap (angChart σ (φ p))) := by
        simp only [hG, hΛ, hΨ, normLin_normInv, add_sub_cancel]
      rw [hΛG, ← heq hy, e.right_inv ht]

end FixedPoints.Proofs.GC4.normal_form_rank_two
