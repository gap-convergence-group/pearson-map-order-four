import Mathlib
import FixedPoints.Defs
import FixedPoints.SemialgDim
import FixedPoints.Cards.CorankTwo.R_fixed
import FixedPoints.Cards.CorankTwo.exists_of_fixed

open Matrix
open FixedPoints.SemialgDim

namespace FixedPoints.Helpers.Dim

open scoped BigOperators Topology
open Set Filter
open FixedPoints.SemialgDim

namespace AuxBasic
lemma coordProj_isOpenMap {ι : Type*} [Fintype ι] {d : ℕ} (e : Fin d ↪ ι) :
    IsOpenMap (coordProj e) := by
  let L : (ι → ℝ) →L[ℝ] (Fin d → ℝ) := Pi.compRightL ℝ (fun _ : ι => ℝ) e
  exact L.isOpenMap e.injective.surjective_comp_right


noncomputable def lowerMoment (n : ℕ) (x : Fin n → ℝ) : Fin 3 → ℝ :=
  fun k => ∑ i, x i ^ (k.val + 1)

noncomputable def lowerDeriv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    ∑ i : Fin 3, ((k.val + 1) • x i ^ k.val) • ContinuousLinearMap.proj i

lemma lowerMoment_strict (x : Fin 3 → ℝ) :
    HasStrictFDerivAt (lowerMoment 3) (lowerDeriv x) x := by
  apply hasStrictFDerivAt_pi.mpr
  intro k
  unfold lowerMoment
  apply HasStrictFDerivAt.fun_sum
  intro i hi
  simpa using (hasStrictFDerivAt_apply (𝕜 := ℝ) i x).pow (k.val + 1)

lemma lowerDeriv_surj (t : ℝ) (ht : t ≠ 0) :
    (lowerDeriv ![t, -t, 0]).range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨![((y 2 / (3*t^2)) + y 1 / (2*t))/2,
    ((y 2 / (3*t^2)) - y 1 / (2*t))/2,
    y 0 - y 2 / (3*t^2)], ?_⟩
  ext k
  fin_cases k <;>
    simp [lowerDeriv, Fin.sum_univ_succ, nsmul_eq_mul] <;>
    field_simp <;> ring

noncomputable def lowerBase : Fin 3 → ℝ :=
  ![Real.sqrt (1/2), -Real.sqrt (1/2), 0]

lemma lowerMoment_base (t : ℝ) :
    lowerMoment 3 ![t,-t,0] = ![0, 2*t^2, 0] := by
  ext k
  fin_cases k <;> simp [lowerMoment, Fin.sum_univ_succ] <;> ring

lemma lowerBase_value : lowerMoment 3 lowerBase = ![0, 1, 0] := by
  rw [lowerBase, lowerMoment_base, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

lemma lowerMoment_range_nhds : Set.range (lowerMoment 3) ∈ 𝓝 (![0,1,0] : Fin 3 → ℝ) := by
  have hsurj := lowerDeriv_surj (Real.sqrt (1/2)) (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
  have hm := (lowerMoment_strict lowerBase).map_nhds_eq_of_surj hsurj
  rw [lowerBase_value] at hm
  rw [← hm]
  exact Filter.mem_map.mpr (by simp)

lemma lowerMoment_continuous (n : ℕ) : Continuous (lowerMoment n) := by
  unfold lowerMoment
  fun_prop

lemma lowerMoment_zero (n : ℕ) : lowerMoment n 0 = 0 := by
  ext k
  simp [lowerMoment]

lemma lowerMoment_append (n : ℕ) (x : Fin 3 → ℝ) (z : Fin n → ℝ) :
    lowerMoment (3+n) (Fin.append x z) = lowerMoment 3 x + lowerMoment n z := by
  ext k
  simp [lowerMoment, Fin.sum_univ_add]

lemma lower_projection_aux (n : ℕ) :
    (paramSet (3+n)).Nonempty ∧
      (interior (coordProj (Fin.natAddEmb 3) '' paramSet (3+n))).Nonempty := by
  let R : (Fin n → ℝ) → (Fin 3 → ℝ) := fun z => ![0,1,0] - lowerMoment n z
  have hR : Continuous R := continuous_const.sub (lowerMoment_continuous n)
  have hR0 : R 0 = ![0,1,0] := by simp [R, lowerMoment_zero]
  have hnhds : R ⁻¹' Set.range (lowerMoment 3) ∈ 𝓝 (0 : Fin n → ℝ) := by
    apply hR.continuousAt.preimage_mem_nhds
    rw [hR0]
    exact lowerMoment_range_nhds
  have hsub : R ⁻¹' Set.range (lowerMoment 3) ⊆
      coordProj (Fin.natAddEmb 3) '' paramSet (3+n) := by
    intro z hz
    obtain ⟨x, hx⟩ := hz
    refine ⟨Fin.append x z, ?_, ?_⟩
    · have hm : lowerMoment (3+n) (Fin.append x z) = ![0,1,0] := by
        rw [lowerMoment_append, hx]
        dsimp [R]
        abel
      have hm0 := congrFun hm 0
      have hm1 := congrFun hm 1
      have hm2 := congrFun hm 2
      exact ⟨by simpa [lowerMoment] using hm0,
        by simpa [lowerMoment] using hm1,
        by simpa [lowerMoment] using hm2⟩
    · ext k
      change Fin.append x z (Fin.natAdd 3 k) = z k
      exact Fin.append_right x z k
  have hi : (0 : Fin n → ℝ) ∈
      interior (coordProj (Fin.natAddEmb 3) '' paramSet (3+n)) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsub)
  obtain ⟨v,hv,hproj⟩ := interior_subset hi
  exact ⟨⟨v,hv⟩, ⟨0,hi⟩⟩

lemma param_projection_lower (p : ℕ) (hp : 3 ≤ p) :
    (paramSet p).Nonempty ∧ ∃ e : Fin (p-3) ↪ Fin p,
      (interior (coordProj e '' paramSet p)).Nonempty := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h := lower_projection_aux n
  refine ⟨h.1, ?_⟩
  have hn : 3 + n - 3 = n := by omega
  rw [hn]
  exact (show ∃ e : Fin n ↪ Fin (3+n),
    (interior (coordProj e '' paramSet (3+n))).Nonempty from ⟨Fin.natAddEmb 3,h.2⟩)


lemma upper_sum_split {p : ℕ} (hp : 3 ≤ p) (e : Fin (p - 2) ↪ Fin p) :
    ∃ a b : Fin p, a ≠ b ∧ ∀ f : Fin p → ℝ,
      ∑ i, f i = (∑ k, f (e k)) + f a + f b := by
  classical
  let s := Finset.univ.map e
  have hc : sᶜ.card = 2 := by
    simp only [s, Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ]
    omega
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hc
  refine ⟨a, b, hab, fun f => ?_⟩
  have h := Finset.sum_add_sum_compl s f
  rw [hs, Finset.sum_pair hab] at h
  simpa [s, add_assoc] using h.symm

noncomputable def upperPhi {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  -(∑ i, y i ^ 3) - (-(∑ i, y i)) ^ 3 +
    (3 / 2 : ℝ) * (-(∑ i, y i)) * ((-(∑ i, y i)) ^ 2 - (1 - ∑ i, y i ^ 2))

lemma upperPhi_projection {p : ℕ} (hp : 3 ≤ p) (e : Fin (p - 2) ↪ Fin p)
    {y : Fin (p - 2) → ℝ} (hy : y ∈ coordProj e '' paramSet p) : upperPhi y = 0 := by
  classical
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨a, b, hab, hsum⟩ := upper_sum_split hp e
  rcases hv with ⟨hv1, hv2, hv3⟩
  have h1 := hsum v
  have h2 := hsum (fun i => v i ^ 2)
  have h3 := hsum (fun i => v i ^ 3)
  rw [hv1] at h1
  rw [hv2] at h2
  rw [hv3] at h3
  simp only [upperPhi, coordProj]
  have hs : -(∑ k, v (e k)) = v a + v b := by linarith
  have hq : 1 - ∑ k, v (e k) ^ 2 = v a ^ 2 + v b ^ 2 := by linarith
  have hc : -(∑ k, v (e k) ^ 3) = v a ^ 3 + v b ^ 3 := by linarith
  rw [hs, hq, hc]
  ring

lemma upper_sum_update_pow {m : ℕ} (y : Fin m → ℝ) (i : Fin m) (t : ℝ) (n : ℕ) :
    ∑ k, (Function.update y i t k) ^ n =
      t ^ n + ∑ k ∈ Finset.univ.erase i, y k ^ n := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

noncomputable def upperLinePoly (A B C : ℝ) : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X;
  -(X ^ 3 + Polynomial.C C) - (-(X + Polynomial.C A)) ^ 3 +
    Polynomial.C (3 / 2) * (-(X + Polynomial.C A)) *
      ((-(X + Polynomial.C A)) ^ 2 - (1 - (X ^ 2 + Polynomial.C B)))

lemma upperLinePoly_nonzero (A B C : ℝ) : upperLinePoly A B C ≠ 0 := by
  intro h
  have hc := congrArg (fun P : Polynomial ℝ => P.coeff 3) h
  unfold upperLinePoly at hc
  ring_nf at hc
  simp only [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_mul_ofNat, Polynomial.coeff_mul_C,
    Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  norm_num at hc

lemma upperPhi_empty_interior {m : ℕ} (hm : 0 < m) :
    interior {y : Fin m → ℝ | upperPhi y = 0} = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  let i : Fin m := ⟨0, hm⟩
  let A := ∑ k ∈ Finset.univ.erase i, y k
  let B := ∑ k ∈ Finset.univ.erase i, y k ^ 2
  let C := ∑ k ∈ Finset.univ.erase i, y k ^ 3
  let P := upperLinePoly A B C
  have heval (t : ℝ) : P.eval t = upperPhi (Function.update y i t) := by
    simp only [P, upperLinePoly, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, upperPhi]
    rw [upper_sum_update_pow y i t 3, upper_sum_update_pow y i t 2]
    have hsum := upper_sum_update_pow y i t 1
    simp only [pow_one] at hsum
    rw [hsum]
  have hcont : Continuous (fun t : ℝ => Function.update y i t) :=
    continuous_const.update i continuous_id
  have hnhds : {t : ℝ | P.IsRoot t} ∈ 𝓝 (y i) := by
    have hy' : {y : Fin m → ℝ | upperPhi y = 0} ∈ 𝓝 (Function.update y i (y i)) := by
      simpa only [Function.update_eq_self] using mem_interior_iff_mem_nhds.mp hy
    have hpre := hcont.continuousAt.preimage_mem_nhds hy'
    simpa only [Set.preimage_ofPred_eq, Polynomial.IsRoot, heval] using hpre
  have hz : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (infinite_of_mem_nhds (y i) hnhds)
  exact upperLinePoly_nonzero A B C hz

lemma param_projection_upper (p : ℕ) (hp : 3 ≤ p) (e : Fin (p - 2) ↪ Fin p) :
    interior (coordProj e '' paramSet p) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hsub : coordProj e '' paramSet p ⊆ {y | upperPhi y = 0} :=
    fun _ hy => upperPhi_projection hp e hy
  have hh := interior_mono hsub hy
  rw [upperPhi_empty_interior (by omega)] at hh
  exact hh

end AuxBasic

open AuxBasic


/-- A `d`-coordinate projection with nonempty interior gives `d ≤ coordDim S`. -/
theorem le_coordDim {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) {d : ℕ} (e : Fin d ↪ ι)
    (h : (interior (coordProj e '' S)).Nonempty) : d ≤ coordDim S := by
  unfold coordDim
  apply le_csSup _ (show d ∈ {n | ∃ f : Fin n ↪ ι, (interior (coordProj f '' S)).Nonempty} from ⟨e, h⟩)
  refine ⟨Fintype.card ι, ?_⟩
  rintro n ⟨f, _⟩
  simpa using Fintype.card_le_of_embedding f

/-- If every `(d+1)`-coordinate projection has empty interior then `coordDim S ≤ d`. -/
theorem coordDim_le {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) (d : ℕ)
    (h : ∀ e : Fin (d + 1) ↪ ι, interior (coordProj e '' S) = ∅) : coordDim S ≤ d := by
  apply csSup_le'
  rintro n ⟨e, he⟩
  by_contra hn
  have hdn : d + 1 ≤ n := by omega
  let f : Fin (d + 1) ↪ Fin n := ⟨Fin.castLE hdn, Fin.castLE_injective hdn⟩
  have hopen := coordProj_isOpenMap f (interior (coordProj e '' S)) isOpen_interior
  have hsub : coordProj f '' interior (coordProj e '' S) ⊆
      interior (coordProj (f.trans e) '' S) := by
    apply interior_maximal _ hopen
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    exact ⟨x, hx, rfl⟩
  have hne := (he.image (coordProj f)).mono hsub
  rw [h] at hne
  exact Set.not_nonempty_empty hne

/-- The parameter set `{𝟙ᵀv = 0, vᵀv = 1, ∑ vᵢ³ = 0}` has coordinate dimension exactly `p - 3`. -/
theorem paramSet_dim (p : ℕ) (hp : 3 ≤ p) :
    (paramSet p).Nonempty ∧ coordDim (paramSet p) = p - 3 := by
  obtain ⟨hne, e, he⟩ := param_projection_lower p hp
  refine ⟨hne, le_antisymm ?_ (le_coordDim (paramSet p) e he)⟩
  apply coordDim_le
  have hn : p - 3 + 1 = p - 2 := by omega
  rw [hn]
  exact param_projection_upper p hp

end FixedPoints.Helpers.Dim
