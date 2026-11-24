import FixedPoints.Defs
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.finite_sets_cluster_points
import FixedPoints.Cards.GC4.neighborhood_s_captures_legal_orbits
import FixedPoints.Cards.GC4.f_takes_values_k4
import FixedPoints.Cards.CFP.forward_invariance_natural_domain
open Matrix Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.boundary_principle

open Filter

lemma cluster_iff (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) :
    L ∈ clusterSet R ↔ MapClusterPt L atTop R := by
  exact Set.mem_iInter.trans mapClusterPt_atTop_iff_forall_mem_closure.symm

lemma sign_cluster_converges (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : S ∈ SignFixed) (hcl : S ∈ clusterSet R) :
    Tendsto R atTop (nhds S) := by
  obtain ⟨U, hU, hcapture⟩ :=
    FixedPoints.GC4.neighborhood_s_captures_legal_orbits S hS
  exact hcapture R hR ((cluster_iff R S).mp hcl |>.frequently hU |>.exists)

lemma cluster_closed (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) :
    IsClosed (clusterSet R) := by
  exact isClosed_iInter fun _ => isClosed_closure

lemma compact_expanding_subsingleton (S : Set ℝ) (hS : IsCompact S)
    (f : ℝ → ℝ) (hf : Set.MapsTo f S S)
    (hexp : ∀ x ∈ S, ∀ y ∈ S, x < y → y - x < f y - f x) :
    S.Subsingleton := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
    have hab : a = b := by
      by_contra h
      have hlt : a < b := lt_of_le_of_ne (hmin hb) h
      have he := hexp a ha b hb hlt
      have hfa := hmin (hf ha)
      have hfb := hmax (hf hb)
      dsimp at hfa hfb
      linarith
    intro x hx y hy
    have hx₁ := hmin hx
    have hx₂ := hmax hx
    have hy₁ := hmin hy
    have hy₂ := hmax hy
    dsimp at hx₁ hx₂ hy₁ hy₂
    linarith
  · exact Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.subsingleton_empty


noncomputable def rad (t : ℝ) := Real.sqrt (1 + t ^ 2)
noncomputable def tfun (A g k t : ℝ) := (A * (t * rad t) - g * (1 + 2*t^2)) / k

lemma rad_ge_one (t : ℝ) : 1 ≤ rad t := by
  simpa [rad] using (Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t^2 by nlinarith [sq_nonneg t]))

lemma rad_deriv (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  have ht : 0 < 1+t^2 := by positivity
  change HasDerivAt (fun y : ℝ => Real.sqrt (1+y^2)) (t / rad t) t
  convert (((hasDerivAt_id t).pow 2).const_add 1).sqrt ht.ne' using 1 <;>
    norm_num [rad, Pi.pow_apply]
  ring

lemma tfun_deriv (A g k t : ℝ) :
    HasDerivAt (tfun A g k)
      ((A * (rad t + t*(t/rad t)) - g*(4*t)) / k) t := by
  change HasDerivAt (fun t => (A * (t * rad t) - g * (1 + 2*t^2)) / k) _ t
  convert ((((hasDerivAt_id t).mul (rad_deriv t)).const_mul A).sub
    ((((hasDerivAt_id t).pow 2).const_mul 2).const_add 1 |>.const_mul g)).div_const k using 1 <;> norm_num [Pi.pow_apply]
  ring

lemma tfun_expands (A g k : ℝ) (hk : 0 < k) (hg : k < A - 2*|g|)
    (x y : ℝ) (hxy : x < y) : y-x < tfun A g k y - tfun A g k x := by
  have hmono : StrictMono (fun t => tfun A g k t - t) := by
    apply strictMono_of_deriv_pos
    intro t
    have hd : HasDerivAt (fun t => tfun A g k t - t)
        (((A * (rad t + t*(t/rad t)) - g*(4*t)) / k) - 1) t :=
      (tfun_deriv A g k t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    have hs := rad_ge_one t
    have hs0 : 0 < rad t := by linarith
    have hss : (rad t)^2 = 1+t^2 := Real.sq_sqrt (by positivity)
    let v := rad t + t * (t / rad t)
    have hv : v * rad t = 1+2*t^2 := by
      dsimp [v]
      field_simp
      nlinarith [hss]
    have hv1 : 1 ≤ v := by
      have ht := sq_nonneg t
      have hsq := sq_nonneg (rad t - 1)
      nlinarith
    have hv2 : |2*t| ≤ v := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      have habs := sq_abs t
      have hsq := sq_nonneg (rad t - |t|)
      have hnonneg := abs_nonneg t
      nlinarith
    have hbound : g*(4*t) ≤ 2*|g| *v := by
      calc
        g*(4*t) = 2*(g*(2*t)) := by ring
        _ ≤ 2*|g*(2*t)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
        _ = 2*|g| *|2*t| := by rw [abs_mul]; ring
        _ ≤ 2*|g| *v := mul_le_mul_of_nonneg_left hv2 (by positivity)
    have hgap : 0 < A-2*|g| := hk.trans hg
    have hlarge := mul_le_mul_of_nonneg_left hv1 hgap.le
    have hresult : k < A*v-g*(4*t) := by nlinarith
    apply sub_pos.mpr
    exact (lt_div_iff₀ hk).mpr (by simpa [v] using hresult)
  have h := hmono hxy
  linarith


noncomputable def sg (s : Fin 2) : ℝ := if s = 0 then 1 else -1
noncomputable def num (g : Fin 4 → Fin 2) (a : Fin 2) : ℝ := ∑ i, if g i = a then 1 else 0
noncomputable def mass (g s : Fin 4 → Fin 2) (a : Fin 2) : ℝ := ∑ i, if g i = a then sg (s i) else 0
noncomputable def ca (g s : Fin 4 → Fin 2) : ℝ := num g 0 - (mass g s 0)^2 / 4
noncomputable def cb (g s : Fin 4 → Fin 2) : ℝ := num g 1 - (mass g s 1)^2 / 4
noncomputable def cg (g s : Fin 4 → Fin 2) : ℝ := mass g s 0 * mass g s 1 / 4
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma coeff_gap : ∀ (g s : Fin 4 → Fin 2),
    0 ≤ ca g s * cb g s - (cg g s)^2 ∧
    (0 < ca g s * cb g s - (cg g s)^2 →
    ca g s * cb g s - (cg g s)^2 ≤ 4 ∧ 2 < ca g s + cb g s - 3*|cg g s|) := by
  intro g s
  simp only [ca, cb, cg, num, mass, Fin.sum_univ_four, sg]
  generalize g 0 = a₀, g 1 = a₁, g 2 = a₂, g 3 = a₃,
    s 0 = b₀, s 1 = b₁, s 2 = b₂, s 3 = b₃
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
    fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> norm_num

lemma cluster_ne_ones (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ clusterSet R) : L ≠ onesMat 4 := by
  let E : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {M | ∃ i j : Fin 4, i < j ∧ M i j ≤ 3/4}
  have hE : IsClosed E := by
    dsimp [E]
    simp only [Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    by_cases h : i < j
    · simpa only [h, true_and] using
        (isClosed_le (show Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) by fun_prop)
          continuous_const : IsClosed {M : Matrix (Fin 4) (Fin 4) ℝ | M i j ≤ 3/4})
    · simp [h]
  have hLE : L ∈ E := by
    apply (closure_minimal (t := E) ?_ hE) (Set.mem_iInter.mp hL 1)
    rintro _ ⟨n, hn, rfl⟩
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [hR.2]
      exact (FixedPoints.GC4.f_takes_values_k4 (R n) (hR.1 n)).2
  obtain ⟨i, j, _, hij⟩ := hLE
  intro h
  rw [h] at hij
  norm_num [onesMat] at hij

lemma pearson_continuous (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : NaturalDomain A) : ContinuousAt pearson A := by
  have hpos : ∀ i, rowLen A i ≠ 0 := fun i =>
    ne_of_gt (FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) A hA i)
  have hc : ∀ i, Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => rowLen B i) := by
    intro i
    unfold rowLen rowLenSq
    fun_prop
  have hdiag : ContinuousAt
      (fun B : Matrix (Fin 4) (Fin 4) ℝ => diagonal (fun i => (rowLen B i)⁻¹)) A := by
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
      by_cases hij : i = j
      · subst j
        simpa only [diagonal_apply_eq, ContinuousAt] using
          (hc i).continuousAt.tendsto.inv₀ (hpos i)
      · simpa only [diagonal_apply_ne _ hij] using
          (continuousAt_const : ContinuousAt (fun _ : Matrix (Fin 4) (Fin 4) ℝ => (0 : ℝ)) A)
  exact (hdiag.mul (by fun_prop)).mul hdiag

lemma cluster_forward (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ clusterSet R) (hdom : NaturalDomain L) :
    pearson L ∈ clusterSet R := by
  have h := (cluster_iff R L).mp hL |>.continuousAt_comp (pearson_continuous L hdom)
  have hshift : MapClusterPt (pearson L) atTop (R ∘ (fun n : ℕ => n+1)) := by
    simpa only [Function.comp_def, ← hR.2] using h
  apply (cluster_iff R (pearson L)).mpr
  exact MapClusterPt.of_comp (tendsto_add_atTop_nat 1) hshift


noncomputable def liftMat (g s : Fin 4 → Fin 2) (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => sg (s i) * sg (s j) * if g i = g j then 1 else c

lemma sg_sign (s : Fin 2) : sg s = -1 ∨ sg s = 1 := by
  fin_cases s <;> norm_num [sg]

lemma sg_square (s : Fin 2) : sg s * sg s = 1 := by
  fin_cases s <;> norm_num [sg]
attribute [local simp] sg_square
lemma sign_mem_of_rep (R : Matrix (Fin 4) (Fin 4) ℝ) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = -1 ∨ s i = 1) (heq : R = vecMulVec s s)
    (hne : R ≠ onesMat 4) : R ∈ SignFixed := by
  refine ⟨s, hs, ?_, ?_, heq⟩
  · intro h
    apply hne
    rw [heq, h]
    ext i j
    simp [vecMulVec, ones, onesMat]
  · intro h
    apply hne
    rw [heq, h]
    ext i j
    simp [vecMulVec, ones, onesMat]

lemma lift_endpoint_sign (g s : Fin 4 → Fin 2) (c : ℝ)
    (hc : c = -1 ∨ c = 1) (hne : liftMat g s c ≠ onesMat 4) :
    liftMat g s c ∈ SignFixed := by
  let v : Fin 4 → ℝ := fun i => sg (s i) * if g i = 0 then 1 else c
  apply sign_mem_of_rep _ v ?_ ?_ hne
  · intro i
    rcases sg_sign (s i) with hi | hi <;> rcases hc with h | h <;>
      by_cases hg : g i = 0 <;> simp [v, hi, h, hg]
  · ext i j
    simp only [vecMulVec_apply, liftMat, v]
    generalize g i = a, g j = b
    fin_cases a <;> fin_cases b <;> rcases hc with h | h <;> simp [h]

lemma unit_same_line (L : Submodule ℝ (Fin 2 → ℝ)) (hL : IsPlanarLine L)
    (x y : Fin 2 → ℝ) (hx : x ∈ L) (hy : y ∈ L)
    (hxunit : x ⬝ᵥ x = 1) (hyunit : y ⬝ᵥ y = 1) :
    ∃ s : Fin 2, y = sg s • x := by
  have hxne : x ≠ 0 := by intro h; simp [h] at hxunit
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hL hx hxne
  rw [hspan, Submodule.mem_span_singleton] at hy
  obtain ⟨a, ha⟩ := hy
  have hasq : a ^ 2 = 1 := by
    rw [← ha, smul_dotProduct, dotProduct_smul, hxunit] at hyunit
    simp only [smul_eq_mul, mul_one] at hyunit
    nlinarith
  rcases sq_eq_one_iff.mp hasq with h | h
  · exact ⟨0, by simpa [sg, h] using ha.symm⟩
  · exact ⟨1, by simpa [sg, h] using ha.symm⟩

lemma gram_dot (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors R Y) :
    (∀ i, Y i ⬝ᵥ Y i = 1) ∧ ∀ i j, R i j = Y i ⬝ᵥ Y j := by
  constructor
  · intro i
    simpa [dotProduct, pow_two] using hY.2 i
  · intro i j
    rw [hY.1]
    rfl

lemma one_line_sign (R : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors R Y) (L : Submodule ℝ (Fin 2 → ℝ))
    (hL : IsPlanarLine L) (hall : ∀ i, Y i ∈ L) (hne : R ≠ onesMat 4) :
    R ∈ SignFixed := by
  obtain ⟨hunit, hdot⟩ := gram_dot R Y hY
  choose s hs using fun i => unit_same_line L hL (Y 0) (Y i)
    (hall 0) (hall i) (hunit 0) (hunit i)
  apply sign_mem_of_rep R (fun i => sg (s i)) (fun i => sg_sign (s i)) ?_ hne
  ext i j
  rw [hdot, hs i, hs j, smul_dotProduct, dotProduct_smul, hunit]
  simp [vecMulVec_apply]

lemma two_line_encoding (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors R Y)
    (L₁ L₂ : Submodule ℝ (Fin 2 → ℝ))
    (hL₁ : IsPlanarLine L₁) (hL₂ : IsPlanarLine L₂)
    (hall : ∀ i, Y i ∈ L₁ ∨ Y i ∈ L₂)
    (hne : R ≠ onesMat 4) (hns : R ∉ SignFixed) :
    ∃ (g s : Fin 4 → Fin 2) (c : ℝ),
      Function.Surjective g ∧ -1 < c ∧ c < 1 ∧ R = liftMat g s c := by
  classical
  have hnot₁ : ¬ ∀ i, Y i ∈ L₁ := fun h => hns (one_line_sign R Y hY L₁ hL₁ h hne)
  have hnot₂ : ¬ ∀ i, Y i ∈ L₂ := fun h => hns (one_line_sign R Y hY L₂ hL₂ h hne)
  obtain ⟨b, hb⟩ := not_forall.mp hnot₁
  obtain ⟨a, ha⟩ := not_forall.mp hnot₂
  have ha₁ : Y a ∈ L₁ := (hall a).resolve_right ha
  have hb₂ : Y b ∈ L₂ := (hall b).resolve_left hb
  obtain ⟨hunit, hdot⟩ := gram_dot R Y hY
  let g : Fin 4 → Fin 2 := fun i => if Y i ∈ L₁ then 0 else 1
  have hsign : ∀ i, ∃ s : Fin 2, Y i = sg s • (if g i = 0 then Y a else Y b) := by
    intro i
    by_cases hi : Y i ∈ L₁
    · simpa [g, hi] using unit_same_line L₁ hL₁ (Y a) (Y i) ha₁ hi (hunit a) (hunit i)
    · simpa [g, hi] using unit_same_line L₂ hL₂ (Y b) (Y i) hb₂
        ((hall i).resolve_left hi) (hunit b) (hunit i)
  choose s hs using hsign
  let c := Y a ⬝ᵥ Y b
  have heq : R = liftMat g s c := by
    ext i j
    rw [hdot, hs i, hs j, smul_dotProduct, dotProduct_smul]
    dsimp [liftMat]
    generalize g i = u, g j = v
    fin_cases u <;> fin_cases v <;> simp [hunit, c, dotProduct_comm, mul_assoc]
  have hbound : c^2 ≤ 1 := by
    have hu := hunit a
    have hv := hunit b
    dsimp [c]
    simp only [dotProduct, Fin.sum_univ_two] at *
    nlinarith [sq_nonneg (Y a 0 * Y b 1 - Y a 1 * Y b 0)]
  have hends : c ≠ -1 ∧ c ≠ 1 := by
    constructor <;> intro h <;> apply hns <;> rw [heq]
    · exact lift_endpoint_sign g s c (Or.inl h) (heq ▸ hne)
    · exact lift_endpoint_sign g s c (Or.inr h) (heq ▸ hne)
  refine ⟨g, s, c, ?_, ?_, ?_, heq⟩
  · intro j
    fin_cases j
    · exact ⟨a, by simp [g, ha₁]⟩
    · exact ⟨b, by simp [g, hb]⟩
  · exact lt_of_le_of_ne (by nlinarith) hends.1.symm
  · exact lt_of_le_of_ne (by nlinarith) hends.2


noncomputable def liftRows (g s : Fin 4 → Fin 2) : Matrix (Fin 4) (Fin 2) ℝ :=
  fun i a => if g i = a then sg (s i) else 0

lemma lift_product (g s : Fin 4 → Fin 2) (C : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 4) :
    (liftRows g s * C * (liftRows g s)ᵀ) i j = sg (s i) * sg (s j) * C (g i) (g j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftRows]
  simp [mul_ite, mul_comm, mul_assoc]

lemma lift_factor (g s : Fin 4 → Fin 2) (c : ℝ) :
    liftMat g s c = liftRows g s * !![1,c;c,1] * (liftRows g s)ᵀ := by
  ext i j
  rw [lift_product]
  dsimp [liftMat]
  generalize g i = a, g j = b
  fin_cases a <;> fin_cases b <;> simp

lemma lift_gram (g s : Fin 4 → Fin 2) (a b : Fin 2) :
    (∑ i, liftRows g s i a * liftRows g s i b) = if a = b then num g a else 0 := by
  by_cases h : a = b
  · subst b
    simp only [ite_true, num]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hgi : g i = a <;> simp [liftRows, hgi]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    dsimp [liftRows]
    split_ifs with h₁ h₂
    · exact (h (h₁.symm.trans h₂)).elim
    all_goals simp

lemma lift_centered (g s : Fin 4 → Fin 2) :
    (liftRows g s)ᵀ * H 4 * liftRows g s = !![ca g s, -cg g s; -cg g s, cb g s] := by
  have he (a b : Fin 2) : ((liftRows g s)ᵀ * H 4 * liftRows g s) a b =
      (∑ i, liftRows g s i a * liftRows g s i b) -
      (4 : ℝ)⁻¹ * (∑ i, liftRows g s i a) * (∑ i, liftRows g s i b) := by
    rw [H, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, onesMat, Matrix.of_apply,
      mul_one, ← Finset.mul_sum]
    ring
  ext a b
  rw [he, lift_gram]
  fin_cases a <;> fin_cases b <;>
    simp [liftRows, ca, cb, cg, mass] <;> ring

noncomputable def da (a b g c : ℝ) : ℝ := a + b*c^2 - 2*g*c
noncomputable def dn (a b g c : ℝ) : ℝ := (a+b)*c-g*(1+c^2)
noncomputable def cfun (a b g c : ℝ) : ℝ :=
  dn a b g c / (Real.sqrt (da a b g c) * Real.sqrt (da b a g c))

lemma core_entries (a b g c : ℝ) :
    (!![1,c;c,1] : Matrix (Fin 2) (Fin 2) ℝ) * !![a,-g;-g,b] * !![1,c;c,1] =
      !![da a b g c, dn a b g c; dn a b g c, da b a g c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, da, dn] <;> ring

lemma lift_rhr (g s : Fin 4 → Fin 2) (c : ℝ) :
    liftMat g s c * H 4 * liftMat g s c =
      liftRows g s * !![da (ca g s) (cb g s) (cg g s) c,
          dn (ca g s) (cb g s) (cg g s) c;
          dn (ca g s) (cb g s) (cg g s) c,
          da (cb g s) (ca g s) (cg g s) c] * (liftRows g s)ᵀ := by
  rw [lift_factor]
  have h := lift_centered g s
  calc
    _ = liftRows g s * (!![1,c;c,1] *
        ((liftRows g s)ᵀ * H 4 * liftRows g s) * !![1,c;c,1]) * (liftRows g s)ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, core_entries]

lemma lift_row_lengths (g s : Fin 4 → Fin 2) (c : ℝ) (i : Fin 4) :
    rowLen (liftMat g s c) i =
      if g i = 0 then Real.sqrt (da (ca g s) (cb g s) (cg g s) c)
      else Real.sqrt (da (cb g s) (ca g s) (cg g s) c) := by
  unfold rowLen rowLenSq
  rw [lift_rhr, lift_product, sg_square, one_mul]
  generalize g i = a
  fin_cases a <;> simp

lemma lift_da_positive (g s : Fin 4 → Fin 2) (c : ℝ) (hg : Function.Surjective g)
    (hR : NaturalDomain (liftMat g s c)) :
    0 < da (ca g s) (cb g s) (cg g s) c ∧
      0 < da (cb g s) (ca g s) (cg g s) c := by
  obtain ⟨i, hi⟩ := hg 0
  obtain ⟨j, hj⟩ := hg 1
  have hdi := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) _ hR i
  have hdj := FixedPoints.Goal.every_d_i_is_positive_on 4 (by norm_num) _ hR j
  rw [lift_row_lengths, hi] at hdi
  rw [lift_row_lengths, hj] at hdj
  simpa using And.intro hdi hdj

lemma lift_pearson (g s : Fin 4 → Fin 2) (c : ℝ) (hg : Function.Surjective g)
    (hR : NaturalDomain (liftMat g s c)) :
    pearson (liftMat g s c) = liftMat g s (cfun (ca g s) (cb g s) (cg g s) c) := by
  obtain ⟨hA,hB⟩ := lift_da_positive g s c hg hR
  have hsa := (Real.sqrt_pos.mpr hA).ne'
  have hsb := (Real.sqrt_pos.mpr hB).ne'
  have hsa2 := Real.sq_sqrt hA.le
  have hsb2 := Real.sq_sqrt hB.le
  ext i j
  simp only [pearson, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [lift_rhr, lift_product, lift_row_lengths, lift_row_lengths]
  dsimp only [liftMat, cfun]
  generalize g i = u, g j = v
  fin_cases u <;> fin_cases v <;> norm_num [Matrix.of_apply]
  all_goals field_simp
  all_goals simp only [hsa2, hsb2]
  all_goals ring


noncomputable def angle (c : ℝ) := c / Real.sqrt (1-c^2)

lemma cfun_identity (a b g c : ℝ) (ha : 0 < da a b g c) (hb : 0 < da b a g c) :
    (Real.sqrt (da a b g c) * Real.sqrt (da b a g c))^2 *
      (1-(cfun a b g c)^2) = (a*b-g^2)*(1-c^2)^2 := by
  have hsa := (Real.sqrt_pos.mpr ha).ne'
  have hsb := (Real.sqrt_pos.mpr hb).ne'
  have hs : (Real.sqrt (da a b g c) * Real.sqrt (da b a g c))^2 =
      da a b g c * da b a g c := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have he : (Real.sqrt (da a b g c) * Real.sqrt (da b a g c))^2 *
      (1-(cfun a b g c)^2) = da a b g c * da b a g c - (dn a b g c)^2 := by
    dsimp [cfun]
    field_simp
    rw [← hs]
    ring
  rw [he]
  dsimp [da, dn]
  ring

lemma cfun_mem_interval (a b g c : ℝ) (ha : 0 < da a b g c) (hb : 0 < da b a g c)
    (hd : 0 ≤ a*b-g^2) : -1 ≤ cfun a b g c ∧ cfun a b g c ≤ 1 := by
  have he := cfun_identity a b g c ha hb
  have hn := mul_nonneg hd (sq_nonneg (1-c^2))
  have hden := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  have hsq : (cfun a b g c)^2 ≤ 1 := by nlinarith [sq_pos_of_pos hden]
  constructor <;> nlinarith

lemma cfun_degenerate (a b g c : ℝ) (ha : 0 < da a b g c) (hb : 0 < da b a g c)
    (hd : a*b-g^2 = 0) : cfun a b g c = -1 ∨ cfun a b g c = 1 := by
  have he := cfun_identity a b g c ha hb
  have hden := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  rw [hd, zero_mul] at he
  have hsq : (cfun a b g c)^2 = 1 := by nlinarith [sq_pos_of_pos hden]
  exact (sq_eq_one_iff.mp hsq).symm

lemma cfun_conjugate (a b g c : ℝ) (ha : 0 < da a b g c) (hb : 0 < da b a g c)
    (hd : 0 < a*b-g^2) (hc : -1 < c ∧ c < 1) :
    angle (cfun a b g c) = tfun (a+b) g (Real.sqrt (a*b-g^2)) (angle c) := by
  let r := Real.sqrt (1-c^2)
  let d := Real.sqrt (da a b g c) * Real.sqrt (da b a g c)
  let k := Real.sqrt (a*b-g^2)
  have ht : 0 < 1-c^2 := by nlinarith [hc.1, hc.2]
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hdpos : 0 < d := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  have hk : 0 < k := Real.sqrt_pos.mpr hd
  have hr2 : r^2 = 1-c^2 := Real.sq_sqrt ht.le
  have hk2 : k^2 = a*b-g^2 := Real.sq_sqrt hd.le
  have hident := cfun_identity a b g c ha hb
  change d^2 * (1-(cfun a b g c)^2) = (a*b-g^2)*(1-c^2)^2 at hident
  have hrad1 : 1-(cfun a b g c)^2 = (k*r^2/d)^2 := by
    rw [div_pow, mul_pow]
    apply (eq_div_iff (pow_ne_zero 2 hdpos.ne')).mpr
    rw [hk2, hr2]
    nlinarith only [hident]
  have hroot : Real.sqrt (1-(cfun a b g c)^2) = k*r^2/d := by
    rw [hrad1, Real.sqrt_sq (by positivity)]
  have hrad2 : 1+(c/r)^2 = (1/r)^2 := by
    field_simp
    nlinarith [hr2]
  have hrad : rad (angle c) = 1/r := by
    change Real.sqrt (1+(c/r)^2) = 1/r
    rw [hrad2, Real.sqrt_sq (by positivity)]
  dsimp only [angle, tfun]
  change cfun a b g c / Real.sqrt (1-(cfun a b g c)^2) =
    ((a+b) * (c/r * rad (angle c)) - g*(1+2*(c/r)^2))/k
  rw [hroot, hrad]
  change (dn a b g c / d) / (k*r^2/d) = _
  field_simp
  dsimp [dn]
  rw [hr2]
  ring

lemma angle_inverse (c : ℝ) (hc : -1 < c ∧ c < 1) : angle c / rad (angle c) = c := by
  let r := Real.sqrt (1-c^2)
  have ht : 0 < 1-c^2 := by nlinarith [hc.1, hc.2]
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr2 : r^2 = 1-c^2 := Real.sq_sqrt ht.le
  have he : 1+(c/r)^2 = (1/r)^2 := by
    field_simp
    nlinarith [hr2]
  have hrad : rad (angle c) = 1/r := by
    change Real.sqrt (1+(c/r)^2) = 1/r
    rw [he, Real.sqrt_sq (by positivity)]
  rw [hrad]
  change (c/r)/(1/r) = c
  field_simp

noncomputable def parameters (K : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (g s : Fin 4 → Fin 2) : Set ℝ := Set.Icc (-1) 1 ∩ (liftMat g s) ⁻¹' K

lemma lift_continuous (g s : Fin 4 → Fin 2) : Continuous (liftMat g s) := by
  unfold liftMat
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : g i = g j <;> simp only [h, ite_true, ite_false] <;> fun_prop

lemma parameter_strict (K : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hnat : ∀ M ∈ K, NaturalDomain M) (hns : ∀ M ∈ K, M ∉ SignFixed)
    (g s : Fin 4 → Fin 2) {c : ℝ} (hc : c ∈ parameters K g s) : -1 < c ∧ c < 1 := by
  have hne := (hnat _ hc.2).2.2
  constructor
  · apply lt_of_le_of_ne hc.1.1
    intro heq
    exact hns _ hc.2 (lift_endpoint_sign g s c (Or.inl heq.symm) hne)
  · apply lt_of_le_of_ne hc.1.2
    intro heq
    exact hns _ hc.2 (lift_endpoint_sign g s c (Or.inr heq) hne)

lemma parameters_forward (K : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hnat : ∀ M ∈ K, NaturalDomain M) (hf : Set.MapsTo pearson K K)
    (g s : Fin 4 → Fin 2) (hg : Function.Surjective g) {c : ℝ}
    (hc : c ∈ parameters K g s) :
    cfun (ca g s) (cb g s) (cg g s) c ∈ parameters K g s := by
  have hR := hnat _ hc.2
  obtain ⟨ha,hb⟩ := lift_da_positive g s c hg hR
  refine ⟨cfun_mem_interval _ _ _ _ ha hb (coeff_gap g s).1, ?_⟩
  change liftMat g s (cfun (ca g s) (cb g s) (cg g s) c) ∈ K
  rw [← lift_pearson g s c hg hR]
  exact hf hc.2

lemma signature_subsingleton (K : Set (Matrix (Fin 4) (Fin 4) ℝ))
    (hclosed : IsClosed K) (hnat : ∀ M ∈ K, NaturalDomain M)
    (hns : ∀ M ∈ K, M ∉ SignFixed) (hf : Set.MapsTo pearson K K)
    (g s : Fin 4 → Fin 2) (hg : Function.Surjective g) :
    (parameters K g s).Subsingleton := by
  by_cases hnonempty : (parameters K g s).Nonempty
  · obtain ⟨c₀,hc₀⟩ := hnonempty
    have hD : 0 < ca g s * cb g s - (cg g s)^2 := by
      by_contra h
      have hz : ca g s * cb g s - (cg g s)^2 = 0 :=
        le_antisymm (le_of_not_gt h) (coeff_gap g s).1
      obtain ⟨ha,hb⟩ := lift_da_positive g s c₀ hg (hnat _ hc₀.2)
      have hcp := parameters_forward K hnat hf g s hg hc₀
      exact hns _ hcp.2 (lift_endpoint_sign g s _
        (cfun_degenerate _ _ _ _ ha hb hz) (hnat _ hcp.2).2.2)
    have hk : 0 < Real.sqrt (ca g s * cb g s - (cg g s)^2) := Real.sqrt_pos.mpr hD
    have hgap : Real.sqrt (ca g s * cb g s - (cg g s)^2) <
        ca g s + cb g s - 2 * |cg g s| := by
      obtain ⟨hupper, hgap⟩ := (coeff_gap g s).2 hD
      have hs := Real.sq_sqrt hD.le
      have hnon := Real.sqrt_nonneg (ca g s * cb g s - (cg g s)^2)
      nlinarith [abs_nonneg (cg g s)]
    have hcompact : IsCompact (parameters K g s) :=
      isCompact_Icc.inter_right (hclosed.preimage (lift_continuous g s))
    have hcont : ContinuousOn angle (parameters K g s) := by
      intro c hc
      have hstrict := parameter_strict K hnat hns g s hc
      have hp : 0 < 1-c^2 := by nlinarith [hstrict.1, hstrict.2]
      have hsqrt : Continuous (fun c : ℝ => Real.sqrt (1-c^2)) := by fun_prop
      exact (continuousAt_id.div hsqrt.continuousAt (Real.sqrt_pos.mpr hp).ne').continuousWithinAt
    have hmap : Set.MapsTo
        (tfun (ca g s + cb g s) (cg g s) (Real.sqrt (ca g s * cb g s - (cg g s)^2)))
        (angle '' parameters K g s) (angle '' parameters K g s) := by
      rintro t ⟨c,hc,rfl⟩
      obtain ⟨ha,hb⟩ := lift_da_positive g s c hg (hnat _ hc.2)
      exact ⟨_, parameters_forward K hnat hf g s hg hc,
        cfun_conjugate _ _ _ _ ha hb hD (parameter_strict K hnat hns g s hc)⟩
    have hsingle := compact_expanding_subsingleton _ (hcompact.image_of_continuousOn hcont) _ hmap
      (fun x _ y _ hxy => tfun_expands _ _ _ hk hgap x y hxy)
    intro x hx y hy
    have heq := hsingle (Set.mem_image_of_mem angle hx) (Set.mem_image_of_mem angle hy)
    have hi := congrArg (fun t => t / rad t) heq
    simpa only [angle_inverse x (parameter_strict K hnat hns g s hx),
      angle_inverse y (parameter_strict K hnat hns g s hy)] using hi
  · exact Set.not_nonempty_iff_eq_empty.mp hnonempty ▸ Set.subsingleton_empty

lemma natural_of_gram (M : Matrix (Fin 4) (Fin 4) ℝ) (Y : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : AreGramVectors M Y) (hne : M ≠ onesMat 4) : NaturalDomain M := by
  refine ⟨?_, ?_, hne⟩
  · rw [hY.1]
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose Y
  · intro i
    exact (gram_dot M Y hY).2 i i |>.trans ((gram_dot M Y hY).1 i)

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

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, (R k).rank = 2) →
  (∀ L ∈ GC4.clusterSet R,
    ∃ (Y : Matrix (Fin 4) (Fin 2) ℝ)
      (ℓ₁ ℓ₂ : Submodule ℝ (Fin 2 → ℝ)),
      GC4.AreGramVectors L Y ∧
      GC4.IsPlanarLine ℓ₁ ∧ GC4.IsPlanarLine ℓ₂ ∧
      ∀ i : Fin 4, Y i ∈ ℓ₁ ∨ Y i ∈ ℓ₂) →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ,
    Filter.Tendsto R Filter.atTop (nhds L) := by
  classical
  intro R hR _hr htwo
  by_cases hs : ∃ S ∈ SignFixed, S ∈ clusterSet R
  · obtain ⟨S, hS, hcl⟩ := hs
    exact ⟨S, sign_cluster_converges R hR S hS hcl⟩
  · push Not at hs
    let K := clusterSet R
    have hns : ∀ M ∈ K, M ∉ SignFixed := fun M hM hsign => hs M hsign hM
    have hnat : ∀ M ∈ K, NaturalDomain M := by
      intro M hM
      obtain ⟨Y, _, _, hY, _⟩ := htwo M hM
      exact natural_of_gram M Y hY (cluster_ne_ones R hR M hM)
    have hf : Set.MapsTo pearson K K := fun M hM =>
      cluster_forward R hR M hM (hnat M hM)
    have hsingle (g s : Fin 4 → Fin 2) (hg : Function.Surjective g) :=
      signature_subsingleton K (cluster_closed R) hnat hns hf g s hg
    have hencoding : ∀ M ∈ K, ∃ (g s : Fin 4 → Fin 2) (c : ℝ),
        Function.Surjective g ∧ -1 < c ∧ c < 1 ∧ M = liftMat g s c := by
      intro M hM
      obtain ⟨Y,L₁,L₂,hY,h₁,h₂,hall⟩ := htwo M hM
      exact two_line_encoding M Y hY L₁ L₂ h₁ h₂ hall
        (hnat M hM).2.2 (hns M hM)
    have hfinite : K.Finite := by
      let S : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
        ⋃ g : {g : Fin 4 → Fin 2 // Function.Surjective g},
          ⋃ s : Fin 4 → Fin 2, liftMat g.val s '' parameters K g.val s
      have hS : S.Finite := Set.finite_iUnion fun g => Set.finite_iUnion fun s =>
        (hsingle g.val s g.property).finite.image (liftMat g.val s)
      apply hS.subset
      intro M hM
      obtain ⟨g,s,c,hg,hcl,hcu,heq⟩ := hencoding M hM
      apply Set.mem_iUnion.mpr
      refine ⟨⟨g,hg⟩, Set.mem_iUnion.mpr ⟨s, ?_⟩⟩
      exact ⟨c, ⟨⟨hcl.le,hcu.le⟩, (show liftMat g s c ∈ K from heq ▸ hM)⟩, heq.symm⟩
    have hfixed : K ⊆ FixedPointSet 4 := by
      intro M hM
      obtain ⟨g,s,c,hg,hcl,hcu,heq⟩ := hencoding M hM
      have hc : c ∈ parameters K g s := ⟨⟨hcl.le,hcu.le⟩, (show liftMat g s c ∈ K from heq ▸ hM)⟩
      have hfc := parameters_forward K hnat hf g s hg hc
      have hceq := hsingle g s hg hfc hc
      apply fixed_of_pearson M (hnat M hM)
      rw [heq, lift_pearson g s c hg (hnat _ hc.2), hceq]
    obtain ⟨L, _, hlim⟩ := FixedPoints.GC4.finite_sets_cluster_points R K hR
      hfinite hfixed Set.Subset.rfl
    exact ⟨L,hlim⟩

end FixedPoints.Proofs.GC4.boundary_principle
