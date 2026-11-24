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
import FixedPoints.Cards.GC4.boundary_principle
import FixedPoints.Cards.GC4.properties_cluster_set
import FixedPoints.Cards.GC4.k4_compact_invariant
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.convergence_antipodal_sector

noncomputable def quad (x : ℝ) : ℝ := 3*x^2-2*x+3
noncomputable def driftPoly (r t c : ℝ) : ℝ :=
  (11-c+(3*c-1)*t)^2 - (8+quad t*r)*(8*r+quad c)
noncomputable def certPoly (c t : ℝ) : ℝ :=
  c^3*(-18*t^3+12*t^2-18*t) +
  c^2*(9*t^4+6*t^3-142*t^2+22*t-15) +
  c*(-6*t^4+66*t^3+32*t^2-62*t-6) +
  t^4-22*t^3+90*t^2-38*t+89

lemma quad_pos (x : ℝ) : 0 < quad x := by
  unfold quad
  nlinarith [sq_nonneg (x-1/3)]

lemma cert_identity (c t : ℝ) :
    certPoly c t =
      (1-(c+1)/2)^3 *
        (768*((t+1)/2)^2*(1-(t+1)/2)^2 +
         512*((t+1)/2)^3*(1-(t+1)/2)) +
      3*((c+1)/2)*(1-(c+1)/2)^2 *
        (1024/3*(1-(t+1)/2)^4 +
         1024/3*((t+1)/2)*(1-(t+1)/2)^3 +
         896/3*((t+1)/2)^2*(1-(t+1)/2)^2 +
         1280/3*((t+1)/2)^3*(1-(t+1)/2) +
         128*((t+1)/2)^4) +
      3*((c+1)/2)^2*(1-(c+1)/2) *
        (256*(1-(t+1)/2)^4 +
         512*((t+1)/2)*(1-(t+1)/2)^3 +
         256*((t+1)/2)^2*(1-(t+1)/2)^2 +
         256*((t+1)/2)^3*(1-(t+1)/2) +
         192*((t+1)/2)^4) +
      ((c+1)/2)^3 *
        (128*(1-(t+1)/2)^4 +
         512*((t+1)/2)*(1-(t+1)/2)^3 +
         448*((t+1)/2)^2*(1-(t+1)/2)^2) := by
  unfold certPoly
  ring

lemma cert_pos (c t : ℝ) (hc : -1 < c ∧ c < 1)
    (ht : -1 ≤ t ∧ t ≤ 1) : 0 < certPoly c t := by
  rw [cert_identity]
  have hx : 0 < (c+1)/2 := by linarith
  have hxc : 0 < 1-(c+1)/2 := by linarith
  have hy : 0 ≤ (t+1)/2 := by linarith
  have hyc : 0 ≤ 1-(t+1)/2 := by linarith
  have hs : 0 < 1024/3*(1-(t+1)/2)^4 +
         1024/3*((t+1)/2)*(1-(t+1)/2)^3 +
         896/3*((t+1)/2)^2*(1-(t+1)/2)^2 +
         1280/3*((t+1)/2)^3*(1-(t+1)/2) +
         128*((t+1)/2)^4 := by
    by_cases h : t = -1
    · subst t
      norm_num
    · have hyp : 0 < (t+1)/2 := by rcases ht with ⟨ht, _⟩; have hh : -1 < t := lt_of_le_of_ne ht (Ne.symm h); linarith
      positivity
  positivity

lemma drift_certificate (r t c : ℝ) :
    (1+t^2-2*c*t)^2 * driftPoly r t c =
      (t-c)^2 * certPoly c t +
      (1-c^2-r*(1+t^2-2*c*t)) *
        ((64+quad c*quad t)*(1+t^2-2*c*t) +
          8*quad t*((1-c^2)+r*(1+t^2-2*c*t))) := by
  unfold driftPoly certPoly quad
  ring

lemma driftPoly_pos (r t c : ℝ) (hr : 0 < r ∧ r < 1)
    (ht : -1 ≤ t ∧ t ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hdet : 0 ≤ 1-c^2-r*(1+t^2-2*c*t)) :
    0 < driftPoly r t c := by
  rcases hr with ⟨hr0, hr1⟩
  have hrm : 0 < 1-r := sub_pos.mpr hr1
  by_cases hc1 : c = 1
  · subst c
    have he : t = 1 := by
      have hz : r*(t-1)^2 = 0 := le_antisymm (by nlinarith) (by positivity)
      have hs := (mul_eq_zero.mp hz).resolve_left hr0.ne'
      nlinarith
    subst t
    have heq : driftPoly r 1 1 = 16*(1-r)*(7+2*r) := by unfold driftPoly quad; ring
    rw [heq]
    positivity
  by_cases hcm : c = -1
  · subst c
    have he : t = -1 := by
      have hz : r*(t+1)^2 = 0 := le_antisymm (by nlinarith) (by positivity)
      have hs := (mul_eq_zero.mp hz).resolve_left hr0.ne'
      nlinarith
    subst t
    have heq : driftPoly r (-1) (-1) = 64*(1-r)*(3+r) := by unfold driftPoly quad; ring
    rw [heq]
    positivity
  have hci : -1 < c ∧ c < 1 := ⟨lt_of_le_of_ne hc.1 (Ne.symm hcm), lt_of_le_of_ne hc.2 hc1⟩
  have hcc : 0 < 1-c^2 := by nlinarith [hci.1, hci.2]
  have hd : 0 < 1+t^2-2*c*t := by nlinarith [sq_nonneg (t-c)]
  have hq := cert_pos c t hci ht
  have hlc := quad_pos c
  have hlt := quad_pos t
  have hfac : 0 < (64+quad c*quad t)*(1+t^2-2*c*t) +
          8*quad t*((1-c^2)+r*(1+t^2-2*c*t)) := by positivity
  have hid := drift_certificate r t c
  have hprod : 0 < (1+t^2-2*c*t)^2 * driftPoly r t c := by
    by_cases htc : t = c
    · subst t
      have hdetpos : 0 < 1-c^2-r*(1+c^2-2*c*c) := by
        have heq : 1-c^2-r*(1+c^2-2*c*c) = (1-r)*(1-c^2) := by ring
        rw [heq]
        positivity
      rw [hid]
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hdetpos hfac)
    · rw [hid]
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr htc)) hq)
        (mul_nonneg hdet hfac.le)
  exact pos_of_mul_pos_right hprod (sq_nonneg _)


noncomputable def u0 (a b : ℝ) : ℝ := 2+(3*a^2-2*a*b+3*b^2)/4
noncomputable def u1 (a c : ℝ) : ℝ := 2*a^2+quad c/4
noncomputable def na (a b c : ℝ) : ℝ := ((11-c)*a+(3*c-1)*b)/4
noncomputable def nc (a b c : ℝ) : ℝ := 2*a*b+(6*c-1-c^2)/4
noncomputable def pa (a b c : ℝ) : ℝ := na a b c / (Real.sqrt (u0 a b)*Real.sqrt (u1 a c))
noncomputable def pc (a b c : ℝ) : ℝ := nc a b c / (Real.sqrt (u1 a c)*Real.sqrt (u1 b c))

lemma u0_pos (a b : ℝ) : 0 < u0 a b := by
  unfold u0
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a-b)]
lemma u0_symm (a b : ℝ) : u0 a b = u0 b a := by unfold u0; ring
lemma u1_pos (a c : ℝ) : 0 < u1 a c := by
  have hq := quad_pos c
  unfold u1
  positivity

lemma psd_conditions (a b c : ℝ) (h : (antipodalForm a b c).PosSemidef) :
    a^2 ≤ 1 ∧ b^2 ≤ 1 ∧ c^2 ≤ 1 ∧ 0 ≤ 1+2*a*b*c-a^2-b^2-c^2 := by
  have ha := (h.submatrix (![0,2] : Fin 2 → Fin 4)).det_nonneg
  have hb := (h.submatrix (![0,3] : Fin 2 → Fin 4)).det_nonneg
  have hc := (h.submatrix (![2,3] : Fin 2 → Fin 4)).det_nonneg
  have hd := (h.submatrix (![0,2,3] : Fin 3 → Fin 4)).det_nonneg
  norm_num [Matrix.det_fin_two, Matrix.det_fin_three, Matrix.submatrix,
    antipodalForm] at ha hb hc hd
  constructor
  · nlinarith only [ha]
  constructor
  · nlinarith only [hb]
  constructor
  · nlinarith only [hc]
  · nlinarith only [hd]

lemma centered_form (a b c : ℝ) :
    antipodalForm a b c * H 4 * antipodalForm a b c =
    !![u0 a b, -u0 a b, na a b c, na b a c;
       -u0 a b, u0 a b, -na a b c, -na b a c;
       na a b c, -na a b c, u1 a c, nc a b c;
       na b a c, -na b a c, nc a b c, u1 b c] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [H, onesMat,
      antipodalForm, u0, u1, quad, na, nc] <;> ring

lemma lengths_form (a b c : ℝ) :
    rowLen (antipodalForm a b c) =
      ![Real.sqrt (u0 a b), Real.sqrt (u0 a b), Real.sqrt (u1 a c), Real.sqrt (u1 b c)] := by
  funext i
  fin_cases i <;> simp [rowLen, rowLenSq, centered_form]

lemma pearson_form (a b c : ℝ) :
    pearson (antipodalForm a b c) = antipodalForm (pa a b c) (pa b a c) (pc a b c) := by
  have h0 := Real.sq_sqrt (u0_pos a b).le
  have h1 := Real.sq_sqrt (u1_pos a c).le
  have h2 := Real.sq_sqrt (u1_pos b c).le
  have hn0 := (Real.sqrt_pos.mpr (u0_pos a b)).ne'
  have hn1 := (Real.sqrt_pos.mpr (u1_pos a c)).ne'
  have hn2 := (Real.sqrt_pos.mpr (u1_pos b c)).ne'
  unfold pearson
  rw [centered_form, lengths_form]
  ext i j
  simp only [diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [antipodalForm, pa, pc, ← u0_symm a b] <;>
    field_simp <;> nlinarith only [h0, h1, h2]

lemma pa_square (a b c : ℝ) :
    (pa a b c)^2 = (na a b c)^2 / (u0 a b * u1 a c) := by
  unfold pa
  rw [div_pow, mul_pow, Real.sq_sqrt (u0_pos a b).le, Real.sq_sqrt (u1_pos a c).le]

lemma dominant_drift (a b c : ℝ) (ha : 0 < a^2 ∧ a^2 < 1)
    (hb : b^2 ≤ a^2) (hc : c^2 ≤ 1)
    (hdet : 0 ≤ 1+2*a*b*c-a^2-b^2-c^2) :
    a^2 < (pa a b c)^2 := by
  have han : a ≠ 0 := by intro h; simp [h] at ha
  let t := b/a
  have hbt : b = t*a := by dsimp [t]; field_simp
  have hbts : b^2 = t^2*a^2 := by rw [hbt]; ring
  have ht : -1 ≤ t ∧ t ≤ 1 := by
    have ht2 : t^2 ≤ 1 := by nlinarith only [hb, hbts, ha.1]
    constructor <;> nlinarith [sq_nonneg (t-1), sq_nonneg (t+1)]
  have hcc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg (c-1), sq_nonneg (c+1)]
  have hdet' : 0 ≤ 1-c^2-a^2*(1+t^2-2*c*t) := by
    rw [hbt] at hdet
    nlinarith only [hdet]
  have hP := driftPoly_pos (a^2) t c ha ht hcc hdet'
  have hid : 16*((na a b c)^2-a^2*(u0 a b*u1 a c)) = a^2*driftPoly (a^2) t c := by
    rw [hbt]
    simp only [na, u0, u1, driftPoly, quad]
    ring
  have hnum : a^2*(u0 a b*u1 a c) < (na a b c)^2 := by
    nlinarith only [hid, mul_pos ha.1 hP]
  rw [pa_square]
  exact (lt_div_iff₀ (mul_pos (u0_pos a b) (u1_pos a c))).mpr hnum

lemma dominant_boundary (a b c : ℝ) (ha : a^2 = 1)
    (hdet : 0 ≤ 1+2*a*b*c-a^2-b^2-c^2) :
    (pa a b c)^2 = 1 := by
  have hbc : b = a*c := by
    have hsq : (b-a*c)^2 ≤ 0 := by nlinarith [sq_nonneg (b-a*c)]
    nlinarith [sq_nonneg (b-a*c)]
  rw [pa_square]
  apply (div_eq_one_iff_eq (ne_of_gt (mul_pos (u0_pos a b) (u1_pos a c)))).mpr
  rw [hbc]
  have ha' : a = 1 ∨ a = -1 := eq_or_eq_neg_of_sq_eq_sq a 1 (by simpa only [one_pow] using ha)
  rcases ha' with rfl | rfl <;> norm_num [na, u0, u1, quad] <;> ring


noncomputable def obs (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := max ((M 0 2)^2) ((M 0 3)^2)
lemma obs_form (a b c : ℝ) : obs (antipodalForm a b c) = max (a^2) (b^2) := by
  simp [obs, antipodalForm]
lemma obs_continuous : Continuous obs := by unfold obs; fun_prop
lemma obs_nonneg (M : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ obs M :=
  (sq_nonneg _).trans (le_max_left _ _)

lemma obs_increase (a b c : ℝ) (h : (antipodalForm a b c).PosSemidef) :
    obs (antipodalForm a b c) ≤ obs (pearson (antipodalForm a b c)) ∧
    (0 < obs (antipodalForm a b c) → obs (antipodalForm a b c) < 1 →
      obs (antipodalForm a b c) < obs (pearson (antipodalForm a b c))) := by
  obtain ⟨ha,hb,hc,hd⟩ := psd_conditions a b c h
  have hd' : 0 ≤ 1+2*b*a*c-b^2-a^2-c^2 := by nlinarith only [hd]
  rw [pearson_form, obs_form, obs_form]
  have hs (x y z : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ x^2) (hz : z^2 ≤ 1)
      (hd : 0 ≤ 1+2*x*y*z-x^2-y^2-z^2) :
      x^2 ≤ (pa x y z)^2 := by
    by_cases h0 : x^2 = 0
    · rw [h0]; positivity
    by_cases h1 : x^2 = 1
    · rw [dominant_boundary x y z h1 hd, h1]
    · exact (dominant_drift x y z
        ⟨lt_of_le_of_ne (sq_nonneg x) (Ne.symm h0), lt_of_le_of_ne hx h1⟩ hy hz hd).le
  rcases le_total (b^2) (a^2) with hba | hab
  · rw [max_eq_left hba]
    exact ⟨(hs a b c ha hba hc hd).trans (le_max_left _ _), fun h0 h1 =>
      (dominant_drift a b c ⟨h0,h1⟩ hba hc hd).trans_le (le_max_left _ _)⟩
  · rw [max_eq_right hab]
    exact ⟨(hs b a c hb hab hc hd').trans (le_max_right _ _), fun h0 h1 =>
      (dominant_drift b a c ⟨h0,h1⟩ hab hc hd').trans_le (le_max_right _ _)⟩

lemma cluster_mem_closed (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (S : Set (Matrix (Fin 4) (Fin 4) ℝ)) (hS : IsClosed S)
    (hRS : ∀ k, R k ∈ S) : clusterSet R ⊆ S := by
  intro M hM
  apply closure_minimal (t := S) ?_ hS (Set.mem_iInter.mp hM 0)
  rintro _ ⟨k,_,rfl⟩
  exact hRS k

lemma cluster_natural (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ clusterSet R) : NaturalDomain M := by
  have hK := (FixedPoints.GC4.k4_compact_invariant (R 0)).1
  have hMK : M ∈ K4 := by
    apply closure_minimal (t := K4) ?_ hK.isClosed (Set.mem_iInter.mp hM 1)
    rintro _ ⟨k,hk,rfl⟩
    cases k with
    | zero => simp at hk
    | succ k => rw [hR.2]; exact FixedPoints.GC4.f_takes_values_k4 (R k) (hR.1 k)
  exact ⟨hMK.1.1,hMK.1.2,
    FixedPoints.Proofs.GC4.boundary_principle.cluster_ne_ones R hR M hM⟩

lemma cluster_form (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hform : ∀ k, R k = antipodalForm (R k 0 2) (R k 0 3) (R k 2 3))
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M ∈ clusterSet R) :
    M = antipodalForm (M 0 2) (M 0 3) (M 2 3) := by
  apply cluster_mem_closed R {M | M = antipodalForm (M 0 2) (M 0 3) (M 2 3)} ?_ hform hM
  apply isClosed_eq continuous_id
  unfold antipodalForm
  fun_prop

lemma cluster_obs_one (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R)
    (hform : ∀ k, R k = antipodalForm (R k 0 2) (R k 0 3) (R k 2 3))
    (h0 : 0 < obs (R 0)) : ∀ M ∈ clusterSet R, obs M = 1 := by
  have hb : BddAbove (Set.range (fun k => obs (R k))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k,rfl⟩
    have hp : (antipodalForm (R k 0 2) (R k 0 3) (R k 2 3)).PosSemidef :=
      hform k ▸ (hR.1 k).1
    obtain ⟨ha,hb,_,_⟩ := psd_conditions _ _ _ hp
    change max _ _ ≤ 1
    exact max_le ha hb
  have hm : Monotone (fun k => obs (R k)) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hR.2 k]
    conv_lhs => rw [hform k]
    conv_rhs => rw [hform k]
    exact (obs_increase _ _ _ (hform k ▸ (hR.1 k).1)).1
  let m := sSup (Set.range (fun k => obs (R k)))
  have hlim : Tendsto (fun k => obs (R k)) atTop (nhds m) := tendsto_atTop_ciSup hm hb
  have hmpos : 0 < m := h0.trans_le (le_csSup hb (Set.mem_range_self 0))
  have hall : ∀ M ∈ clusterSet R, obs M = m := by
    intro M hM
    have hc := (FixedPoints.Proofs.GC4.boundary_principle.cluster_iff R M).mp hM
    obtain ⟨φ,hφ,hseq⟩ := (hc.continuousAt_comp obs_continuous.continuousAt).tendsto_subseq
    exact tendsto_nhds_unique hseq (hlim.comp hφ.tendsto_atTop)
  intro M hM
  have hF := (FixedPoints.GC4.properties_cluster_set R hR).2.2.1 M hM
  have heq := cluster_form R hform M hM
  have hp : (antipodalForm (M 0 2) (M 0 3) (M 2 3)).PosSemidef :=
    heq ▸ (cluster_natural R hR M hM).1
  have hbounds := psd_conditions _ _ _ hp
  have hle : obs M ≤ 1 := max_le hbounds.1 hbounds.2.1
  apply le_antisymm hle
  by_contra hn
  have hlt : obs M < 1 := lt_of_not_ge hn
  have hpos : 0 < obs M := (hall M hM).symm ▸ hmpos
  have hd := (obs_increase _ _ _ hp).2
  rw [← heq] at hd
  have hh := hd hpos hlt
  rw [hall M hM, hall _ hF] at hh
  exact (lt_irrefl m) hh


open FixedPoints.Proofs.GC4.boundary_principle

lemma boundary_encoding (a b c : ℝ) (h : (antipodalForm a b c).PosSemidef)
    (hmax : max (a^2) (b^2) = 1) :
    ∃ (g s : Fin 4 → Fin 2) (t : ℝ), Function.Surjective g ∧
      t ∈ Set.Icc (-1 : ℝ) 1 ∧ antipodalForm a b c = liftMat g s t := by
  obtain ⟨ha,hb,hc,hd⟩ := psd_conditions a b c h
  have hcc : c ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (c-1), sq_nonneg (c+1)]
  have hmcc : -c ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> linarith [hcc.1,hcc.2]
  rcases le_total (b^2) (a^2) with hba | hab
  · rw [max_eq_left hba] at hmax
    have hbc : b = a*c := by nlinarith [sq_nonneg (b-a*c)]
    have ha' := eq_or_eq_neg_of_sq_eq_sq a 1 (by simpa only [one_pow] using hmax)
    rcases ha' with rfl | rfl
    · have hbc' : b = c := by simpa using hbc
      subst b
      refine ⟨![0,0,0,1], ![0,1,0,0], c, by decide, hcc, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [antipodalForm,liftMat,sg]
    · have hbc' : b = -c := by simpa using hbc
      subst b
      refine ⟨![0,0,0,1], ![0,1,1,0], -c, by decide, hmcc, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [antipodalForm,liftMat,sg]
  · rw [max_eq_right hab] at hmax
    have hac : a = b*c := by nlinarith [sq_nonneg (a-b*c)]
    have hb' := eq_or_eq_neg_of_sq_eq_sq b 1 (by simpa only [one_pow] using hmax)
    rcases hb' with rfl | rfl
    · have hac' : a = c := by simpa using hac
      subst a
      refine ⟨![0,0,1,0], ![0,1,0,0], c, by decide, hcc, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [antipodalForm,liftMat,sg]
    · have hac' : a = -c := by simpa using hac
      subst a
      refine ⟨![0,0,1,0], ![0,1,0,1], -c, by decide, hmcc, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [antipodalForm,liftMat,sg]

lemma encoded_cluster_converges (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R)
    (hencoding : ∀ M ∈ clusterSet R, ∃ (g s : Fin 4 → Fin 2) (c : ℝ),
      Function.Surjective g ∧ c ∈ Set.Icc (-1 : ℝ) 1 ∧ M = liftMat g s c) :
    ∃ L, Tendsto R atTop (nhds L) := by
  classical
  by_cases hs : ∃ S ∈ SignFixed, S ∈ clusterSet R
  · obtain ⟨S,hS,hcl⟩ := hs
    exact ⟨S,sign_cluster_converges R hR S hS hcl⟩
  push Not at hs
  let K := clusterSet R
  have hns : ∀ M ∈ K, M ∉ SignFixed := fun M hM hsign => hs M hsign hM
  have hnat : ∀ M ∈ K, NaturalDomain M := fun M hM => cluster_natural R hR M hM
  have hf : Set.MapsTo pearson K K :=
    (FixedPoints.GC4.properties_cluster_set R hR).2.2.1
  have hsingle (g s : Fin 4 → Fin 2) (hg : Function.Surjective g) :=
    signature_subsingleton K (cluster_closed R) hnat hns hf g s hg
  have hfinite : K.Finite := by
    let S : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
      ⋃ g : {g : Fin 4 → Fin 2 // Function.Surjective g},
        ⋃ s : Fin 4 → Fin 2, liftMat g.val s '' parameters K g.val s
    have hS : S.Finite := Set.finite_iUnion fun g => Set.finite_iUnion fun s =>
      (hsingle g.val s g.property).finite.image (liftMat g.val s)
    apply hS.subset
    intro M hM
    obtain ⟨g,s,c,hg,hc,heq⟩ := hencoding M hM
    apply Set.mem_iUnion.mpr
    refine ⟨⟨g,hg⟩, Set.mem_iUnion.mpr ⟨s, ?_⟩⟩
    exact ⟨c, ⟨hc, (show liftMat g s c ∈ K from heq ▸ hM)⟩, heq.symm⟩
  have hfixed : K ⊆ FixedPointSet 4 := by
    intro M hM
    obtain ⟨g,s,c,hg,hcc,heq⟩ := hencoding M hM
    have hc : c ∈ parameters K g s := ⟨hcc, (show liftMat g s c ∈ K from heq ▸ hM)⟩
    have hfc := parameters_forward K hnat hf g s hg hc
    have hceq := hsingle g s hg hfc hc
    apply fixed_of_pearson M (hnat M hM)
    rw [heq, lift_pearson g s c hg (hnat _ hc.2), hceq]
  obtain ⟨L,_,hlim⟩ := FixedPoints.GC4.finite_sets_cluster_points R K hR hfinite hfixed Set.Subset.rfl
  exact ⟨L,hlim⟩

lemma positive_converges (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R)
    (hform : ∀ k, R k = antipodalForm (R k 0 2) (R k 0 3) (R k 2 3))
    (h0 : 0 < obs (R 0)) : ∃ L, Tendsto R atTop (nhds L) := by
  apply encoded_cluster_converges R hR
  intro M hM
  have heq := cluster_form R hform M hM
  have hp := (cluster_natural R hR M hM).1
  have ho := cluster_obs_one R hR hform h0 M hM
  rw [heq] at hp ho ⊢
  rw [obs_form] at ho
  exact boundary_encoding _ _ _ hp ho


noncomputable def axisf (c : ℝ) : ℝ := (6*c-1-c^2)/quad c

lemma axis_update (c : ℝ) : pearson (antipodalForm 0 0 c) = antipodalForm 0 0 (axisf c) := by
  rw [pearson_form]
  have ha : pa 0 0 c = 0 := by simp [pa,na]
  rw [ha]
  congr 1
  unfold pc nc axisf
  have hs := Real.sq_sqrt (u1_pos 0 c).le
  have hn : quad c ≠ 0 := (quad_pos c).ne'
  have hsq : Real.sqrt (u1 0 c) * Real.sqrt (u1 0 c) = quad c/4 := by
    simpa [u1,pow_two] using hs
  rw [hsq]
  field_simp
  ring

lemma axis_drift (c : ℝ) : axisf c-c = (1-c^2)*(3*c-1)/quad c := by
  have hn : quad c ≠ 0 := (quad_pos c).ne'
  unfold axisf
  field_simp
  unfold quad
  ring

lemma axis_le (c : ℝ) (hc : c^2 ≤ 1) (ht : c ≤ 1/3) : axisf c ≤ c := by
  have h : (1-c^2)*(3*c-1)/quad c ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (quad_pos c).le
  rw [← axis_drift] at h
  linarith

lemma axis_ge (c : ℝ) (hc : c^2 ≤ 1) (ht : 1/3 ≤ c) : c ≤ axisf c := by
  have h : 0 ≤ (1-c^2)*(3*c-1)/quad c :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (quad_pos c).le
  rw [← axis_drift] at h
  linarith

lemma axis_converges (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R)
    (hform : ∀ k, R k = antipodalForm (R k 0 2) (R k 0 3) (R k 2 3))
    (h0 : obs (R 0) = 0) : ∃ L, Tendsto R atTop (nhds L) := by
  have haxis : ∀ k, R k = antipodalForm 0 0 (R k 2 3) := by
    intro k
    induction k with
    | zero =>
      have ha : R 0 0 2 = 0 := by
        have hh : (R 0 0 2)^2 ≤ 0 := (le_max_left _ _).trans h0.le
        nlinarith [sq_nonneg (R 0 0 2)]
      have hb : R 0 0 3 = 0 := by
        have hh : (R 0 0 3)^2 ≤ 0 := (le_max_right _ _).trans h0.le
        nlinarith [sq_nonneg (R 0 0 3)]
      conv_lhs => rw [hform 0]
      rw [ha,hb]
    | succ k ih =>
      have hnext : R (k+1) = antipodalForm 0 0 (axisf (R k 2 3)) := by
        rw [hR.2 k,ih,axis_update]
        simp [antipodalForm]
      have hc : R (k+1) 2 3 = axisf (R k 2 3) := by rw [hnext]; simp [antipodalForm]
      exact hnext.trans (by rw [hc])
  let c : ℕ → ℝ := fun k => R k 2 3
  have hrec : ∀ k, c (k+1) = axisf (c k) := by
    intro k
    change R (k+1) 2 3 = axisf (R k 2 3)
    rw [hR.2 k,haxis k,axis_update]
    simp [antipodalForm]
  have hsq : ∀ k, (c k)^2 ≤ 1 := by
    intro k
    have hp := (hR.1 k).1
    rw [haxis k] at hp
    exact (psd_conditions _ _ _ hp).2.2.1
  have hbounds : ∀ k, -1 ≤ c k ∧ c k ≤ 1 := by
    intro k
    constructor <;> nlinarith [hsq k, sq_nonneg (c k-1), sq_nonneg (c k+1)]
  have hc : ∃ l, Tendsto c atTop (nhds l) := by
    rcases le_total (c 0) (1/3) with hlo | hhi
    · have hh : ∀ k, c k ≤ 1/3 := by
        intro k
        induction k with
        | zero => exact hlo
        | succ k ih => rw [hrec]; exact (axis_le _ (hsq k) ih).trans ih
      have hanti : Antitone c := antitone_nat_of_succ_le fun k => by
        rw [hrec]; exact axis_le _ (hsq k) (hh k)
      exact ⟨_, tendsto_atTop_ciInf hanti ⟨-1, by rintro _ ⟨k,rfl⟩; exact (hbounds k).1⟩⟩
    · have hh : ∀ k, 1/3 ≤ c k := by
        intro k
        induction k with
        | zero => exact hhi
        | succ k ih => rw [hrec]; exact ih.trans (axis_ge _ (hsq k) ih)
      have hmono : Monotone c := monotone_nat_of_le_succ fun k => by
        rw [hrec]; exact axis_ge _ (hsq k) (hh k)
      exact ⟨_, tendsto_atTop_ciSup hmono ⟨1, by rintro _ ⟨k,rfl⟩; exact (hbounds k).2⟩⟩
  obtain ⟨l,hl⟩ := hc
  have hcont : Continuous (antipodalForm 0 0) := by unfold antipodalForm; fun_prop
  refine ⟨antipodalForm 0 0 l, ?_⟩
  have ht := hcont.continuousAt.tendsto.comp hl
  convert ht using 1
  funext k
  exact haxis k

lemma canonical_converges (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R)
    (hform : ∀ k, R k = antipodalForm (R k 0 2) (R k 0 3) (R k 2 3)) :
    ∃ L, Tendsto R atTop (nhds L) := by
  by_cases h0 : obs (R 0) = 0
  · exact axis_converges R hR hform h0
  · exact positive_converges R hR hform (lt_of_le_of_ne (obs_nonneg _) (Ne.symm h0))

lemma pearson_permutation (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4)) :
    pearson (R.submatrix π π) = (pearson R).submatrix π π := by
  have hH : (H 4).submatrix π π = H 4 := by
    ext i j
    simp [H,onesMat,Matrix.submatrix,Matrix.one_apply,π.injective.eq_iff]
  have hmul : R.submatrix π π * H 4 * R.submatrix π π = (R*H 4*R).submatrix π π := by
    calc
      _ = R.submatrix π π * (H 4).submatrix π π * R.submatrix π π := by rw [hH]
      _ = _ := by rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  have hlen : rowLen (R.submatrix π π) = (rowLen R) ∘ π := by
    funext i
    simp only [rowLen,rowLenSq,hmul,submatrix_apply,Function.comp_apply]
  unfold pearson
  rw [hmul,hlen]
  have hd : diagonal (fun i => ((rowLen R ∘ π) i)⁻¹) =
      (diagonal (fun i => (rowLen R i)⁻¹)).submatrix π π := by
    rw [Matrix.submatrix_diagonal _ π π.injective]
    rfl
  rw [hd, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

lemma natural_permutation (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4))
    (hR : NaturalDomain R) : NaturalDomain (R.submatrix π π) := by
  refine ⟨hR.1.submatrix π, fun i => hR.2.1 (π i), ?_⟩
  intro heq
  apply hR.2.2
  ext i j
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (π.symm i) (π.symm j)) heq
  simpa [Matrix.submatrix,onesMat] using h

theorem solution_weak :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, R k ∈ GC4.antipodalSector) →
  ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Tendsto R atTop (nhds L) := by
  intro R hR hsector
  obtain ⟨_,a,b,c,π,hinit⟩ := hsector 0
  let S : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun k => (R k).submatrix π.symm π.symm
  have hS : IsLegalOrbit S := by
    constructor
    · intro k
      exact natural_permutation (R k) π.symm (hR.1 k)
    · intro k
      change (R (k+1)).submatrix π.symm π.symm = pearson ((R k).submatrix π.symm π.symm)
      rw [hR.2,pearson_permutation]
  have hS0 : S 0 = antipodalForm a b c := by
    dsimp [S]
    rw [hinit]
    ext i j
    simp
  have hform : ∀ k, S k = antipodalForm (S k 0 2) (S k 0 3) (S k 2 3) := by
    intro k
    induction k with
    | zero => rw [hS0]; simp [antipodalForm]
    | succ k ih =>
      have hn : S (k+1) = antipodalForm
          (pa (S k 0 2) (S k 0 3) (S k 2 3))
          (pa (S k 0 3) (S k 0 2) (S k 2 3))
          (pc (S k 0 2) (S k 0 3) (S k 2 3)) := by
        conv_lhs => rw [hS.2 k,ih,pearson_form]
      rw [hn]
      simp [antipodalForm]
  obtain ⟨L,hL⟩ := canonical_converges S hS hform
  refine ⟨L.submatrix π π, ?_⟩
  have hc : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.submatrix π π) :=
    continuous_id.matrix_submatrix π π
  have ht := hc.continuousAt.tendsto.comp hL
  convert ht using 1
  funext k
  ext i j
  simp [S]

/-! ### The statement of the revision of 2026-11-12 (151a4ae)

`solution_weak` above is the statement this card had before that revision; `solution` below is the statement it has now. -/

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ),
      GC4.IsLegalOrbit R →
      (∀ k : ℕ, R k ∈ GC4.antipodalSector) →
      ∃ L ∈ FixedPointSet 4, Tendsto R atTop (nhds L) := by
  intro R hR hsector
  obtain ⟨L, hlim⟩ := solution_weak R hR hsector
  exact ⟨L,
    FixedPoints.Proofs.GC4.convergence_rank_at_most_two.limit_fixed R hR L hlim,
    hlim⟩

end FixedPoints.Proofs.GC4.convergence_antipodal_sector
