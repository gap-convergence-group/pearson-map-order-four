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
import FixedPoints.Cards.GC4.convergence_rank_at_most_two
import FixedPoints.Cards.FPC.rank_cardinality_continuous_family
import FixedPoints.Cards.CFP.uniform_positive_denominator_bound
open Matrix Filter Topology
namespace FixedPoints.GC4
end FixedPoints.GC4
open FixedPoints.GC4
namespace FixedPoints.Proofs.GC4.no_nonstationary_return_c

open FixedPoints.Proofs.GC4.convergence_rank_at_most_two

lemma orbit_rank_two (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ k, (R k).rank ≤ 2) (hlim : Tendsto R atTop (nhds L))
    (hL : L ∈ FPC.A) : ∀ k, (R k).rank = 2 := by
  have hLrank := ((FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 L hL).1
  intro k
  have hp := rank_positive (R k) (hR.1 k).2.1
  have hle := hr k
  have hne : (R k).rank ≠ 1 := by
    intro hk
    have hf := rank_one_stationary (R k) (hR.1 k) hk
    have heq := tendsto_nhds_unique hlim (stationary_tail R hR k hf)
    rw [heq, hk] at hLrank
    norm_num at hLrank
  omega


lemma gram_limit (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (Y : ℕ → Matrix (Fin 4) (Fin 2) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (Z : Matrix (Fin 4) (Fin 2) ℝ)
    (hY : ∀ n, AreGramVectors (R n) (Y n))
    (hR : Tendsto R atTop (nhds L)) (hZ : Tendsto Y atTop (nhds Z)) :
    AreGramVectors L Z := by
  constructor
  · have hc : Continuous (fun A : Matrix (Fin 4) (Fin 2) ℝ => A * Aᵀ) := by
      fun_prop
    apply tendsto_nhds_unique hR
    exact ((hc.tendsto Z).comp hZ).congr (fun n => (hY n).1.symm)
  · intro i
    have hc : Continuous (fun A : Matrix (Fin 4) (Fin 2) ℝ => ∑ j, A i j ^ 2) := by
      fun_prop
    have ht := (hc.tendsto Z).comp hZ
    have he : (fun n => ∑ j, Y n i j ^ 2) = fun _ : ℕ => (1 : ℝ) :=
      funext fun n => (hY n).2 i
    change Tendsto (fun n => ∑ j, Y n i j ^ 2) atTop _ at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

lemma scalar_scatter_subsequence (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (Y : ℕ → Matrix (Fin 4) (Fin 2) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hY : ∀ n, AreGramVectors (R n) (Y n))
    (hR : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A) :
    ∃ (φ : ℕ → ℕ) (c : ℝ), StrictMono φ ∧ 0 < c ∧
      Tendsto (fun n => gramScatter (Y (φ n))) atTop
        (nhds (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hbox : ∀ n, Y n ∈ Set.Icc
      (fun (_ : Fin 4) (_ : Fin 2) => (-1 : ℝ))
      (fun (_ : Fin 4) (_ : Fin 2) => (1 : ℝ)) := by
    intro n
    have hb (i : Fin 4) (j : Fin 2) : -1 ≤ Y n i j ∧ Y n i j ≤ 1 := by
      have hu := (hY n).2 i
      have hs : Y n i j ^ 2 ≤ ∑ k, Y n i k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      constructor <;> nlinarith
    exact ⟨fun i j => (hb i j).1, fun i j => (hb i j).2⟩
  let : FirstCountableTopology (Matrix (Fin 4) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 2 → ℝ))
  have hcompact : IsCompact (Set.Icc (fun (_ : Fin 4) (_ : Fin 2) => (-1 : ℝ))
      (fun (_ : Fin 4) (_ : Fin 2) => (1 : ℝ))) := isCompact_Icc
  obtain ⟨Z, _, φ, hφ, hZ⟩ := hcompact.tendsto_subseq hbox
  have hg : AreGramVectors L Z :=
    gram_limit (R ∘ φ) (Y ∘ φ) L Z (fun n => hY (φ n))
      (hR.comp hφ.tendsto_atTop) hZ
  obtain ⟨hr, hf, _, heq⟩ :=
    (FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 L hL
  have hiso := FixedPoints.FPC.centered_isotropy_equal_length_fixed_points
    4 2 (by norm_num) (by norm_num) Z L hg.2 hg.1
  obtain ⟨c, hc, hsc⟩ := (hiso.2.2 (gram_rank_two L Z hg hr)).mp ⟨hf, heq⟩
  refine ⟨φ, c, hφ, hc, ?_⟩
  have hcont : Continuous (fun A : Matrix (Fin 4) (Fin 2) ℝ => gramScatter A) := by
    unfold gramScatter
    fun_prop
  have ht : Tendsto (fun n => gramScatter (Y (φ n))) atTop (nhds (gramScatter Z)) :=
    (hcont.tendsto Z).comp hZ
  change gramScatter Z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) at hsc
  rwa [hsc] at ht

lemma affine_growth_bound (a b x : ℝ) (hx : 1 ≤ x ^ 2) :
    (a * x + b) ^ 2 ≤ (|a| + |b|) ^ 2 * x ^ 2 := by
  have hxabs : 1 ≤ |x| := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hb := mul_le_mul_of_nonneg_left hxabs (abs_nonneg b)
  have hbound : |a * x + b| ≤ (|a| + |b|) * |x| := by
    calc
      _ ≤ |a * x| + |b| := abs_add_le _ _
      _ ≤ (|a| + |b|) * |x| := by rw [abs_mul]; nlinarith
  have hp := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  simpa only [sq_abs, mul_pow] using hp

lemma uniform_growth_excludes_family
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (Y : ℕ → Matrix (Fin 4) (Fin 2) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hY : ∀ n, AreGramVectors (R n) (Y n))
    (hR : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A)
    (x : ℕ → ℝ) (K : ℝ) (hK : 1 < K)
    (hx : Tendsto (fun n => x n ^ 2) atTop atTop)
    (hg : ∀ n, K ^ 2 * x n ^ 2 ≤
      ((gramScatter (Y n) 0 0 * x n + gramScatter (Y n) 0 1) /
        Real.sqrt (gramScatter (Y n)).det) ^ 2) : False := by
  obtain ⟨φ, c, hφ, hc, hS⟩ := scalar_scatter_subsequence R Y L hY hR hL
  let q : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun S =>
    ((|S 0 0| + |S 0 1|) / Real.sqrt S.det) ^ 2
  have hdet : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = c ^ 2 := by
    simp
  have hq : ContinuousAt q (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    dsimp [q]
    fun_prop (disch := exact (Real.sqrt_pos.mpr (by rw [hdet]; positivity)).ne')
  have hval : q (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    simp [q, hdet, Real.sqrt_sq hc.le, abs_of_pos hc, hc.ne']
  have ht : Tendsto (fun n => q (gramScatter (Y (φ n)))) atTop (nhds 1) := by
    simpa only [hval, Function.comp_def] using hq.tendsto.comp hS
  have hb : ∀ᶠ n in atTop, K ^ 2 ≤ q (gramScatter (Y (φ n))) := by
    filter_upwards [(hx.comp hφ.tendsto_atTop).eventually_ge_atTop 1] with n hn
    change 1 ≤ x (φ n) ^ 2 at hn
    have hh := affine_growth_bound (gramScatter (Y (φ n)) 0 0)
      (gramScatter (Y (φ n)) 0 1) (x (φ n)) hn
    have hd := div_le_div_of_nonneg_right hh
      (sq_nonneg (Real.sqrt (gramScatter (Y (φ n))).det))
    have hb : ((gramScatter (Y (φ n)) 0 0 * x (φ n) +
        gramScatter (Y (φ n)) 0 1) /
        Real.sqrt (gramScatter (Y (φ n))).det) ^ 2 ≤
        q (gramScatter (Y (φ n))) * x (φ n) ^ 2 := by
      dsimp [q]
      convert hd using 1 <;> ring
    exact (mul_le_mul_iff_left₀ (by linarith : 0 < x (φ n) ^ 2)).mp
      ((hg (φ n)).trans hb)
  have hle : K ^ 2 ≤ (1 : ℝ) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht hb
  nlinarith

lemma family_permute (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L ∈ FPC.A) (σ : Equiv.Perm (Fin 4)) : L.submatrix σ σ ∈ FPC.A := by
  obtain ⟨u, hu, π, rfl⟩ := hL
  exact ⟨u, hu, σ.trans π, rfl⟩

lemma limit_permute (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (h : Tendsto R atTop (nhds L))
    (π : Equiv.Perm (Fin 4)) :
    Tendsto (fun n => (R n).submatrix π π) atTop (nhds (L.submatrix π π)) := by
  have hc : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.submatrix π π) := by
    fun_prop
  exact (hc.tendsto L).comp h

lemma fixed_unpermute (R : Matrix (Fin 4) (Fin 4) ℝ) (π : Equiv.Perm (Fin 4))
    (h : pearson (R.submatrix π π) = R.submatrix π π) : pearson R = R := by
  rw [pearson_permute] at h
  ext i j
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (π.symm i) (π.symm j)) h

lemma identical_nonzero_excludes_family
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (hlim : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A)
    (v₀ : Fin 4 → ℝ) (hY₀ : AreGramVectors (R 0) (identicalStateRows v₀))
    (hy₀ : 0 < v₀ 1) (ht₀ : v₀ 3 < 0) (hc₀ : 0 < v₀ 0*v₀ 3-v₀ 1*v₀ 2)
    (hm₀ : identicalMidpoint v₀ ≠ 0) : False := by
  obtain ⟨v, _, hY, hsur, hdiv⟩ :=
    identical_orbit_midpoint_diverges R hR hr v₀ hY₀ hy₀ ht₀ hc₀ hm₀
  apply uniform_growth_excludes_family R (fun n => identicalStateRows (v n)) L
    hY hlim hL (fun n => identicalMidpoint (v n)) (32 / (9 * Real.sqrt 6))
    three_line_uniform_constant_gt_one hdiv
  intro n
  have hv : (v n 0)^2 + (v n 1)^2 = 1 := by
    simpa [identicalStateRows, Fin.sum_univ_two] using (hY n).2 2
  have hw : (v n 2)^2 + (v n 3)^2 = 1 := by
    simpa [identicalStateRows, Fin.sum_univ_two] using (hY n).2 3
  exact identical_midpoint_uniform_growth (v n) hv hw (hsur n).1 (hsur n).2.1 (hsur n).2.2

lemma opposite_excludes_family
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (hlim : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A)
    (v₀ : Fin 4 → ℝ) (hY₀ : AreGramVectors (R 0) (oppositeStateRows v₀))
    (hy₀ : v₀ 1 ≠ 0) (ht₀ : v₀ 3 ≠ 0) (hD₀ : 0 < oppositeCotSq v₀) : False := by
  obtain ⟨v, _, hY, _, hdiv⟩ :=
    opposite_orbit_cotangent_diverges R hR hr v₀ hY₀ hy₀ ht₀ hD₀
  obtain ⟨φ, c, hφ, _, hS⟩ :=
    scalar_scatter_subsequence R (fun n => oppositeStateRows (v n)) L hY hlim hL
  have h0 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS 0) 0
  have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS 1) 1
  have ht : Tendsto (fun n => gramScatter (oppositeStateRows (v (φ n))) 0 0 -
      gramScatter (oppositeStateRows (v (φ n))) 1 1) atTop (nhds 0) := by
    simpa using h0.sub h1
  have hb : ∀ᶠ n in atTop, (1 / 8 : ℝ) ≤
      gramScatter (oppositeStateRows (v (φ n))) 0 0 -
      gramScatter (oppositeStateRows (v (φ n))) 1 1 := by
    filter_upwards [(hdiv.comp hφ.tendsto_atTop).eventually_ge_atTop 1] with n hn
    have hv : (v (φ n) 0)^2 + (v (φ n) 1)^2 = 1 := by
      simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_two] using (hY (φ n)).2 2
    have hw : (v (φ n) 2)^2 + (v (φ n) 3)^2 = 1 := by
      simpa [oppositeStateRows, oppositePairRows, Fin.sum_univ_two] using (hY (φ n)).2 3
    have hh := cotangent_difference_coordinate_lower _ _ _ _ hv hw
    change 1 ≤ (v (φ n) 0 / v (φ n) 1 - v (φ n) 2 / v (φ n) 3) ^ 2 at hn
    have hcoords : (1 / 4 : ℝ) ≤ (v (φ n) 0)^2 + (v (φ n) 2)^2 := by
      apply le_trans (le_min (by linarith : (1 / 4 : ℝ) ≤
        (v (φ n) 0 / v (φ n) 1 - v (φ n) 2 / v (φ n) 3)^2 / 4) (by norm_num)) hh
    have hC := (opposite_pair_scatter_bounds _ _ _ _ hv hw).2
    simp only [oppositeStateRows, opposite_pair_scatter]
    change (1 / 8 : ℝ) ≤
      (2 + ((v (φ n) 0)^2 + (v (φ n) 2)^2)/2 + (v (φ n) 0-v (φ n) 2)^2/4) -
      (((v (φ n) 1)^2 + (v (φ n) 3)^2) - (v (φ n) 1+v (φ n) 3)^2/4)
    nlinarith [sq_nonneg (v (φ n) 0-v (φ n) 2)]
  have hbad : (1 / 8 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht hb
  norm_num at hbad

lemma positive_skew_excludes_family
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank = 2) (z₀ p d₀ : ℝ)
    (hp : 1 < p) (hz₀ : 0 < z₀) (hd₀ : 0 < d₀)
    (hinit : AreGramVectors (R 0) (FourLines.fourRows z₀ p d₀)) :
    ∀ L, Tendsto R atTop (nhds L) → L ∈ FPC.A → False := by
  intro L hlim hL
  let step : ℝ × ℝ → ℝ × ℝ := fun v =>
    let S := gramScatter (FourLines.fourRows v.1 p v.2)
    ((S 0 0*v.1 + S 0 1)/Real.sqrt S.det, S 0 0*v.2/Real.sqrt S.det)
  let v : ℕ → ℝ × ℝ := fun n => (step^[n]) (z₀,d₀)
  have hv0 : v 0 = (z₀,d₀) := rfl
  have hvstep : ∀ n, v (n+1) = step (v n) := fun n => Function.iterate_succ_apply' _ _ _
  let z : ℕ → ℝ := fun n => (v n).1
  let d : ℕ → ℝ := fun n => (v n).2
  have hzstep (n : ℕ) : z (n+1) =
      (gramScatter (FourLines.fourRows (z n) p (d n)) 0 0*z n +
       gramScatter (FourLines.fourRows (z n) p (d n)) 0 1) /
       Real.sqrt (gramScatter (FourLines.fourRows (z n) p (d n))).det := by
    change (v (n+1)).1 = _
    rw [hvstep]
  have hdstep (n : ℕ) : d (n+1) =
      gramScatter (FourLines.fourRows (z n) p (d n)) 0 0*d n /
       Real.sqrt (gramScatter (FourLines.fourRows (z n) p (d n))).det := by
    change (v (n+1)).2 = _
    rw [hvstep]
  have hinv : ∀ n, 0 < d n ∧ AreGramVectors (R n) (FourLines.fourRows (z n) p (d n)) := by
    intro n
    induction n with
    | zero => exact ⟨hd₀,hinit⟩
    | succ n ih =>
      have hpos := scatter_posDef_of_next_rank_two (R n) _ ih.2 (by rw [← hR.2]; exact hr (n+1))
      constructor
      · rw [hdstep]
        exact div_pos (mul_pos hpos.diag_pos ih.1) (Real.sqrt_pos.mpr hpos.det_pos)
      · rw [hR.2, hzstep, hdstep]
        exact FourLines.fourRows_pearson_update (R n) (hR.1 n) (z n) p (d n) ih.2 hpos.det_pos
  have hdet (n : ℕ) : 0 < (gramScatter (FourLines.fourRows (z n) p (d n))).det :=
    (scatter_posDef_of_next_rank_two (R n) _ (hinv n).2 (by rw [← hR.2]; exact hr (n+1))).det_pos
  let K : ℝ := 1 + 1 / 4 * ((p - 1) / (p + 1)) ^ 2
  have hK : 1 < K := by
    have hq : 0 < ((p - 1) / (p + 1)) ^ 2 := by positivity
    dsimp [K]
    linarith
  have hz : ∀ n, 0 < z n := by
    intro n
    induction n with
    | zero => exact hz₀
    | succ n ih =>
      have hb := FourLines.fourRows_skew_growth_of_pos (z n) p (d n)
        hp ih (hinv n).1 (hdet n)
      rw [← hzstep n] at hb
      have hg := (le_div_iff₀ ih).mp hb
      exact lt_of_lt_of_le (mul_pos (by linarith : 0 < K) ih) hg
  have hgrow : ∀ n, K * z n ≤ z (n + 1) := by
    intro n
    have hb := FourLines.fourRows_skew_growth_of_pos (z n) p (d n)
      hp (hz n) (hinv n).1 (hdet n)
    rw [← hzstep n] at hb
    exact (le_div_iff₀ (hz n)).mp hb
  have hdiv := FourLines.skew_tendsto_atTop p z hp hz₀ hgrow
  apply uniform_growth_excludes_family R (fun n => FourLines.fourRows (z n) p (d n))
    L (fun n => (hinv n).2) hlim hL z K hK
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hdiv)
  intro n
  have hh := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ K) (hz n).le) (hgrow n) 2
  simpa only [mul_pow, hzstep] using hh

lemma nonzero_skew_excludes_family
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (hlim : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A)
    (z p d : ℝ) (hp : 1 < p) (hz : z ≠ 0) (hd : 0 < d)
    (hY : AreGramVectors (R 0) (FourLines.fourRows z p d)) : False := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hinit : AreGramVectors ((R 0).submatrix pairedSwap pairedSwap)
        (FourLines.fourRows (-z) p d) := by
      refine ⟨?_, FourLines.fourRows_unit _ _ _⟩
      rw [hY.1, fourRows_neg_skew_gram]
    apply positive_skew_excludes_family
      (fun n => (R n).submatrix pairedSwap pairedSwap)
      (legal_permute R hR pairedSwap)
      (fun n => by simpa only [Matrix.rank_submatrix] using hr n)
      (-z) p d hp (neg_pos.mpr hneg) hd hinit (L.submatrix pairedSwap pairedSwap)
      (limit_permute R L hlim pairedSwap) (family_permute L hL pairedSwap)
  · exact positive_skew_excludes_family R hR hr z p d hp hpos hd hY L hlim hL

open FixedPoints.Proofs.GC4.boundary_principle in
lemma two_line_initial_stationary
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hr : ∀ n, (R n).rank = 2)
    (hlim : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors (R 0) Y)
    (ℓ₁ ℓ₂ : Submodule ℝ (Fin 2 → ℝ))
    (h₁ : IsPlanarLine ℓ₁) (h₂ : IsPlanarLine ℓ₂)
    (hall : ∀ i, Y i ∈ ℓ₁ ∨ Y i ∈ ℓ₂) : pearson (R 0) = R 0 := by
  classical
  obtain ⟨hLnat, hLfix, hLrank⟩ :=
    (FixedPoints.GC4.other_fixed_points_rank_at_most_two L).1 hL
  have nonsign (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.rank = 2) :
      M ∉ SignFixed := by
    intro hsign
    have hs := (FixedPoints.GC4.other_fixed_points_rank_at_most_two M).2.2 hsign
    omega
  let K : Set (Matrix (Fin 4) (Fin 4) ℝ) := insert L (Set.range R)
  have hclosed : IsClosed K := hlim.isCompact_insert_range.isClosed
  have hnat : ∀ M ∈ K, NaturalDomain M := by
    intro M hM
    rcases hM with rfl | ⟨n, rfl⟩
    · exact hLnat
    · exact hR.1 n
  have hns : ∀ M ∈ K, M ∉ SignFixed := by
    intro M hM
    rcases hM with rfl | ⟨n, rfl⟩
    · exact nonsign _ hLrank
    · exact nonsign (R n) (hr n)
  have hf : Set.MapsTo pearson K K := by
    intro M hM
    rcases hM with rfl | ⟨n, rfl⟩
    · exact Or.inl hLfix
    · exact Or.inr ⟨n + 1, hR.2 n⟩
  obtain ⟨g, s, c, hg, hcl, hcu, heq⟩ :=
    two_line_encoding (R 0) Y hY ℓ₁ ℓ₂ h₁ h₂ hall
      (hR.1 0).2.2 (nonsign (R 0) (hr 0))
  have hc : c ∈ parameters K g s := by
    refine ⟨⟨hcl.le, hcu.le⟩, ?_⟩
    change liftMat g s c ∈ K
    rw [← heq]
    exact Or.inr ⟨0, rfl⟩
  have hcnext := parameters_forward K hnat hf g s hg hc
  have hceq := signature_subsingleton K hclosed hnat hns hf g s hg hcnext hc
  rw [heq, lift_pearson g s c hg (hnat _ hc.2), hceq]


lemma reflection_rows_zero_rank_le_one :
    (Reflection.rows 0 0 * (Reflection.rows 0 0)ᵀ).rank ≤ 1 := by
  have he : Reflection.rows 0 0 * (Reflection.rows 0 0)ᵀ =
      Matrix.vecMulVec (![1, -1, 1, -1] : Fin 4 → ℝ) ![1, -1, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Reflection.rows, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

lemma reflection_rows_one_rank_le_one :
    (Reflection.rows 1 1 * (Reflection.rows 1 1)ᵀ).rank ≤ 1 := by
  have he : Reflection.rows 1 1 * (Reflection.rows 1 1)ᵀ =
      Matrix.vecMulVec (![1, 1, -1, -1] : Fin 4 → ℝ) ![1, 1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Reflection.rows, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

lemma reflection_rows_no_return
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hlim : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A)
    (u v : ℝ) (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (hY : AreGramVectors (R 0) (Reflection.rows u v)) : pearson (R 0) = R 0 := by
  have hLrank := ((FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 L hL).1
  have hb := Reflection.orbit_bounds u v hu hv
  have hgram : ∀ n, AreGramVectors (R n)
      (Reflection.rows (Reflection.orbit u v n).1 (Reflection.orbit u v n).2) := by
    intro n
    induction n with
    | zero => exact hY
    | succ n ih =>
      rw [hR.2]
      exact Reflection.rows_pearson_update (R n) (hR.1 n) _ _ (hb n).1 (hb n).2 ih
  have heq : R = fun n => Reflection.rows (Reflection.orbit u v n).1
      (Reflection.orbit u v n).2 *
      (Reflection.rows (Reflection.orbit u v n).1 (Reflection.orbit u v n).2)ᵀ :=
    funext (fun n => (hgram n).1)
  have hru : ∀ n, Reflection.residual (Reflection.orbit u v n).1
      (Reflection.orbit u v n).2 (Reflection.orbit u v (n + 1)).1 = 0 := by
    intro n
    exact (Reflection.next_spec _ _ (hb n).1 (hb n).2).2.2
  have hrv : ∀ n, Reflection.residual (Reflection.orbit u v n).2
      (Reflection.orbit u v n).1 (Reflection.orbit u v (n + 1)).2 = 0 := by
    intro n
    exact (Reflection.next_spec _ _ (hb n).2 (hb n).1).2.2
  rcases lt_trichotomy (Reflection.gap u v) 0 with hg | hg | hg
  · obtain ⟨hU, hV⟩ := Reflection.decreasing_orbit_tends_zero
      (fun n => (Reflection.orbit u v n).1) (fun n => (Reflection.orbit u v n).2)
      (fun n => (hb n).1) (fun n => (hb n).2) hru hrv hg
    have ht := Reflection.rows_gram_tendsto _ _ 0 0 hU hV
    rw [← heq] at ht
    have hLeq := tendsto_nhds_unique hlim ht
    have hle := reflection_rows_zero_rank_le_one
    rw [← hLeq, hLrank] at hle
    omega
  · exact Reflection.zero_gap_fixed (R 0) (hR.1 0) u v hu hv hY hg
  · obtain ⟨hU, hV⟩ := Reflection.increasing_orbit_tends_one
      (fun n => (Reflection.orbit u v n).1) (fun n => (Reflection.orbit u v n).2)
      (fun n => (hb n).1) (fun n => (hb n).2) hru hrv hg
    have ht := Reflection.rows_gram_tendsto _ _ 1 1 hU hV
    rw [← heq] at ht
    have hLeq := tendsto_nhds_unique hlim ht
    have hle := reflection_rows_one_rank_le_one
    rw [← hLeq, hLrank] at hle
    omega

lemma reflectionGram_zero_not_family : reflectionGram 0 ∉ FPC.A := by
  intro hL
  have heq := ((FixedPoints.FPC.rank_cardinality_continuous_family
    (by norm_num)).2 (reflectionGram 0) hL).2.2.2
  have h := heq 0 2
  rw [reflection_rowLen 0 (by norm_num)] at h
  norm_num at h
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

lemma reflectionGram_one_rank_le_one : (reflectionGram 1).rank ≤ 1 := by
  have he : reflectionGram 1 =
      Matrix.vecMulVec (![1, 1, -1, -1] : Fin 4 → ℝ) ![1, 1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [reflectionGram, Matrix.vecMulVec]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

lemma reflectionGram_no_return
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : IsLegalOrbit R) (hlim : Tendsto R atTop (nhds L)) (hL : L ∈ FPC.A)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hinit : R 0 = reflectionGram r₀) : pearson (R 0) = R 0 := by
  have hLrank := ((FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 L hL).1
  obtain ⟨r, hrinit, hrnext, hrpos, hrepr⟩ :=
    reflection_orbit_coordinates R r₀ hr₀ hR.2 hinit
  have heq : R = fun n => reflectionGram (r n) := funext hrepr
  rcases lt_trichotomy r₀ (1 / 3) with hl | he | hg
  · have ht := reflection_gram_sequence_tendsto_zero r hrnext (hrpos 0) (by rwa [hrinit])
    rw [← heq] at ht
    have hLeq := tendsto_nhds_unique hlim ht
    exact False.elim (reflectionGram_zero_not_family (hLeq ▸ hL))
  · rw [hinit, he, reflection_pearson _ (by norm_num), reflectionStep_third]
  · have ht := reflection_gram_sequence_tendsto_one r hrnext
      (by rwa [hrinit]) (by rwa [hrinit])
    rw [← heq] at ht
    have hLeq := tendsto_nhds_unique hlim ht
    have hle := reflectionGram_one_rank_le_one
    rw [← hLeq, hLrank] at hle
    omega


lemma family_scatter_lower (L : Matrix (Fin 4) (Fin 4) ℝ)
    (Z : Matrix (Fin 4) (Fin 2) ℝ) (hL : L ∈ FPC.A)
    (hZ : AreGramVectors L Z) (c : ℝ)
    (hS : gramScatter Z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    (16 / 9 : ℝ) ≤ c := by
  have heq : L * H 4 * L = c • L := by
    calc
      _ = Z * gramScatter Z * Zᵀ := by rw [hZ.1]; simp only [gramScatter, Matrix.mul_assoc]
      _ = c • L := by rw [hS, hZ.1]; simp
  have hd : L 0 0 = 1 := by
    rw [hZ.1]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hZ.2 0
  have hc : rowLenSq L 0 = c := by
    simp only [rowLenSq, heq, Matrix.smul_apply, smul_eq_mul, hd, mul_one]
  rcases hL with ⟨t, ht, π, rfl⟩
  have hb := FixedPoints.CFP.uniform_positive_denominator_bound t ht (π 0)
  rw [← hc]
  simpa only [rowLenSq,
    FixedPoints.Proofs.FPC.rank_cardinality_continuous_family.centered_perm,
    Matrix.submatrix_apply] using hb

lemma first_nonneg_excludes_family (L : Matrix (Fin 4) (Fin 4) ℝ)
    (Z : Matrix (Fin 4) (Fin 2) ℝ) (hL : L ∈ FPC.A)
    (hZ : AreGramVectors L Z) (hfirst : ∀ i, 0 ≤ Z i 0) : False := by
  obtain ⟨hr, hf, _, heq⟩ :=
    (FixedPoints.FPC.rank_cardinality_continuous_family (by norm_num)).2 L hL
  have hiso := FixedPoints.FPC.centered_isotropy_equal_length_fixed_points
    4 2 (by norm_num) (by norm_num) Z L hZ.2 hZ.1
  obtain ⟨c, hc, hsc⟩ := (hiso.2.2 (gram_rank_two L Z hZ hr)).mp ⟨hf, heq⟩
  change gramScatter Z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) at hsc
  have hlower := family_scatter_lower L Z hL hZ c hsc
  have hupper : ∀ i, Z i 0 ≤ 1 := by
    intro i
    have hu := hZ.2 i
    simp only [Fin.sum_univ_two] at hu
    nlinarith [sq_nonneg (Z i 1)]
  have hb := four_variance_upper (fun i => Z i 0) 0
    (fun i => ⟨hfirst i, hupper i⟩)
  have hc0 := congrArg (fun S : Matrix (Fin 2) (Fin 2) ℝ => S 0 0) hsc
  have hs : gramScatter Z 0 0 =
      (∑ i, Z i 0 ^ 2) - (∑ i, Z i 0) ^ 2 / 4 := by
    simp [gramScatter, H, onesMat, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Matrix.one_apply]
    ring
  rw [hs] at hc0
  simp at hc0
  norm_num at hb
  linarith

lemma rotate_separator (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors R Y)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 < Y i ⬝ᵥ u) :
    ∃ Z : Matrix (Fin 4) (Fin 2) ℝ,
      AreGramVectors R Z ∧ ∀ i, 0 < Z i 0 := by
  have hu0 : u ≠ 0 := by
    intro h
    simpa [h] using hu 0
  have hp : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    have hn : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra! h
      apply hu0
      ext j
      fin_cases j <;> simp [h]
    rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u 0), sq_nonneg (u 1)]
  let d := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hp
  have hd2 : d ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hp.le
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![u 0 / d, -u 1 / d; u 1 / d, u 0 / d]
  have hQ : Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · field_simp
      nlinarith
    · ring
    · ring
    · field_simp
      nlinarith
  refine ⟨Y * Q, gram_right_orthogonal R Y hY Q hQ, ?_⟩
  intro i
  have hi : (Y * Q) i 0 = (Y i ⬝ᵥ u) / d := by
    simp [Q, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    ring
  rw [hi]
  exact div_pos (hu i) hd

open scoped MatrixOrder in
lemma separator_step (R : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Matrix (Fin 4) (Fin 2) ℝ) (hY : AreGramVectors R Y)
    (hr : (pearson R).rank = 2)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 < Y i ⬝ᵥ u) :
    ∃ v : Fin 2 → ℝ,
      ∀ i, 0 < rownorm (Y * CFC.sqrt (gramScatter Y)) i ⬝ᵥ v := by
  let B := CFC.sqrt (gramScatter Y)
  have hi := posDef_sqrt_vecMul_injective (gramScatter Y)
    (scatter_posDef_of_next_rank_two R Y hY hr)
  have hunit : IsUnit B := Matrix.vecMul_injective_iff_isUnit.mp (by
    simpa only [B, Matrix.coe_vecMulLinear] using hi)
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit u
  refine ⟨v, ?_⟩
  intro i
  have he : (Y * B) i ⬝ᵥ v = Y i ⬝ᵥ u := by
    rw [← hv, Matrix.dotProduct_mulVec]
    rfl
  have hn : (Y * B) i ≠ 0 := by
    intro hz
    have ht := hu i
    rw [← he, hz, zero_dotProduct] at ht
    exact lt_irrefl 0 ht
  have hp : 0 < (Y * B) i ⬝ᵥ (Y * B) i :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => mul_self_nonneg _)) (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  change 0 < rownorm (Y * B) i ⬝ᵥ v
  rw [rownorm_row_smul, smul_dotProduct, he]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp)) (hu i)


open scoped MatrixOrder in
lemma halfplane_excludes_family
    (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hR : IsLegalOrbit R)
    (hr : ∀ n, (R n).rank = 2) (hlim : Tendsto R atTop (nhds L))
    (hL : L ∈ FPC.A) (X : Matrix (Fin 4) (Fin 2) ℝ)
    (hX : AreGramVectors (R 0) X)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 < X i ⬝ᵥ u) : False := by
  classical
  have hex : ∀ n, ∃ Y : Matrix (Fin 4) (Fin 2) ℝ,
      AreGramVectors (R n) Y ∧ ∃ v : Fin 2 → ℝ, ∀ i, 0 < Y i ⬝ᵥ v := by
    intro n
    induction n with
    | zero => exact ⟨X, hX, u, hu⟩
    | succ n ih =>
      obtain ⟨Y, hY, v, hv⟩ := ih
      refine ⟨rownorm (Y * CFC.sqrt (gramScatter Y)), ?_, ?_⟩
      · rw [hR.2]
        exact FixedPoints.GC4.row_transformation_under_pearson_map 2 (R n) Y (hR.1 n) hY
      · exact separator_step (R n) Y hY (by rw [← hR.2]; exact hr (n+1)) v hv
  have hex' : ∀ n, ∃ Y : Matrix (Fin 4) (Fin 2) ℝ,
      AreGramVectors (R n) Y ∧ ∀ i, 0 < Y i 0 := by
    intro n
    obtain ⟨Y, hY, v, hv⟩ := hex n
    exact rotate_separator (R n) Y hY v hv
  choose Y hY hfirst using hex'
  have hbox : ∀ n, Y n ∈ Set.Icc
      (fun (_ : Fin 4) (_ : Fin 2) => (-1 : ℝ))
      (fun (_ : Fin 4) (_ : Fin 2) => (1 : ℝ)) := by
    intro n
    have hb (i : Fin 4) (j : Fin 2) : -1 ≤ Y n i j ∧ Y n i j ≤ 1 := by
      have hu := (hY n).2 i
      have hs : Y n i j ^ 2 ≤ ∑ k, Y n i k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      constructor <;> nlinarith
    exact ⟨fun i j => (hb i j).1, fun i j => (hb i j).2⟩
  let : FirstCountableTopology (Matrix (Fin 4) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 2 → ℝ))
  have hcompact : IsCompact (Set.Icc (fun (_ : Fin 4) (_ : Fin 2) => (-1 : ℝ))
      (fun (_ : Fin 4) (_ : Fin 2) => (1 : ℝ))) := isCompact_Icc
  obtain ⟨Z, _, φ, hφ, hZ⟩ := hcompact.tendsto_subseq hbox
  have hg : AreGramVectors L Z :=
    gram_limit (R ∘ φ) (Y ∘ φ) L Z (fun n => hY (φ n))
      (hlim.comp hφ.tendsto_atTop) hZ
  apply first_nonneg_excludes_family L Z hL hg
  intro i
  have ht := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hZ i) 0
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n => (hfirst (φ n) i).le)

theorem solution :
    ∀ (R : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
  (L : Matrix (Fin 4) (Fin 4) ℝ),
  GC4.IsLegalOrbit R →
  (∀ k : ℕ, (R k).rank ≤ 2) →
  Tendsto R atTop (nhds L) →
  L ∈ FPC.A →
  R 0 ∈ FixedPointSet 4 := by
  classical
  intro R L hR hr hlim hL
  have htwo := orbit_rank_two R L hR hr hlim hL
  apply fixed_of_pearson (R 0) (hR.1 0)
  obtain ⟨X, hX⟩ := FixedPoints.GC4.planar_representation_rank_at_most_two
    (R 0) ⟨(hR.1 0).1, (hR.1 0).2.1⟩ (hr 0)
  by_cases hlines : ∃ ℓ₁ ℓ₂ : Submodule ℝ (Fin 2 → ℝ),
      IsPlanarLine ℓ₁ ∧ IsPlanarLine ℓ₂ ∧ ∀ i, X i ∈ ℓ₁ ∨ X i ∈ ℓ₂
  · obtain ⟨ℓ₁, ℓ₂, h₁, h₂, hall⟩ := hlines
    exact two_line_initial_stationary R L hR htwo hlim hL X hX ℓ₁ ℓ₂ h₁ h₂ hall
  by_cases hsep : ∃ u : Fin 2 → ℝ, ∀ i, 0 < X i ⬝ᵥ u
  · obtain ⟨u, hu⟩ := hsep
    exact (halfplane_excludes_family R L hR htwo hlim hL X hX u hu).elim
  by_cases hdist : ∀ i j : Fin 4, i ≠ j →
      Submodule.span ℝ {X i} ≠ Submodule.span ℝ {X j}
  · obtain ⟨π, p, z, d, hp, hd, hY⟩ := four_lines_initial_fourRows
      (R 0) X hX hdist hsep
    let Q : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (R n).submatrix π π
    have hQ : IsLegalOrbit Q := legal_permute R hR π
    have hQr (n : ℕ) : (Q n).rank = 2 := by
      dsimp [Q]
      rw [Matrix.rank_submatrix, htwo]
    have hQl : Tendsto Q atTop (nhds (L.submatrix π π)) := limit_permute R L hlim π
    have hLa := family_permute L hL π
    apply fixed_unpermute (R 0) π
    by_cases hz : z = 0
    · subst z
      rw [FourLines.fourRows_zero_eq_reflection] at hY
      exact reflection_rows_no_return Q (L.submatrix π π) hQ hQl hLa _ _
        (Reflection.latitudeFromSlope_bounds (p * d) (mul_pos (by linarith) hd))
        (Reflection.latitudeFromSlope_bounds d hd) hY
    · exact (nonzero_skew_excludes_family Q (L.submatrix π π) hQ hQr hQl hLa
        z p d hp hz hd hY).elim
  obtain ⟨π, hpair, h02, h03, h23⟩ := repeated_line_permutation X hX.2 hlines hdist
  let Q : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun n => (R n).submatrix π π
  let Y : Matrix (Fin 4) (Fin 2) ℝ := X.submatrix π id
  have hQ : IsLegalOrbit Q := legal_permute R hR π
  have hY : AreGramVectors (Q 0) Y := gram_permute (R 0) X hX π
  have hQr (n : ℕ) : (Q n).rank = 2 := by
    dsimp [Q]
    rw [Matrix.rank_submatrix, htwo]
  have hQl : Tendsto Q atTop (nhds (L.submatrix π π)) := limit_permute R L hlim π
  have hLa := family_permute L hL π
  have hc02 : planarCross (Y 0) (Y 2) ≠ 0 := h02
  have hc03 : planarCross (Y 0) (Y 3) ≠ 0 := h03
  have hc23 : planarCross (Y 2) (Y 3) ≠ 0 := h23
  apply fixed_unpermute (R 0) π
  rcases hpair with heq | hop
  · have hsame : Y 1 = Y 0 := heq
    have hsepY : ¬ ∃ u : Fin 2 → ℝ, ∀ i, 0 < Y i ⬝ᵥ u := by
      rintro ⟨u, hu⟩
      apply hsep
      refine ⟨u, ?_⟩
      intro i
      simpa [Y, Matrix.submatrix_apply] using hu (π.symm i)
    obtain ⟨v, hv, hy, ht, hcross⟩ := identical_pair_canonical_coordinates
      (Q 0) Y hY hsame hc02 hc03 hc23 hsepY
    by_cases hm : identicalMidpoint v = 0
    · obtain ⟨r, hr0, hr1, hrep⟩ := identical_midpoint_zero_reflection
        (Q 0) v hv hy ht hcross hm
      exact reflectionGram_no_return Q (L.submatrix π π) hQ hQl hLa r hr0 hr1 hrep
    · exact (identical_nonzero_excludes_family Q (L.submatrix π π)
        hQ hQr hQl hLa v hv hy ht hcross hm).elim
  · have hopp : Y 1 = -Y 0 := hop
    obtain ⟨v, hv, hy, ht, hD⟩ := opposite_pair_canonical_coordinates
      (Q 0) Y hY hopp hc02 hc03 hc23
    exact (opposite_excludes_family Q (L.submatrix π π) hQ hQr hQl hLa v hv hy ht hD).elim

end FixedPoints.Proofs.GC4.no_nonstationary_return_c
