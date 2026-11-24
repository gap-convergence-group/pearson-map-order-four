import FixedPoints.Defs
import FixedPoints.Cards.CFP.C
import FixedPoints.Cards.CFP.CorrelationMatrices
import FixedPoints.Cards.D
import FixedPoints.Cards.FPC.A
import FixedPoints.Cards.FPC.cStar
import FixedPoints.Cards.FPC.Orb
import FixedPoints.Cards.FPC.Q
import FixedPoints.Cards.FPC.T
import FixedPoints.Cards.FPC.U
import FixedPoints.Cards.FPC.V
import FixedPoints.Cards.FPC.W
import FixedPoints.Cards.GC4.allOnesMatrix
import FixedPoints.Cards.GC4.antipodalMax
import FixedPoints.Cards.GC4.antipodalSector
import FixedPoints.Cards.GC4.ApproachesLowerDimBoundary
import FixedPoints.Cards.GC4.AreGramVectors
import FixedPoints.Cards.GC4.clusterSet
import FixedPoints.Cards.GC4.coordDomain
import FixedPoints.Cards.GC4.coordMap
import FixedPoints.Cards.GC4.corrOfVec
import FixedPoints.Cards.GC4.curveC
import FixedPoints.Cards.GC4.gramOf
import FixedPoints.Cards.GC4.gramScatter
import FixedPoints.Cards.GC4.HasMixedSignKernel
import FixedPoints.Cards.GC4.HasNonnegKernelRelation
import FixedPoints.Cards.GC4.HasPositiveSupport
import FixedPoints.Cards.GC4.hullDist
import FixedPoints.Cards.GC4.IsLegalOrbit
import FixedPoints.Cards.GC4.IsMixedSign
import FixedPoints.Cards.GC4.isolatedFixedPoints
import FixedPoints.Cards.GC4.IsPlanarLine
import FixedPoints.Cards.GC4.IsPlanarMetric
import FixedPoints.Cards.GC4.IsRegularSimplexMatrix
import FixedPoints.Cards.GC4.IsSignTrap
import FixedPoints.Cards.GC4.IsSimplexMetric
import FixedPoints.Cards.GC4.IsSquareConfig
import FixedPoints.Cards.GC4.IsStationary
import FixedPoints.Cards.GC4.K4
import FixedPoints.Cards.GC4.mu
import FixedPoints.Cards.GC4.nu
import FixedPoints.Cards.GC4.rankTwoFixedSets
import FixedPoints.Cards.GC4.relabel
import FixedPoints.Cards.GC4.rownorm
import FixedPoints.Cards.GC4.schurChart
import FixedPoints.Cards.GC4.schurEntries
import FixedPoints.Cards.GC4.SignFixed
import FixedPoints.Cards.GC4.supportThreeVolume
import FixedPoints.Cards.H
import FixedPoints.Cards.NaturalDomain
import FixedPoints.Cards.rowLen
import FixedPoints.Cards.rowLenSq
import FixedPoints.FPCDefs
import FixedPoints.GC4Coords
import FixedPoints.GC4Defs
import FixedPoints.Cards.GC4.center_stable_lipschitz_graph
import FixedPoints.Cards.GC4.cutoff_nonlinear_terms
import FixedPoints.Cards.GC4.spectra_on_rank_three_stratum
import FixedPoints.Cards.GC4.rank_three_stratum_regular_level_set
import FixedPoints.Helpers.N4.Iterate
import FixedPoints.Helpers.N4.EigenTeacher
import FixedPoints.Helpers.N4.RetainedGraphTeacher

/-!
# Retained points near P, Q and T lie on a Lipschitz graph (the manuscript's route)

At a fixed point `v₀` of type `P`, `Q` or `T` the derivative of `GC4.coordMap` is diagonal in an
explicit eigenbasis `B` (`N4EigenTeacher.eigen_data`): one eigenvalue `0` for the direction across
the rank-three stratum and five nonzero eigenvalues of modulus `≠ 1`, `u` of them expanding
(`u = 3, 4, 5`). The map is hyperbolic in the sense of the manuscript (L3952–L3975).

The Lyapunov–Perron construction (L4093–L4188) is applied in the coordinates `B`, with the
direction of eigenvalue `0` on the contracting side (`N4RetainedGraphTeacher`):

* the card `GC4.cutoff_nonlinear_terms` (G3) makes the nonlinear terms globally `δ`-Lipschitz on a
  neighbourhood (the coordinates are already adapted to the diagonal linear parts, so the adapted
  norms of the card `GC4.adapted_norms` are the sup norm);
* the card `GC4.center_stable_lipschitz_graph` (G1) puts every retained orbit on the graph of a
  Lipschitz map of the non-expanding coordinates;
* the derivative of `det ∘ corrOfVec` is nonzero (card `GC4.rank_three_stratum_regular_level_set`)
  and vanishes on the range of the derivative (card `GC4.spectra_on_rank_three_stratum`), so it is a
  nonzero multiple of the coordinate of eigenvalue `0`; on `det = 0` that coordinate is controlled by
  the `5 - u` contracting ones.
-/

namespace FixedPoints.Proofs.GC4.retained_rank_three_lipschitz_graph

open Matrix FixedPoints FixedPoints.GC4

theorem solution :
    ∀ (N : Matrix (Fin 4) (Fin 4) ℝ) (u : ℕ),
  ((N ∈ FPC.Orb FPC.V ∧ u = 3) ∨
    (N ∈ FPC.Orb FPC.U ∧ u = 4) ∨
    (N = FPC.T ∧ u = 5)) →
  ∃ (W : Set (Fin 6 → ℝ)) (v₀ : Fin 6 → ℝ) (B : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ))
    (lam : Fin 6 → ℝ) (I J : Finset (Fin 6)) (K : ℝ),
    IsOpen W ∧
    W ⊆ GC4.coordDomain ∧
    v₀ ∈ W ∧
    N = GC4.corrOfVec v₀ ∧
    (∀ (z : Fin 6 → ℝ) (i : Fin 6),
      B (fderiv ℝ GC4.coordMap v₀ z) i = lam i * B z i) ∧
    I.card = u ∧
    (∀ i : Fin 6, i ∈ I ↔ 1 < |lam i|) ∧
    J.card = 5 - u ∧
    (∀ j ∈ J, 0 < |lam j| ∧ |lam j| < 1) ∧
    ∀ p ∈ W, ∀ q ∈ W,
      (GC4.corrOfVec p).det = 0 →
      (GC4.corrOfVec q).det = 0 →
      (∀ k : ℕ, GC4.coordMap^[k] p ∈ W) →
      (∀ k : ℕ, GC4.coordMap^[k] q ∈ W) →
      ∀ i : Fin 6, |p i - q i| ≤ K * ∑ j ∈ J, |B p j - B q j| := by
  classical
  intro N u hN
  -- Step (a): the hyperbolic splitting from the eigen data.
  obtain ⟨v, B, lam, I, hvN, hvdom, hdiag, hIcard, hIiff, hIc, h0, hne⟩ :=
    Helpers.N4EigenTeacher.eigen_data N u hN
  have horb : N ∈ FPC.Orb FPC.V ∨ N ∈ FPC.Orb FPC.U ∨ N = FPC.T :=
    hN.imp And.left (Or.imp And.left And.left)
  obtain ⟨hpsd, hrank, hpN, hGL, -⟩ := GC4.spectra_on_rank_three_stratum N v hvN horb
  obtain ⟨hdan, hdne, -⟩ :=
    GC4.rank_three_stratum_regular_level_set v (hvN ▸ hpsd) (hvN ▸ hrank)
  have hfix : coordMap v = v := by
    have h1 : coordMap v = Helpers.N4Spectra.offVec (pearson (corrOfVec v)) := rfl
    rw [h1, hvN, hpN, ← hvN]
    funext k
    fin_cases k <;> rfl
  have han : AnalyticAt ℝ coordMap v := Helpers.N4Iterate.coordMap_analytic v hvdom
  -- Steps (b) and (c): the cut-off, the Lyapunov–Perron graph and the constraint `det = 0`.
  obtain ⟨W, hWo, hvW, K, hK⟩ :=
    Helpers.N4RetainedGraphTeacher.retained_lipschitz_of_hyperbolic coordMap
      (fun z => (corrOfVec z).det) v (fderiv ℝ coordMap v)
      (fderiv ℝ (fun z : Fin 6 → ℝ => (corrOfVec z).det) v) B lam I 0
      hfix han.contDiffAt han.differentiableAt.hasFDerivAt hdiag (fun i hi => (hIiff i).1 hi)
      hIc h0 hne hdan.hasStrictFDerivAt hdne hGL
  have h0I : (0 : Fin 6) ∉ I := by
    intro h
    have := (hIiff 0).1 h
    rw [h0, abs_zero] at this
    linarith
  refine ⟨W ∩ coordDomain, v, B, lam, I, Iᶜ.erase 0, K,
    hWo.inter Helpers.N4Spectra.coordinate_domain_open, Set.inter_subset_right, ⟨hvW, hvdom⟩,
    hvN.symm, hdiag, hIcard, hIiff, ?_, ?_, ?_⟩
  · have hc : Iᶜ.card = 6 - u := by
      rw [Finset.card_compl, Fintype.card_fin, hIcard]
    rw [Finset.card_erase_of_mem (Finset.mem_compl.2 h0I), hc]
    omega
  · intro j hj
    obtain ⟨hj0, hjI⟩ := Finset.mem_erase.1 hj
    exact ⟨abs_pos.mpr (hne j hj0), hIc j (Finset.mem_compl.1 hjI)⟩
  · intro p hp q hq hdp hdq hpk hqk i
    exact hK p hp.1 q hq.1 hdp hdq (fun k => (hpk k).1) (fun k => (hqk k).1) i

end FixedPoints.Proofs.GC4.retained_rank_three_lipschitz_graph
