import FixedPoints.Base
import FixedPoints.Helpers.LyapunovPerron

/-!
# Proof of `center_stable_lipschitz_graph`

The Lyapunov–Perron argument of the manuscript: the operator `T_{v̄}` is a contraction with
constant `q` on the weighted sequence space `X_γ`, its fixed point `z(v̄)` depends
`1/(1-q)`-Lipschitz on `v̄`, `ψ(v̄) = y_0(v̄)`, and every bounded orbit (and each forward tail of
it) is a fixed point of `T_{v_0}`. See `FixedPoints.Helpers.LyapunovPerron`.
-/

open scoped NNReal

namespace FixedPoints.Proofs.GC4.center_stable_lipschitz_graph

open FixedPoints.Helpers.LyapunovPerron

theorem solution :
    ∀ {V Y : Type _}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (C : V →L[ℝ] V) (A : Y ≃L[ℝ] Y) (γ : ℝ) (δ : ℝ≥0)
      (f : V × Y → V) (g : V × Y → Y),
      1 < γ →
      ‖C‖ < γ →
      ‖(A.symm : Y →L[ℝ] Y)‖ < γ⁻¹ →
      LipschitzWith δ f → LipschitzWith δ g →
      f 0 = 0 → g 0 = 0 →
      (δ : ℝ) * max (1 / (γ - ‖C‖))
          (‖(A.symm : Y →L[ℝ] Y)‖ / (1 - γ * ‖(A.symm : Y →L[ℝ] Y)‖)) < 1 →
        ∃ ψ : V → Y, (∃ K : ℝ≥0, LipschitzWith K ψ) ∧ ψ 0 = 0 ∧
          ∀ z : ℕ → V × Y,
            Bornology.IsBounded (Set.range z) →
            (∀ k, (z (k + 1)).1 = C (z k).1 + f (z k) ∧
                  (z (k + 1)).2 = A (z k).2 + g (z k)) →
            ∀ k, (z k).2 = ψ (z k).1 := by
  intro V Y _ _ _ _ _ _ C A γ δ f g hγ hC hB hf hg hf0 hg0 hq
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have hγ0 : 0 < γ := lt_trans one_pos hγ
  have hγB : γ * ‖(A.symm : Y →L[ℝ] Y)‖ < 1 := by
    have := mul_lt_mul_of_pos_left hB hγ0
    rwa [mul_inv_cancel₀ hγ0.ne'] at this
  let d : Data V Y :=
    { C := C, B := (A.symm : Y →L[ℝ] Y), γ := γ, δ := δ, f := f, g := g, one_lt := hγ,
      normC_lt := hC, normB_lt := hγB, hf := hf, hg := hg, f0 := hf0, g0 := hg0, q_lt := hq }
  refine ⟨d.psi, ⟨_, d.psi_lipschitz⟩, d.psi_zero, fun z hz horb k => ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hz
  refine d.graph z (R := R) (fun j => hR _ (Set.mem_range_self j))
    (fun j => (horb j).1) (fun j => ?_) k
  change (z j).2 = (A.symm : Y →L[ℝ] Y) ((z (j + 1)).2 - g (z j))
  rw [(horb j).2, add_sub_cancel_right]
  simp

end FixedPoints.Proofs.GC4.center_stable_lipschitz_graph
