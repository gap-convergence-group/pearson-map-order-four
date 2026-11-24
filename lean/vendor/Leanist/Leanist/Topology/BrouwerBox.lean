import Leanist.Vendor.Econlib.Brouwer

/-!
# Brouwer's fixed-point theorem on a box

`brouwer_box`: a map that is continuous on the box `Set.Icc lo hi ⊆ ℝᵐ` and maps it into itself
has a fixed point in the box. This is the form used by applications that work with
`Fin m → ℝ` and `ContinuousOn` rather than with bundled continuous maps on a subtype.

It is a corollary of `brouwerFixedPoint` (vendored from danlyng/Econlib, see
`Leanist/Vendor/Econlib/README.md`), applied to the compact convex set `Set.Icc lo hi`.
-/

namespace Leanist

theorem brouwer_box (m : ℕ) (lo hi : Fin m → ℝ) (hle : lo ≤ hi)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (hf : ContinuousOn f (Set.Icc lo hi))
    (hmaps : Set.MapsTo f (Set.Icc lo hi) (Set.Icc lo hi)) :
    ∃ x ∈ Set.Icc lo hi, f x = x := by
  let g : C(Set.Icc lo hi, Set.Icc lo hi) :=
    ⟨fun x => ⟨f x, hmaps x.2⟩,
      (hf.comp_continuous continuous_subtype_val (fun x => x.2)).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwerFixedPoint (Set.Icc lo hi) (convex_Icc lo hi) isCompact_Icc
    (Set.nonempty_Icc.2 hle) g
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

end Leanist
