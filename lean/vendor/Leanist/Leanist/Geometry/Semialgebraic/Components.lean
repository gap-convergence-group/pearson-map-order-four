import Mathlib
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.Geometry.RealAlgebraic.SignInvariant

/-!
# Connected components of semialgebraic sets

`finite_connectedComponents_of_isSemialgebraic`: a semialgebraic subset of `ℝⁿ` has finitely many
connected components. Every semialgebraic set is a union of cells of a cylindrical algebraic
decomposition adapted to its defining polynomials (Tau Ceti, `TauCeti.exists_isCAD_signInvariant`);
there are finitely many cells and each is connected.
-/

open Set

namespace Leanist.Semialgebraic


/-- A set covered by finitely many preconnected subsets has finitely many connected components. -/
lemma finite_connectedComponents_of_finite_preconnected_cover
    {X : Type*} [TopologicalSpace X] {S : Set X} {𝒞 : Set (Set X)}
    (hfinite : 𝒞.Finite) (hconn : ∀ E ∈ 𝒞, IsPreconnected E)
    (hsubset : ∀ E ∈ 𝒞, E ⊆ S) (hcover : S ⊆ ⋃₀ 𝒞) :
    Finite (ConnectedComponents S) := by
  have hconn' (E : Set X) (hE : E ∈ 𝒞) :
      IsPreconnected ((Subtype.val : S → X) ⁻¹' E) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset]
    · exact hconn E hE
    · simpa only [Subtype.range_val] using hsubset E hE
  have hcomponents :
      (⋃ E ∈ 𝒞, ConnectedComponents.mk '' ((Subtype.val : S → X) ⁻¹' E)).Finite :=
    hfinite.biUnion fun E hE => Set.Subsingleton.finite <| by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [ConnectedComponents.coe_eq_coe']
      exact (hconn' E hE).subset_connectedComponent hy hx
  apply Finite.of_finite_univ
  refine hcomponents.subset ?_
  intro c _
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨E, hE, hx⟩ := hcover x.property
  exact Set.mem_biUnion hE ⟨x, hx, rfl⟩


theorem finite_connectedComponents_of_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : Finite (ConnectedComponents S) := by
  classical
  obtain ⟨m, p, Φ, rfl⟩ := hS.exists_eq_setOf_sign_eval
  obtain ⟨𝒞, h𝒞, hp⟩ := TauCeti.exists_isCAD_signInvariant (Finset.univ.image p)
  let S := {x | Φ fun i ↦ SignType.sign (MvPolynomial.eval x (p i))}
  have hadapted (E : Set (Fin n → ℝ)) (hE : E ∈ 𝒞) : E ⊆ S ∨ Disjoint E S :=
    TauCeti.subset_or_disjoint_setOf_sign
      (fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) E hE) Φ
  apply finite_connectedComponents_of_finite_preconnected_cover
    (𝒞 := {E ∈ 𝒞 | E ⊆ S})
  · exact h𝒞.finite.subset (sep_subset _ _)
  · intro E hE
    exact (h𝒞.isConnected hE.1).isPreconnected
  · intro E hE
    exact hE.2
  · intro x hx
    obtain ⟨E, hE, hxE⟩ :=
      mem_sUnion.1 (h𝒞.isPartition.sUnion_eq_univ ▸ mem_univ x)
    have hES : E ⊆ S :=
      (hadapted E hE).resolve_right fun hd ↦ disjoint_left.1 hd hxE hx
    exact mem_sUnion.2 ⟨E, ⟨hE, hES⟩, hxE⟩

end Leanist.Semialgebraic
