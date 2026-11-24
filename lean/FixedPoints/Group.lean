import FixedPoints.Defs

/-!
# Grouped data of the block normal form

Definitions and their basic lemmas only, fully proved (including `size_pos` and the block formulas of `R`). The two theorem statements of `thm:normal` (the normal-form iff and the existence of grouped data) are intentionally not here, because they are not proved yet.
Manuscript: `manuscript/fixed_points/general_fixed_points_en.tex`, `\label{thm:normal}` (lines 121-153).
-/

open Matrix

namespace FixedPoints

namespace Group

section Single

variable {n : ℕ}

/-- `t = ‖P𝟙‖²` (manuscript `t_a = ‖z_a‖²`, line 128), written like the existing cards.

Value when the manuscript's conditions fail: none of the three hazards occurs. No division, no
natural-number subtraction, and `n = 0` gives `0` (empty sum). `mean P ≥ 0` always
(`mean_nonneg`), so `√(mean P)` is never taken of a negative number.
Hypotheses a statement using `mean` must carry: none beyond the manuscript's own
(`P` orthogonal projection when the manuscript says so). -/
noncomputable def mean (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (P *ᵥ ones n) ⬝ᵥ (P *ᵥ ones n)

/-- `w = P𝟙 / √t` (manuscript line 131). The manuscript defines `w` only for `t > 0`.

Value when the manuscript's conditions fail (closed list, only these):
* division by zero: if `mean P = 0` then `dir P = 0` (`dir_of_mean_eq_zero`), which is a Lean
  placeholder and not a manuscript value;
* natural-number subtraction: none; `Fin n` indexing: the manuscript's coordinate `i = 1, …, n`
  is the Lean coordinate `i - 1 : Fin n` (0-based), `dir P i` is `(w)_i`.
Hypotheses a statement using `dir` must carry: `0 < mean P` whenever the manuscript's sentence
is about `w` (that is, whenever `a ∈ J`); otherwise the statement is about the placeholder `0`. -/
noncomputable def dir (P : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  (Real.sqrt (mean P))⁻¹ • (P *ᵥ ones n)

/-- `eq:localbalanced`: `α Pᵢᵢ = 1` for all `i`.

Value when the manuscript's conditions fail: no division, no subtraction; the predicate is
well defined for every `P` and `α`. `Fin` indexing: `i : Fin n` is 0-based.
Hypotheses a statement using it must carry: `0 < α` (manuscript `α_a = d_a² > 0`), `P` an
orthogonal projection of rank `≥ 1`, and `mean P = 0` (manuscript `a ∉ J`); without
`mean P = 0` the manuscript uses `LocalAxial` instead. -/
def LocalBalanced (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Prop :=
  ∀ i, α * P i i = 1

/-- `eq:localaxial`: `α (Pᵢᵢ - wᵢ²) + g wᵢ² = 1` for all `i`, with `g = G_aa`.

Value when the manuscript's conditions fail (closed list, only these):
* `mean P = 0`: `dir P = 0`, so the predicate is literally `LocalBalanced P α`
  (`localAxial_iff_localBalanced_of_mean_eq_zero`), not the manuscript's `eq:localaxial`;
* no natural-number subtraction; `Fin` indexing is 0-based.
Hypotheses a statement using it must carry: `0 < mean P` (manuscript `a ∈ J`), `0 < α`, `P` an
orthogonal projection of rank `≥ 1`; and, because `g` is a free scalar at this level, whatever
the manuscript says about `g` in that statement (`g = G_aa`, `g > α`, the trace relation, ...). -/
def LocalAxial (P : Matrix (Fin n) (Fin n) ℝ) (α g : ℝ) : Prop :=
  ∀ i, α * (P i i - dir P i ^ 2) + g * dir P i ^ 2 = 1

theorem mean_nonneg (P : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mean P := by
  unfold mean dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem dir_of_mean_eq_zero {P : Matrix (Fin n) (Fin n) ℝ} (h : mean P = 0) : dir P = 0 := by
  simp [dir, h]

theorem localAxial_iff_localBalanced_of_mean_eq_zero {P : Matrix (Fin n) (Fin n) ℝ}
    {α g : ℝ} (h : mean P = 0) : LocalAxial P α g ↔ LocalBalanced P α := by
  simp [LocalAxial, LocalBalanced, dir_of_mean_eq_zero h]

end Single

section ZeroExt

variable {m p : ℕ}

/-- The `p × m` matrix of the coordinate embedding `e`. Auxiliary for the rank lemma. -/
def embMat (e : Fin m → Fin p) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun k x => if k = e x then 1 else 0

theorem submatrix_eq_embMat (e : Fin m → Fin p) (P : Matrix (Fin p) (Fin p) ℝ) :
    P.submatrix e e = (embMat e)ᵀ * P * embMat e := by
  ext x y
  simp [embMat, Matrix.mul_apply, ite_mul, mul_ite]

theorem eq_embMat_of_supp (e : Fin m → Fin p) (he : Function.Injective e) (P : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ i j, P i j ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) :
    P = embMat e * P.submatrix e e * (embMat e)ᵀ := by
  ext k l
  by_cases hk : k ∈ Set.range e
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hk
      obtain ⟨y, rfl⟩ := hl
      simp [embMat, Matrix.mul_apply, he.eq_iff]
    · have h0 : P k l = 0 := by
        by_contra h; exact hl (hs _ _ h).2
      have : ∀ y, l ≠ e y := fun y hy => hl ⟨y, hy.symm⟩
      simp [embMat, Matrix.mul_apply, h0, this]
  · have h0 : P k l = 0 := by
      by_contra h; exact hk (hs _ _ h).1
    have : ∀ x, k ≠ e x := fun x hx => hk ⟨x, hx.symm⟩
    simp [embMat, Matrix.mul_apply, h0, this]

theorem submatrix_mul_self_of_supp (e : Fin m → Fin p) (he : Function.Injective e) (P : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ i j, P i j ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) (i j : Fin m) :
    (P.submatrix e e * P.submatrix e e) i j = (P * P) (e i) (e j) := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  apply Fintype.sum_of_injective e he
  · intro k hk
    by_cases h : P k (e j) = 0
    · simp [h]
    · exact absurd (hs _ _ h).1 hk
  · intro x; rfl

/-- The zero extension of an orthogonal projection restricts to an orthogonal projection. -/
theorem isOrthProj_submatrix (e : Fin m → Fin p) (he : Function.Injective e) (P : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ i j, P i j ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) (hP : IsOrthProj P) :
    IsOrthProj (P.submatrix e e) := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [submatrix_mul_self_of_supp e he P hs, hP.1]
    rfl
  · rw [Matrix.transpose_submatrix, hP.2]

/-- The restriction keeps the rank. -/
theorem rank_submatrix (e : Fin m → Fin p) (he : Function.Injective e) (P : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ i j, P i j ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) :
    (P.submatrix e e).rank = P.rank := by
  apply le_antisymm
  · rw [submatrix_eq_embMat e]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [eq_embMat_of_supp e he P hs]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem mulVec_ones_submatrix (e : Fin m → Fin p) (he : Function.Injective e) (P : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ i j, P i j ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) (x : Fin m) :
    (P.submatrix e e *ᵥ ones m) x = (P *ᵥ ones p) (e x) := by
  simp only [Matrix.mulVec, dotProduct, ones, mul_one, Matrix.submatrix_apply]
  apply Fintype.sum_of_injective e he
  · intro k hk
    by_cases h : P (e x) k = 0
    · exact h
    · exact absurd (hs _ _ h).2 hk
  · intro y; rfl

theorem mean_submatrix (e : Fin m → Fin p) (he : Function.Injective e) (P : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ i j, P i j ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) :
    mean (P.submatrix e e) = mean P := by
  unfold mean
  simp only [dotProduct, mulVec_ones_submatrix e he P hs]
  apply Fintype.sum_of_injective e he
  · intro k hk
    have : (P *ᵥ ones p) k = 0 := by
      simp only [Matrix.mulVec, dotProduct, ones, mul_one]
      apply Finset.sum_eq_zero
      intro l _
      by_contra h; exact hk (hs _ _ h).1
    simp [this]
  · intro x; rfl

theorem dir_submatrix (e : Fin m → Fin p) (he : Function.Injective e) (P : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ i j, P i j ≠ 0 → i ∈ Set.range e ∧ j ∈ Set.range e) (x : Fin m) :
    dir (P.submatrix e e) x = dir P (e x) := by
  simp [dir, mean_submatrix e he P hs, mulVec_ones_submatrix e he P hs]

end ZeroExt

/-- `P` vanishes outside `I_a = {i | grp i = a}`: the zero extension of a local projection.

Value when the manuscript's conditions fail: well defined for all inputs (no division,
no subtraction). If `I_a` is empty, `SupportedOn` says `P = 0`. -/
def SupportedOn {p s : ℕ} (grp : Fin p → Fin s) (a : Fin s)
    (P : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ i j, P i j ≠ 0 → grp i = a ∧ grp j = a

/-- Data of `thm:normal`: partition `grp`, projections `P a` (zero-extended), row lengths `d a`.

The structure itself imposes nothing: `grp` need not be onto `Fin s`, `P a` need not be a
projection, `d a` may be `≤ 0`. All manuscript hypotheses are in `Data.Valid`.
Every statement about `D : Data p` must carry `D.Valid` (or the statement is not about the
manuscript's object); `Fin p` / `Fin s` indexing is 0-based (manuscript groups `a = 1, …, s`). -/
structure Data (p : ℕ) where
  s : ℕ
  grp : Fin p → Fin s
  P : Fin s → Matrix (Fin p) (Fin p) ℝ
  d : Fin s → ℝ

namespace Data

variable {p : ℕ} (D : Data p)

/-- `n_a = |I_a|`.

Value when the manuscript's conditions fail: `0` if `grp` misses `a`. Under `D.Valid` this
cannot happen (`P a = 0` by `SupportedOn`, contradicting `1 ≤ rank`). No division, no
subtraction. Statements using `size` must carry `D.Valid`. -/
def size (a : Fin D.s) : ℕ := (Finset.univ.filter fun i => D.grp i = a).card

/-- Hypotheses of `thm:normal`: orthogonal projections of rank `≥ 1`, `d_a > 0`, `∑ t_a < p`.

These are exactly the four hypotheses of the theorem: (1) `IsOrthProj (P a)` (which says
`P*P = P` and `Pᵀ = P`), (2) `SupportedOn grp a (P a)` (the zero-extension convention, not a
manuscript hypothesis but the encoding of `P_a ∈ ℝ^{n_a × n_a}`), (3) `1 ≤ rank (P a)` as a
natural number, (4) `0 < d a` and `∑ a, mean (P a) < p`, the latter as a real inequality with
`p` cast to `ℝ`. No other condition is hidden here. `IsOrthProj` does not include `rank ≥ 1`;
that is clause (3). No division, no subtraction in this definition. -/
def Valid : Prop :=
  (∀ a, IsOrthProj (D.P a) ∧ SupportedOn D.grp a (D.P a) ∧ 1 ≤ (D.P a).rank) ∧
  (∀ a, 0 < D.d a) ∧ ∑ a, mean (D.P a) < p

/-- `J = {a | t_a > 0}`.

Value when the manuscript's conditions fail: none (well defined for all `D`). `mean ≥ 0`
always, so `a ∉ J ↔ mean (P a) = 0` (`not_mem_J_iff`). `J` may be empty; then `Fin J.card = Fin 0`
and every definition below indexed by `Fin J.card` is over the empty type, which matches the
manuscript's "if `J` is empty, omit all terms containing `G`". -/
noncomputable def J : Finset (Fin D.s) := Finset.univ.filter fun a => 0 < mean (D.P a)

/-- Increasing enumeration of `J`, so `Core.G` (indexed by `Fin m`) can be used with `m = |J|`.

The manuscript fixes no order on `J`; increasing group label is the Lean choice. `Fin` indexing
is 0-based. No division, no subtraction. Statements about `G` must be invariant under the
manuscript's ordering freedom or say which order they use. -/
noncomputable def coreEmb : Fin D.J.card ↪o Fin D.s := D.J.orderEmbOfFin rfl

/-- `t_a` for `a ∈ J`, in the `coreEmb` order. Values: all `> 0` by the definition of `J`;
no division, no subtraction. -/
noncomputable def coreT : Fin D.J.card → ℝ := fun k => mean (D.P (D.coreEmb k))

/-- `α_a = d_a²` for `a ∈ J`. Positive only under `D.Valid` (`0 < d a`); for `d a = 0` it is `0`,
for any real `d a ≠ 0` it is positive. Statements using it carry `D.Valid`. -/
noncomputable def coreAlpha : Fin D.J.card → ℝ := fun k => D.d (D.coreEmb k) ^ 2

/-- `n_a` for `a ∈ J`, as a real number (cast of `size`). No subtraction. -/
noncomputable def coreN : Fin D.J.card → ℝ := fun k => (D.size (D.coreEmb k) : ℝ)

/-- `r_a` for `a ∈ J`, as a real number (cast of the natural number `Matrix.rank`).
Statements that use `(r - 1)` (as in `Core.Normalized`) are real subtraction of the cast, not
natural-number subtraction. -/
noncomputable def coreRank : Fin D.J.card → ℝ := fun k => ((D.P (D.coreEmb k)).rank : ℝ)

/-- `G` of `eq:core`: `Core.G (K₀) (d²)` on the `J` coordinates.

Value when the manuscript's conditions fail (closed list, only these): `Core.G` returns `0`
unless `K₀` is positive definite and every `d²` is positive (see `Core.G`). Here `K₀ ≻ 0` needs
`∑ a, mean (D.P a) < p`, and `α > 0` needs `0 < D.d a`. So every statement using `coreG`,
`Gfull`, `R` or `LocalOK` must carry `D.Valid` (which contains both). No subtraction;
`Fin` indexing is 0-based. -/
noncomputable def coreG : Matrix (Fin D.J.card) (Fin D.J.card) ℝ :=
  Core.G (Core.K0 p D.coreT) D.coreAlpha

open Classical in
/-- `G_ab` for `a, b ∈ J`, and `0` otherwise (placeholder; the manuscript never uses it there).

Value when the manuscript's conditions fail (closed list, only these): (1) `a ∉ J` or `b ∉ J`:
`0`, a placeholder (`Gfull_of_not_mem_left`, `Gfull_of_not_mem_right`); (2) `D.Valid` fails:
`coreG` may be the `0` of `Core.G`. Statements about `Gfull a b` carry `D.Valid`, and
`a ∈ J`, `b ∈ J` unless the statement is about the placeholder. -/
noncomputable def Gfull (a b : Fin D.s) : ℝ :=
  if h : a ∈ D.J ∧ b ∈ D.J then
    D.coreG ((D.J.orderIsoOfFin rfl).symm ⟨a, h.1⟩) ((D.J.orderIsoOfFin rfl).symm ⟨b, h.2⟩)
  else 0

/-- Assembled matrix `R`: `eq:balancedblock`, `eq:axialblock`, `eq:crossblock`, zero otherwise.

Value when the manuscript's conditions fail: well defined for all `D`, but equals the
manuscript's `R` only under `D.Valid`. For `a ∉ J`, `dir = 0` gives `α_a P_a`
(`eq:balancedblock`); `Gfull a b = 0` outside `J × J` gives the zero cross blocks. The
equalities with the three block formulas rely on `SupportedOn` (inside `Valid`).
Statements using `R` carry `D.Valid`. -/
noncomputable def R : Matrix (Fin p) (Fin p) ℝ :=
  ∑ a, (D.d a ^ 2) • (D.P a - vecMulVec (Group.dir (D.P a)) (Group.dir (D.P a)))
    + ∑ a, ∑ b, D.Gfull a b • vecMulVec (Group.dir (D.P a)) (Group.dir (D.P b))

/-- Local conditions `eq:localbalanced` (`a ∉ J`) and `eq:localaxial` (`a ∈ J`) in one formula.

Value when the manuscript's conditions fail (closed list, only these): (1) `a ∉ J`:
`dir = 0` and `Gfull a a = 0`, so the formula is `d² * P i i = 1`, which is `eq:localbalanced`;
(2) `a ∈ J`: it is `eq:localaxial`; (3) `i ∉ I_a` is excluded by the quantifier `grp i = a →`
(without it, `P a i i = 0` makes the formula false). The equivalence with the two manuscript
equations stated on `localP` is `localOK_iff_local`. Statements using `LocalOK` carry `D.Valid`
(for `Gfull`) and the support clause of `Valid` (for `localOK_iff_local`). -/
def LocalOK : Prop :=
  ∀ a i, D.grp i = a →
    D.d a ^ 2 * (D.P a i i - Group.dir (D.P a) i ^ 2) + D.Gfull a a * Group.dir (D.P a) i ^ 2 = 1

/-- `D` is the normal form of `R`.

It is the conjunction `D.Valid ∧ D.R = R ∧ D.LocalOK`; no more. In particular it does not say
the `d a` are distinct (that is `GroupedByRowLength`). Value when conditions fail: a Prop,
no hazards beyond those of its three parts. -/
def Represents (R : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  D.Valid ∧ D.R = R ∧ D.LocalOK

/-- Grouping by distinct row length (`sec:normal`, lines 117-119; `cor:maxrank-local-reduction`).

It is the conjunction of `D.Represents R`, `Function.Injective D.d` and
`∀ a i, D.grp i = a → rowLen R i = D.d a`; no more.
Value when conditions fail (closed list, only these): `rowLen R i = √((R H R)_ii)` and
`Real.sqrt` of a negative number is `0` in Lean; this matters only if `R` is not positive
semidefinite-like, and then `rowLen R i = 0 ≠ d a` (since `0 < d a` under `Valid`) makes the
predicate false rather than wrong. Statements using it carry `R ∈ FixedPointSet p` when they
use properties of `R`, and any `p - 1`, `n - r` that appear in the statement carry `1 ≤ p`,
`r ≤ n` explicitly (they are natural-number subtractions, truncating at `0`). -/
def GroupedByRowLength (R : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  D.Represents R ∧ Function.Injective D.d ∧ ∀ a i, D.grp i = a → rowLen R i = D.d a

/-- Coordinates of group `a`, in increasing order: the relabeling `Fin n_a ↪ Fin p`.

The manuscript's "relabel as contiguous blocks" fixes no order inside a block; increasing order
is the Lean choice. `Fin` indexing is 0-based. If `size a = 0` the source type is `Fin 0`.
No division, no subtraction. Statements using it carry `D.Valid` for `size a ≥ 1`. -/
noncomputable def coords (a : Fin D.s) : Fin (D.size a) ↪o Fin p :=
  (Finset.univ.filter fun i => D.grp i = a).orderEmbOfFin rfl

/-- The manuscript's `n_a × n_a` local projection `P_a`.

Value when the manuscript's conditions fail: it is a principal submatrix of `D.P a` and is
always defined; it is an orthogonal projection of the same rank as `D.P a` only when
`SupportedOn D.grp a (D.P a)` holds (`isOrthProj_localP`, `rank_localP`), which `D.Valid`
contains. Statements using `localP` carry `D.Valid`. `Fin` indexing is 0-based. Statements
that specialize `size a` to a number `n` (`3`, `4`) go through `h : D.size a = n`, never `▸`. -/
noncomputable def localP (a : Fin D.s) : Matrix (Fin (D.size a)) (Fin (D.size a)) ℝ :=
  (D.P a).submatrix (D.coords a) (D.coords a)

/-- The principal block `R_aa` of a matrix `R`.

Always defined (a principal submatrix on `coords a`). Equals the manuscript's block
`eq:balancedblock` / `eq:axialblock` for `R = D.R` only under `D.Valid`. `Fin` indexing is
0-based; no division, no subtraction. -/
noncomputable def block (R : Matrix (Fin p) (Fin p) ℝ) (a : Fin D.s) :
    Matrix (Fin (D.size a)) (Fin (D.size a)) ℝ :=
  R.submatrix (D.coords a) (D.coords a)

theorem not_mem_J_iff (a : Fin D.s) : a ∉ D.J ↔ mean (D.P a) = 0 := by
  simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  exact ⟨fun h => le_antisymm h (mean_nonneg _), fun h => h.le⟩

theorem Gfull_of_not_mem_left {a : Fin D.s} (b : Fin D.s) (h : a ∉ D.J) : D.Gfull a b = 0 := by
  simp [Gfull, h]

theorem Gfull_of_not_mem_right (a : Fin D.s) {b : Fin D.s} (h : b ∉ D.J) : D.Gfull a b = 0 := by
  simp [Gfull, h]

theorem range_coords (a : Fin D.s) : Set.range (D.coords a) = {i | D.grp i = a} := by
  change Set.range ((Finset.univ.filter fun i => D.grp i = a).orderEmbOfFin
    (k := (Finset.univ.filter fun i => D.grp i = a).card) rfl) = _
  rw [Finset.range_orderEmbOfFin]
  ext i
  simp

theorem grp_coords (a : Fin D.s) (x : Fin (D.size a)) : D.grp (D.coords a x) = a := by
  have : D.coords a x ∈ Set.range (D.coords a) := ⟨x, rfl⟩
  rw [range_coords] at this
  exact this

theorem supp_range {a : Fin D.s} {P : Matrix (Fin p) (Fin p) ℝ} (hS : SupportedOn D.grp a P) :
    ∀ i j, P i j ≠ 0 → i ∈ Set.range (D.coords a) ∧ j ∈ Set.range (D.coords a) := by
  intro i j h
  rw [range_coords]
  exact hS i j h

/-- Zero extension preserves orthogonal projections: `localP` is `P_a` of the manuscript. -/
theorem isOrthProj_localP {a : Fin D.s} (hS : SupportedOn D.grp a (D.P a))
    (hP : IsOrthProj (D.P a)) : IsOrthProj (D.localP a) :=
  isOrthProj_submatrix (D.coords a) (D.coords a).injective (D.P a) (supp_range D hS) hP

/-- Zero extension preserves the rank. -/
theorem rank_localP {a : Fin D.s} (hS : SupportedOn D.grp a (D.P a)) :
    (D.localP a).rank = (D.P a).rank :=
  rank_submatrix (D.coords a) (D.coords a).injective (D.P a) (supp_range D hS)

/-- `LocalOK` is `eq:localbalanced` for `a ∉ J` and `eq:localaxial` for `a ∈ J`, stated on the
`n_a × n_a` matrix `localP`, with `α = d_a²` and `g = G_aa`. -/
theorem localOK_iff_local (hS : ∀ a, SupportedOn D.grp a (D.P a)) :
    D.LocalOK ↔ ∀ a, (a ∉ D.J → LocalBalanced (D.localP a) (D.d a ^ 2)) ∧
      (a ∈ D.J → LocalAxial (D.localP a) (D.d a ^ 2) (D.Gfull a a)) := by
  have reindex : ∀ (a : Fin D.s) (F : Fin p → Prop),
      (∀ i, D.grp i = a → F i) ↔ ∀ x : Fin (D.size a), F (D.coords a x) := by
    intro a F
    constructor
    · intro h x; exact h _ (grp_coords D a x)
    · intro h i hi
      have : i ∈ Set.range (D.coords a) := by rw [range_coords]; exact hi
      obtain ⟨x, rfl⟩ := this
      exact h x
  unfold LocalOK
  constructor
  · intro h a
    have ha := (reindex a _).1 (h a)
    constructor
    · intro hJ
      have h0 := (not_mem_J_iff D a).1 hJ
      intro x
      have := ha x
      simp [dir_of_mean_eq_zero h0, Gfull_of_not_mem_left D a hJ] at this
      simpa [localP] using this
    · intro _ x
      have := ha x
      simpa [localP, dir_submatrix (D.coords a) (D.coords a).injective (D.P a) (supp_range D (hS a))] using this
  · intro h a
    refine (reindex a _).2 fun x => ?_
    by_cases hJ : a ∈ D.J
    · have := (h a).2 hJ x
      simpa [localP, dir_submatrix (D.coords a) (D.coords a).injective (D.P a) (supp_range D (hS a))] using this
    · have := (h a).1 hJ x
      have h0 := (not_mem_J_iff D a).1 hJ
      simpa [dir_of_mean_eq_zero h0, Gfull_of_not_mem_left D a hJ, localP, LocalBalanced] using this


/-! ### Assembled matrix and block formulas (`eq:balancedblock`, `eq:axialblock`, `eq:crossblock`)

Proved from `SupportedOn` inside `Valid`; the docstrings of `size` and `R` claimed these. -/

/-- Under `Valid` every group is nonempty. -/
theorem size_pos (hD : D.Valid) (a : Fin D.s) : 1 ≤ D.size a := by
  have hr : 1 ≤ (D.localP a).rank := by
    rw [D.rank_localP (hD.1 a).2.1]
    exact (hD.1 a).2.2
  exact hr.trans (Matrix.rank_le_width (D.localP a))

/-- Outside `I_a`, the mean direction of `P a` vanishes. -/
theorem dir_eq_zero_of_grp_ne (hD : D.Valid) {a : Fin D.s} {i : Fin p} (h : D.grp i ≠ a) :
    Group.dir (D.P a) i = 0 := by
  have hrow : ∀ j, D.P a i j = 0 := by
    intro j
    by_contra hij
    exact h ((hD.1 a).2.1 i j hij).1
  simp [Group.dir, Matrix.mulVec, dotProduct, hrow]

/-- Support reduces both sums in `R` to the groups of the two coordinates. -/
theorem R_apply_grp (hD : D.Valid) (i j : Fin p) :
    D.R i j = D.d (D.grp i) ^ 2 *
        (D.P (D.grp i) i j - Group.dir (D.P (D.grp i)) i * Group.dir (D.P (D.grp i)) j)
      + D.Gfull (D.grp i) (D.grp j) *
        (Group.dir (D.P (D.grp i)) i * Group.dir (D.P (D.grp j)) j) := by
  classical
  simp only [R, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.vecMulVec_apply]
  congr 1
  · apply Finset.sum_eq_single (D.grp i)
    · intro c _ hc
      have hdir := D.dir_eq_zero_of_grp_ne hD (Ne.symm hc)
      have hP : D.P c i j = 0 := by
        by_contra hij
        exact hc ((hD.1 c).2.1 i j hij).1.symm
      simp [hdir, hP]
    · simp
  · calc
      _ = ∑ b, D.Gfull (D.grp i) b *
          (Group.dir (D.P (D.grp i)) i * Group.dir (D.P b) j) := by
        apply Finset.sum_eq_single (D.grp i)
        · intro c _ hc
          simp [D.dir_eq_zero_of_grp_ne hD (Ne.symm hc)]
        · simp
      _ = _ := by
        apply Finset.sum_eq_single (D.grp j)
        · intro c _ hc
          simp [D.dir_eq_zero_of_grp_ne hD (Ne.symm hc)]
        · simp

/-- Entry formula of `R` inside one group (`eq:balancedblock`, `eq:axialblock`). For `a ∉ J` both
`dir` and `Gfull a a` vanish and this is `d_a² P_a`. -/
theorem R_apply_same (hD : D.Valid) {a : Fin D.s} {i j : Fin p} (hi : D.grp i = a)
    (hj : D.grp j = a) :
    D.R i j = D.d a ^ 2 * (D.P a i j - Group.dir (D.P a) i * Group.dir (D.P a) j)
      + D.Gfull a a * (Group.dir (D.P a) i * Group.dir (D.P a) j) := by
  simpa only [hi, hj] using D.R_apply_grp hD i j

/-- Entry formula of `R` across two different groups (`eq:crossblock`). -/
theorem R_apply_cross (hD : D.Valid) {a b : Fin D.s} (hab : a ≠ b) {i j : Fin p}
    (hi : D.grp i = a) (hj : D.grp j = b) :
    D.R i j = D.Gfull a b * (Group.dir (D.P a) i * Group.dir (D.P b) j) := by
  have hja : D.grp j ≠ a := by
    rw [hj]
    exact Ne.symm hab
  have hP : D.P a i j = 0 := by
    by_contra hij
    exact hja ((hD.1 a).2.1 i j hij).2
  simpa [hi, hj, hP, D.dir_eq_zero_of_grp_ne hD hja] using D.R_apply_grp hD i j

/-- `eq:balancedblock`: for a balanced group, `R_aa = d_a² P_a`. -/
theorem block_R_of_not_mem_J (hD : D.Valid) {a : Fin D.s} (ha : a ∉ D.J) :
    D.block D.R a = D.d a ^ 2 • D.localP a := by
  ext x y
  have hdir := Group.dir_of_mean_eq_zero ((D.not_mem_J_iff a).1 ha)
  simpa [block, localP, hdir] using
    D.R_apply_same hD (D.grp_coords a x) (D.grp_coords a y)

/-- `eq:axialblock`: for an unbalanced group, `R_aa = d_a²(P_a - w wᵀ) + G_aa w wᵀ`. -/
theorem block_R_of_mem_J (hD : D.Valid) {a : Fin D.s} (_ha : a ∈ D.J) :
    D.block D.R a = D.d a ^ 2 • (D.localP a - vecMulVec (Group.dir (D.localP a)) (Group.dir (D.localP a)))
      + D.Gfull a a • vecMulVec (Group.dir (D.localP a)) (Group.dir (D.localP a)) := by
  ext x y
  simpa [block, localP, Matrix.vecMulVec_apply,
    Group.dir_submatrix (D.coords a) (D.coords a).injective (D.P a)
      (D.supp_range (hD.1 a).2.1)] using
    D.R_apply_same hD (D.grp_coords a x) (D.grp_coords a y)

/-- `eq:crossblock`: for different groups, `R_ab = G_ab w_a w_bᵀ` (zero unless both are in `J`). -/
theorem submatrix_R_cross (hD : D.Valid) {a b : Fin D.s} (hab : a ≠ b) :
    D.R.submatrix (D.coords a) (D.coords b)
      = D.Gfull a b • vecMulVec (Group.dir (D.localP a)) (Group.dir (D.localP b)) := by
  ext x y
  simpa [localP, Matrix.vecMulVec_apply,
    Group.dir_submatrix (D.coords a) (D.coords a).injective (D.P a)
      (D.supp_range (hD.1 a).2.1),
    Group.dir_submatrix (D.coords b) (D.coords b).injective (D.P b)
      (D.supp_range (hD.1 b).2.1)] using
    D.R_apply_cross hD hab (D.grp_coords a x) (D.grp_coords b y)

end Data

/-- Unit Gram vectors with the moments of `prop:localvariance`. -/
def UnitGramMoments {n k : ℕ} (X : Matrix (Fin n) (Fin (k + 1)) ℝ) (g α t : ℝ) : Prop :=
  (∀ i, ∑ j, X i j ^ 2 = 1) ∧
  Xᵀ *ᵥ ones n = Pi.single 0 (Real.sqrt (g * t)) ∧
  Xᵀ * X = diagonal (Fin.cons g (fun _ : Fin k => α))

end Group
end FixedPoints
