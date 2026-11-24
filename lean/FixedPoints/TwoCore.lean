import FixedPoints.Defs

/-!
# 二核心的純量資料、殘差與顯式矩陣

出處：`manuscript/fixed_points/en/general_two_core_classification.tex`，
`thm:two-core-algebraic`、`eq:two-core-cubic`、`eq:two-core-normalize`、
`eq:two-core-scale`、`eq:two-core-explicit`（第 7–40 行）。

稿件的群組 1、2 固定對應 `Fin 2` 的 0、1；不依權重大小重新排序。
`p` 是自然數，`t` 與 `n` 是實數向量；群組大小若來自自然數，呼叫端先轉為實數。
`r` 是自然數秩向量，`rho` 先轉為實數才減一。ε 直接沿用 `Core.eps p t`，
即此二維情形的 `1 - A - B`，不另定義既有物件。

稿件意義下的共同假設為 `0 < p`、`0 < t 0`、`0 < t 1`、
`t 0 + t 1 < (p : ℝ)`、`0 < n 0`、`0 < n 1`、`∀ i, 1 ≤ r i`。
重建時還須 `0 < z`、`0 ≤ w`，以及兩個殘差皆為零。
稿件的 `thm:two-core-algebraic` 起首已明列 `n₁, n₂ > 0`（#36）；`n_i` 的兩個正值假設是陳述必須帶的。

`alpha` 是供 `Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ))` 使用的候選權重；
`explicitCore` 是稿件給出的對應 `Core.G (Core.K0 p t)` 候選矩陣。
此檔僅定義公式，不宣稱其滿足核心方程或正規化條件。
-/

namespace FixedPoints
namespace TwoCore

/-- `thm:two-core-algebraic` 第 8 行：`A = t₁ / p`；稿件群組 1 對應索引 0。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`p = 0` 時值為 0。
* square roots of negatives：無平方根。
* natural-number subtraction：無；分母先轉為實數。
* empty types：`Fin 2` 固定非空，`p = 0` 不改變索引型別。
使用稿件意義的陳述須帶 `0 < p`、`0 < t 0`；二核心設定另須
`0 < t 1`、`t 0 + t 1 < (p : ℝ)`。 -/
noncomputable def A (p : ℕ) (t : Fin 2 → ℝ) : ℝ := t 0 / (p : ℝ)

/-- `thm:two-core-algebraic` 第 8 行：`B = t₂ / p`；稿件群組 2 對應索引 1。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`p = 0` 時值為 0。
* square roots of negatives：無平方根。
* natural-number subtraction：無；分母先轉為實數。
* empty types：`Fin 2` 固定非空，`p = 0` 不改變索引型別。
使用稿件意義的陳述須帶 `0 < p`、`0 < t 1`；二核心設定另須
`0 < t 0`、`t 0 + t 1 < (p : ℝ)`。 -/
noncomputable def B (p : ℕ) (t : Fin 2 → ℝ) : ℝ := t 1 / (p : ℝ)

/-- `thm:two-core-algebraic` 第 10 行：`β = AB / ε`，其中 `ε = Core.eps p t`。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`ε = 0` 時值為 0；內含 `A`、`B`、`Core.eps` 的除以 `p`，
  故 `p = 0` 時 `A = B = 0`、`ε = 1`，本值為 0。
* square roots of negatives：無平方根。
* natural-number subtraction：無，所有減法在實數中。
* empty types：僅使用固定非空的 `Fin 2`。
使用稿件意義的陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、
`t 0 + t 1 < (p : ℝ)`；這些條件排除 `p = 0` 與 `ε ≤ 0`。 -/
noncomputable def beta (p : ℕ) (t : Fin 2 → ℝ) : ℝ :=
  A p t * B p t / Core.eps p t

/-- `thm:two-core-algebraic` 第 11 行：`κ₁ = (1 - B) / ε`。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`Core.eps p t = 0` 時值為 0；`B` 與 `Core.eps` 亦除以 `p`，
  `p = 0` 時兩者分別為 0、1，本值為 1。
* square roots of negatives：無平方根。
* natural-number subtraction：無，`1 - B` 為實數減法。
* empty types：僅使用固定非空的 `Fin 2`。
使用稿件意義的陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、
`t 0 + t 1 < (p : ℝ)`，以確保 `ε > 0`。 -/
noncomputable def kappa1 (p : ℕ) (t : Fin 2 → ℝ) : ℝ :=
  (1 - B p t) / Core.eps p t

/-- `thm:two-core-algebraic` 第 11 行：`κ₂ = (1 - A) / ε`。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`Core.eps p t = 0` 時值為 0；`A` 與 `Core.eps` 亦除以 `p`，
  `p = 0` 時兩者分別為 0、1，本值為 1。
* square roots of negatives：無平方根。
* natural-number subtraction：無，`1 - A` 為實數減法。
* empty types：僅使用固定非空的 `Fin 2`。
使用稿件意義的陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、
`t 0 + t 1 < (p : ℝ)`，以確保 `ε > 0`。 -/
noncomputable def kappa2 (p : ℕ) (t : Fin 2 → ℝ) : ℝ :=
  (1 - A p t) / Core.eps p t

/-- `thm:two-core-algebraic` 第 12 行：`ρᵢ = rᵢ - 1`，先將秩轉為實數。
稿件的 `ρ₁, ρ₂` 分別是 `rho r 0, rho r 1`。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：無除法。
* square roots of negatives：無平方根。
* natural-number subtraction：無；`r i = 0` 時值為 -1，不截斷為 0。
* empty types：索引 `Fin 2` 固定非空，秩為零也不改變此型別。
使用稿件的非負 `ρᵢ` 的陳述須帶 `1 ≤ r i`。 -/
noncomputable def rho (r : Fin 2 → ℕ) (i : Fin 2) : ℝ := (r i : ℝ) - 1

/-- `eq:two-core-cubic` 前第 16 行的輔助式：`C = z² - z + 1`。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：無除法。
* square roots of negatives：無平方根。
* natural-number subtraction：無，減法在實數中。
* empty types：無索引型別。
此多項式對所有實數皆有原式意義；作為稿件的權重比參數時，陳述須帶 `0 < z`。 -/
noncomputable def C (z : ℝ) : ℝ := z ^ 2 - z + 1

/-- `eq:two-core-cubic` 的左側減右側殘差：`w(C+w)² - βz²(z-1)²`。
稿件的方程寫成 `cubic p t z w = 0`，此定義不選取或假定任何根。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：僅繼承 `beta` 的除以 `p`、`ε`；`p = 0` 或 `ε = 0`
  時 `beta = 0`，殘差退化為 `w * (C z + w) ^ 2`。
* square roots of negatives：無平方根。
* natural-number subtraction：無，減法在實數中。
* empty types：資料索引 `Fin 2` 固定非空。
使用稿件意義的陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、
`t 0 + t 1 < (p : ℝ)`、`0 < z`、`0 ≤ w`。 -/
noncomputable def cubic (p : ℕ) (t : Fin 2 → ℝ) (z w : ℝ) : ℝ :=
  w * (C z + w) ^ 2 - beta p t * z ^ 2 * (z - 1) ^ 2

/-- `eq:two-core-normalize` 右側的殘差，稿件方程為 `normResidual p t n r z w = 0`。
`n` 使用實數，與 `Core.Normalized` 相同；`r` 在 `rho` 中先轉為實數。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：僅 `kappa1`、`kappa2` 內除以 `p`、`ε`；`ε = 0`
  時兩係數皆為 0，`p = 0` 時兩係數皆為 1。此殘差不除以 `z²+w` 或 `1+w`。
* square roots of negatives：無平方根。
* natural-number subtraction：無；`r i = 0` 給 `rho r i = -1`。
* empty types：所有向量的 `Fin 2` 索引固定非空。
稿件陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、`t 0 + t 1 < (p : ℝ)`、
`0 < n 0`、`0 < n 1`、`∀ i, 1 ≤ r i`、`0 < z`、`0 ≤ w`；
殘差為零本身不包含這些條件，也不包含 `cubic p t z w = 0`。 -/
noncomputable def normResidual (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ)
    (z w : ℝ) : ℝ :=
  n 1 * z ^ 2 * (rho r 0 * (1 + w) + kappa1 p t) * (z ^ 2 + w)
    - n 0 * (rho r 1 * (z ^ 2 + w) + kappa2 p t * z ^ 2) * (1 + w)

/-- `eq:two-core-scale`：未乘上 `s` 的第一個對角元素 `g₁ = κ₁z²/(1+w)`。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`1 + w = 0` 時值為 0；亦繼承 `kappa1` 內的 `p`、`ε`
  分母。`ε = 0` 時值為 0；`p = 0` 時公式退化為 `z²/(1+w)`。
* square roots of negatives：無平方根。
* natural-number subtraction：無，減法在實數中。
* empty types：`Fin 2` 固定非空。
稿件陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、`t 0 + t 1 < (p : ℝ)`、
`0 < z`、`0 ≤ w`，以排除零分母並得到正值。 -/
noncomputable def g1 (p : ℕ) (t : Fin 2 → ℝ) (z w : ℝ) : ℝ :=
  kappa1 p t * z ^ 2 / (1 + w)

/-- `eq:two-core-scale`：未乘上 `s` 的第二個對角元素 `g₂ = κ₂z²/(z²+w)`。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`z ^ 2 + w = 0` 時值為 0；亦繼承 `kappa2` 內的 `p`、`ε`
  分母。`ε = 0` 時值為 0；`p = 0` 時公式退化為 `z²/(z²+w)`。
* square roots of negatives：無平方根。
* natural-number subtraction：無，減法在實數中。
* empty types：`Fin 2` 固定非空。
稿件陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、`t 0 + t 1 < (p : ℝ)`、
`0 < z`、`0 ≤ w`，以排除零分母並得到正值。 -/
noncomputable def g2 (p : ℕ) (t : Fin 2 → ℝ) (z w : ℝ) : ℝ :=
  kappa2 p t * z ^ 2 / (z ^ 2 + w)

/-- `eq:two-core-scale`：以第一組正規化條件定義 `s = n₁/(ρ₁z²+g₁)`。
選用第一組是稿件的約定，定義不以第二組大小重新計算尺度。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：`rho r 0 * z ^ 2 + g1 p t z w = 0` 時值為 0；
  內含 `g1` 的分母 `1+w`、`ε`、`p`，其零分母值如該定義所列。
  即使分母非零，`n 0 = 0` 也給 `s = 0`。
* square roots of negatives：無平方根。
* natural-number subtraction：無；秩先轉為實數，`r 0 = 0` 給 `ρ₁ = -1`。
* empty types：`Fin 2` 固定非空。
稿件陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、`t 0 + t 1 < (p : ℝ)`、
`0 < n 0`、`0 < n 1`、`∀ i, 1 ≤ r i`、`0 < z`、`0 ≤ w`。
兩個殘差皆為零另由陳述要求；僅定義 `s` 不表示已滿足兩組正規化條件。 -/
noncomputable def s (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ)
    (z w : ℝ) : ℝ :=
  n 0 / (rho r 0 * z ^ 2 + g1 p t z w)

/-- `eq:two-core-scale`：候選權重 `α = s(z²,1)`，0、1 對應稿件群組 1、2。
此向量可供 `Core.Normalized (Core.K0 p t) n (fun i => (r i : ℝ))` 使用。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：僅繼承 `s` 的 `ρ₁z²+g₁`、`1+w`、`ε`、`p` 分母。
  `ρ₁z²+g₁ = 0` 或 `n 0 = 0` 時 `s = 0`，本向量為零。
* square roots of negatives：無平方根。
* natural-number subtraction：無；`rho` 使用實數減法，零秩給 -1。
* empty types：固定回傳非空的 `Fin 2 → ℝ`，即使 `p = 0` 亦然。
稿件陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、`t 0 + t 1 < (p : ℝ)`、
`0 < n 0`、`0 < n 1`、`∀ i, 1 ≤ r i`、`0 < z`、`0 ≤ w`，並在聲稱
正規化解時另帶兩個殘差皆為零；單憑此定義不保證 `Core.Normalized`。 -/
noncomputable def alpha (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ)
    (z w : ℝ) : Fin 2 → ℝ :=
  ![s p t n r z w * z ^ 2, s p t n r z w]

/-- `eq:two-core-explicit`：`s` 乘上對角為 `g₁,g₂`、非對角為
`z²√(AB)/(ε(C+w))` 的對稱二階矩陣。列、欄 0、1 固定對應群組 1、2。
這是稿件對 `Core.G (Core.K0 p t) (alpha p t n r z w)` 的顯式候選公式。

Value when the manuscript's conditions fail (closed list, only these):
* division by zero：非對角的分母 `ε * (C z + w)` 為零時，該商為 0。
  另繼承 `p`、`ε`、`1+w`、`z²+w`、`ρ₁z²+g₁` 的除法；
  `ε = 0` 時兩對角係數和非對角商皆為 0，故矩陣為零。
  `ρ₁z²+g₁ = 0` 或 `n 0 = 0` 時 `s = 0`，矩陣亦為零。
* square roots of negatives：`A p t * B p t < 0` 時 `Real.sqrt` 給 0，
  兩個非對角元素為零，並非稿件的平方根值。
* natural-number subtraction：無，秩先轉為實數再減一。
* empty types：固定二階矩陣；`p = 0` 不使索引 `Fin 2` 變成空型別。
稿件陳述須帶 `0 < p`、`0 < t 0`、`0 < t 1`、`t 0 + t 1 < (p : ℝ)`、
`0 < n 0`、`0 < n 1`、`∀ i, 1 ≤ r i`、`0 < z`、`0 ≤ w`；
它們確保根號內非負、各分母為正（包括 `C z + w`）。欲與 `Core.G` 或
`Core.Normalized` 連結，陳述還須帶兩個殘差皆為零；此檔不提供該連結定理。 -/
noncomputable def explicitCore (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ)
    (z w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let off := z ^ 2 * Real.sqrt (A p t * B p t) / (Core.eps p t * (C z + w))
  s p t n r z w • !![g1 p t z w, off; off, g2 p t z w]

/-! 以下僅檢查非負性、零分母值及一組具體數值。 -/

theorem rho_nonneg (r : Fin 2 → ℕ) (i : Fin 2) (h : 1 ≤ r i) : 0 ≤ rho r i := by
  unfold rho
  exact sub_nonneg.mpr (by exact_mod_cast h)

theorem coefficients_of_epsilon_eq_zero (p : ℕ) (t : Fin 2 → ℝ)
    (h : Core.eps p t = 0) :
    beta p t = 0 ∧ kappa1 p t = 0 ∧ kappa2 p t = 0 := by
  simp [beta, kappa1, kappa2, h]

theorem g1_of_denominator_eq_zero (p : ℕ) (t : Fin 2 → ℝ) (z w : ℝ)
    (h : 1 + w = 0) : g1 p t z w = 0 := by
  simp [g1, h]

theorem g2_of_denominator_eq_zero (p : ℕ) (t : Fin 2 → ℝ) (z w : ℝ)
    (h : z ^ 2 + w = 0) : g2 p t z w = 0 := by
  simp [g2, h]

theorem s_of_denominator_eq_zero (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ)
    (z w : ℝ) (h : rho r 0 * z ^ 2 + g1 p t z w = 0) : s p t n r z w = 0 := by
  simp [s, h]

theorem explicitCore_offDiag_of_nonpos (p : ℕ) (t n : Fin 2 → ℝ) (r : Fin 2 → ℕ)
    (z w : ℝ) (h : A p t * B p t ≤ 0) :
    explicitCore p t n r z w 0 1 = 0 ∧ explicitCore p t n r z w 1 0 = 0 := by
  simp [explicitCore, Real.sqrt_eq_zero_of_nonpos h]

-- p = 4、t = (1,1)、n = (2,2)、r = (1,1)、z = 1、w = 0。
example :
    cubic 4 ![1, 1] 1 0 = 0 ∧ normResidual 4 ![1, 1] ![2, 2] ![1, 1] 1 0 = 0 ∧
    alpha 4 ![1, 1] ![2, 2] ![1, 1] 1 0 = ![(4 / 3 : ℝ), 4 / 3] ∧
    explicitCore 4 ![1, 1] ![2, 2] ![1, 1] 1 0 = !![(2 : ℝ), 2 / 3; 2 / 3, 2] := by
  norm_num [cubic, normResidual, alpha, explicitCore, s, g1, g2, rho, C, beta, kappa1, kappa2,
    A, B, Core.eps, Fin.sum_univ_two, Real.sqrt_div, Matrix.smul_apply,
    funext_iff, Fin.forall_fin_two]

end TwoCore
end FixedPoints
