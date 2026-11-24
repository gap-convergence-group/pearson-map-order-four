import FixedPoints.Defs
import FixedPoints.Base
import FixedPoints.Group

/-!
# 核心反例、平衡單形、三點配置與符號線資料

對應 `notes/missing-defs.md` 的 D10 指定部分，以及 `sec:normal` 的群組列長。
僅定義資料與檢查邊界值；不包含卡片的定理，也不包含二核心或三核心分類。
以下 `Fin` 座標皆從零起算，手稿第 `a + 1` 組對應 Lean 的 `a`。
-/

open Matrix
open scoped BigOperators

namespace FixedPoints.CoreData

namespace ThreeCore

/-- `general_core_nonuniqueness.tex`，`thm:core-nonuniqueness` 證明中的
`K = !![1-A, -√(AB); -√(AB), 1-B]`，其中
`A = 1367041/1392400`、`B = 15281918/839607641`。
「三核心解」指解的數目，矩陣階數是二；座標順序為手稿的第 1、2 組。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：兩個固定的實數分母皆非零。
* 負數平方根：固定的 `A * B > 0`，不會發生。
* 自然數減法：無，`1 - A`、`1 - B` 都是實數減法。
* 空型別：無，索引為 `Fin 2`。
使用條件：此常數不需額外假設；使用 `Core.G K α` 或 `Core.Normalized K n r α`
的陳述仍須提供 `K.PosDef` 及正權重。比例 `z` 與權重的關係須另帶
`0 < z`、`z ^ 2 = α 0 / α 1`，不能將多項式的根直接視為權重向量。 -/
noncomputable def K : Matrix (Fin 2) (Fin 2) ℝ :=
  let A : ℝ := 1367041 / 1392400
  let B : ℝ := 15281918 / 839607641
  !![1 - A, -Real.sqrt (A * B); -Real.sqrt (A * B), 1 - B]

/-- `general_core_nonuniqueness.tex`，`thm:core-nonuniqueness` 證明中
`n₁ = g₁ = 2798724/79`、`n₂ = g₂ + 43 = 898390404/1367041`。
這是縮放成整數之前的有理資料；依第 1、2 組順序存為實數向量。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：固定分母 `79`、`1367041` 皆非零。
* 負數平方根：無平方根。
* 自然數減法：無。
* 空型別：無，索引為 `Fin 2`。
使用條件：常數本身不需假設；與 `Core.Normalized K n r α` 搭配時須有
`K.PosDef` 及正權重。不可將這兩個有理數當成有限群組的自然數基數。 -/
noncomputable def n : Fin 2 → ℝ := ![2798724 / 79, 898390404 / 1367041]

/-- `general_core_nonuniqueness.tex`，`thm:core-nonuniqueness` 證明中的
`(r₁, r₂) = (1, 44)`；存為實數向量，直接供 `Core.Normalized` 使用。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無除法。
* 負數平方根：無平方根。
* 自然數減法：無；正規化式的 `r a - 1` 是實數減法。
* 空型別：無，索引為 `Fin 2`。
使用條件：常數本身不需假設；正規化陳述須另帶 `K.PosDef` 及正權重。
數值保留手稿的整數秩，但此向量的型別不是自然數向量。 -/
def r : Fin 2 → ℝ := ![1, 44]

end ThreeCore

/-- `general_equal_length_corank_two.tex`，`cor:equal-corank-two-balanced` 的
大小 `n` 平衡正單形區塊：對角為 `1`，非對角為 `-1 / (n - 1)`。
在 `2 ≤ n` 時即手稿的 `(n / (n - 1)) • H n`；此處採逐項公式延拓至所有 `n`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`n = 1` 時非對角公式的分母為零，Lean 的商為零；實際沒有
  非對角位置，整個矩陣是 `!![1]`，不是平衡單形。
* 負數平方根：無平方根。
* 自然數減法：無，先轉為實數才減一。
* 空型別：`n = 0` 時為唯一的空矩陣。
使用條件：涉及手稿平衡單形的陳述須帶 `2 ≤ n`。 -/
noncomputable def balancedSimplex (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 else -1 / ((n : ℝ) - 1)

/-- `general_equal_length_corank_three.tex`，`prop:corank-three-three-support`
逆向敘述的幾何前提：列恰為三個相異點，三邊等長、重心為零、半徑 `√(2/n)`，
每點出現 `n/3` 次。`z : Fin 3 → (Fin 2 → ℝ)` 的標號任意，以存在量詞保留
手稿的重排自由；距離以平方和的平方根表示，不使用函數空間的範數。
`3 ∣ n` 明列在謂詞中，因此自然數商 `n / 3` 沒有截去餘數。
此謂詞不包含待證的 `Vᵀ * V = 1` 或任何矩條件。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`n = 0` 時 `2 / (n : ℝ) = 0`，但值域條件使整個謂詞為假。
* 負數平方根：平方和與 `2 / (n : ℝ)` 皆非負，不會發生。
* 自然數減法：無。
* 空型別：`n = 0` 時 `V` 的值域為空，不可能等於三點的值域。
使用條件：幾何前提由此謂詞給出；使用手稿餘秩三重建公式的陳述還須帶
該節的 `4 ≤ n`，不能用待證的正交性替代這個幾何前提。 -/
def EquilateralThreeSupport {n : ℕ} (V : Matrix (Fin n) (Fin 2) ℝ) : Prop :=
  3 ∣ n ∧ ∃ z : Fin 3 → (Fin 2 → ℝ),
    Function.Injective z ∧
    Set.range z = Set.range (fun i : Fin n => V i) ∧
    (∀ a, ({i : Fin n | V i = z a} : Set (Fin n)).ncard = n / 3) ∧
    (∑ a, z a) = 0 ∧
    (∀ a, Real.sqrt (∑ j, z a j ^ 2) = Real.sqrt (2 / (n : ℝ))) ∧
    (∀ a b c d : Fin 3, a ≠ b → c ≠ d →
      Real.sqrt (∑ j, (z a j - z b j) ^ 2) =
        Real.sqrt (∑ j, (z c j - z d j) ^ 2))

/-- `general_fixed_points_en.tex`，`sec:normal` 的 `d_a = d_i`（`i ∈ I_a`），
其中既有 `rowLen R i = √((R H_p R)ᵢᵢ)`。
手稿組內各列等長，沒有指定代表；此處選 `Group.Data.coords` 遞增列舉的
第一個座標，不另定義單列的長度。`D.d` 是輸入資料的欄位，本定義則由 `R` 計算；
`D.GroupedByRowLength R` 已包含兩者在組內相等的條件。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：只沿用 `H p` 的 `1 / p`；`p = 0` 時群組皆空，回傳零。
* 負數平方根：代表列的 `rowLenSq` 為負時，既有 `rowLen` 回傳零。
* 自然數減法：無。
* 空型別：`D.size a = 0` 時回傳零，不選不存在的座標；`D.s = 0` 時無群組參數。
使用條件：共同列長須有 `0 < D.size a` 及組內 `rowLen R` 相等；
`D.GroupedByRowLength R` 可提供這些條件並識別 `D.d a`。
使用正列長須另有 `R ∈ NaturalDomain p` 或各列平方長度為正；如要符合
`sec:normal` 的相異分組，還須群組間列長相異，不能由代表選擇推得。 -/
noncomputable def groupRowLen {p : ℕ} (D : Group.Data p)
    (R : Matrix (Fin p) (Fin p) ℝ) (a : Fin D.s) : ℝ :=
  if h : 0 < D.size a then rowLen R (D.coords a ⟨0, h⟩) else 0

namespace SignedLine

/-- `general_core_weights.tex`，`cor:signed-existence` 的
`σ_a ∈ {-1, 1}^{n_a}`。以一個全域 `σ : Fin p → ℝ` 儲存，各組取
`I_a = {i | D.grp i = a}` 上的限制；不改變符號以強制符號和非負。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無除法。
* 負數平方根：無平方根。
* 自然數減法：無。
* 空型別：`p = 0` 時謂詞為真；空群組沒有符號條件。
使用條件：手稿的分割另須 `∀ a, 0 < D.size a` 及 `0 < p`；
`prop:signed-DD` 的方向約定另帶 `∀ a, 0 ≤ m D σ a`，不併入本定義。 -/
def IsSignVector {p : ℕ} (D : Group.Data p) (σ : Fin p → ℝ) : Prop :=
  ∀ a i, D.grp i = a → σ i = -1 ∨ σ i = 1

/-- `general_core_weights.tex`，`cor:signed-existence` 證明中的
`m_a = 𝟙ᵀ σ_a = ∑_{i ∈ I_a} σ_i`；保留正負號，不取絕對值。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無除法。
* 負數平方根：無平方根。
* 自然數減法：無。
* 空型別：空群組的和為零，`p = 0` 時每組皆為零。
使用條件：作為符號和時須帶 `IsSignVector D σ` 與群組非空；
`prop:signed-DD` 須額外帶各 `m_a ≥ 0`，因手稿的反轉方向只是可選約定。
本定義只使用 `D.grp`，不假設 `D.P` 或 `D.d` 代表這些符號線。 -/
noncomputable def m {p : ℕ} (D : Group.Data p) (σ : Fin p → ℝ) (a : Fin D.s) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => D.grp i = a), σ i

/-- `general_core_weights.tex`，`eq:signed-core` 的
`K_eff = diag(n_a) - m mᵀ / p`，其中 `n_a` 沿用 `D.size a`。
索引包含所有符號線（包括符號和為零者），不是 `D.J` 的不平衡組子集。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`p = 0` 時 `1 / (p : ℝ) = 0`，各群組大小與符號和也為零，矩陣為零。
* 負數平方根：無平方根。
* 自然數減法：無，矩陣元素皆為實數。
* 空型別：`D.s = 0` 時為空矩陣；空群組的對應列、行為零。
使用條件：手稿的有效核須帶 `0 < p`、各組非空、`IsSignVector D σ`。
方向約定 `m_a ≥ 0` 與至少一組正負號並存都是後續陳述的假設，未藏在定義內。
`D.P`、`D.d` 不參與此核的計算。 -/
noncomputable def Keff {p : ℕ} (D : Group.Data p) (σ : Fin p → ℝ) :
    Matrix (Fin D.s) (Fin D.s) ℝ :=
  diagonal (fun a => (D.size a : ℝ)) - (1 / (p : ℝ)) • vecMulVec (m D σ) (m D σ)

/-- `general_core_weights.tex`，`prop:signed-DD` 證明中的 `R = Z C Zᵀ`：
`Z i a` 在 `D.grp i = a` 時為 `σ i`，其餘為零。因此逐項定義為
`R i j = σ i * C (D.grp i) (D.grp j) * σ j`，不另引入零延拓矩陣。
這是符號線的組裝式，不是 `Group.Data.R` 的投影與核心組裝式。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無除法。
* 負數平方根：無平方根。
* 自然數減法：無。
* 空型別：`p = 0` 時為空矩陣；未被 `grp` 取到的組不影響結果。
使用條件：作為手稿中獨立符號線的 Gram 矩陣時須帶各組非空、
`IsSignVector D σ`、`C.PosDef`、`∀ a, C a a = 1`；固定點性須另帶，
不能從本組裝定義推出。 -/
noncomputable def R {p : ℕ} (D : Group.Data p) (σ : Fin p → ℝ)
    (C : Matrix (Fin D.s) (Fin D.s) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => σ i * C (D.grp i) (D.grp j) * σ j

/-- `general_core_weights.tex`，`eq:signed-core` 與 `prop:signed-DD` 證明中的
`D_ℓ = diag(d_a)`：對符號線矩陣 `R = Z C Zᵀ` 使用 `groupRowLen` 取得各線列長。
沿用各組最小座標的代表約定；使用既有 `rowLen`，不以核心方程的結論定義列長。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：沿用 `groupRowLen`；`p = 0` 時所有對角值為零。
* 負數平方根：代表列的平方長度為負時，對應對角值為零。
* 自然數減法：無。
* 空型別：空群組的對角值為零；`D.s = 0` 時為空矩陣。
使用條件：須帶各組非空、`IsSignVector D σ`、`C.PosDef`、單位對角，以及
`R D σ C ∈ FixedPointSet p`，才能用作手稿固定點方程中的正列長對角矩陣。
符號模式保證組內列相差一個正負號；本定義不要求不同線的列長互異，
也不使用輸入資料中未經驗證的 `D.d`。 -/
noncomputable def Dℓ {p : ℕ} (D : Group.Data p) (σ : Fin p → ℝ)
    (C : Matrix (Fin D.s) (Fin D.s) ℝ) : Matrix (Fin D.s) (Fin D.s) ℝ :=
  diagonal (groupRowLen D (R D σ C))

end SignedLine

/-! 以下只檢查非負性、延拓的邊界值與一個具體數值例子。 -/

lemma balancedSimplex_one : balancedSimplex 1 = 1 := by
  ext i j
  have h : i = j := Subsingleton.elim _ _
  simp [balancedSimplex, Matrix.one_apply, h]

lemma balancedSimplex_two : balancedSimplex 2 = !![1, -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [balancedSimplex]

lemma not_equilateralThreeSupport_zero (V : Matrix (Fin 0) (Fin 2) ℝ) :
    ¬ EquilateralThreeSupport V := by
  rintro ⟨_, z, _, hz, _⟩
  have h : z 0 ∈ Set.range (fun i : Fin 0 => V i) := hz ▸ ⟨0, rfl⟩
  obtain ⟨i, _⟩ := h
  exact Fin.elim0 i

lemma groupRowLen_nonneg {p : ℕ} (D : Group.Data p)
    (R : Matrix (Fin p) (Fin p) ℝ) (a : Fin D.s) : 0 ≤ groupRowLen D R a := by
  unfold groupRowLen
  split
  · exact Real.sqrt_nonneg _
  · exact le_refl 0

lemma groupRowLen_of_size_eq_zero {p : ℕ} (D : Group.Data p)
    (R : Matrix (Fin p) (Fin p) ℝ) (a : Fin D.s) (h : D.size a = 0) :
    groupRowLen D R a = 0 := by
  simp [groupRowLen, h]

lemma groupRowLen_of_nonpos {p : ℕ} (D : Group.Data p)
    (R : Matrix (Fin p) (Fin p) ℝ) (a : Fin D.s)
    (h : ∀ i, D.grp i = a → rowLenSq R i ≤ 0) : groupRowLen D R a = 0 := by
  unfold groupRowLen
  split
  · exact Real.sqrt_eq_zero_of_nonpos (h _ (D.grp_coords a _))
  · rfl

lemma signedKeff_zero (D : Group.Data 0) (σ : Fin 0 → ℝ) : SignedLine.Keff D σ = 0 := by
  ext a b
  simp [SignedLine.Keff, Group.Data.size]

end FixedPoints.CoreData
