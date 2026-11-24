import FixedPoints.Defs
import FixedPoints.Hermite

/-!
# 座標投影維度（等長餘秩二的維度卡用）

出處：`manuscript/fixed_points/en/general_equal_length_corank_two.tex`，
`cor:equal-corank-two-hermite` 與 `prop:equal-corank-two-dimension`。

稿件說三個集合的 semialgebraic dimension 恰為 `p - 3`。Mathlib 沒有 semialgebraic 集合與其維度，
這裡用一個等價的刻畫當定義：`S ⊆ ℝ^ι` 的維度是最大的 `d`，使得 `S` 在某 `d` 個座標上的投影有內點。
對 semialgebraic 集合，這與 semialgebraic dimension 相等（cylindrical decomposition 中每個 `d` 維 cell
都是某個 `d` 維座標子空間中開 cell 上的 graph 或 band；反過來，投影不增加維度，而 `ℝ^d` 中有內點的
semialgebraic 集合維度為 `d`；Bochnak–Coste–Roy, *Real Algebraic Geometry*, §2.8）。
這個等價本身不在 Lean 中證明；陳述用的是這裡的定義。
-/

open Matrix

namespace FixedPoints.SemialgDim

/-- 投影到座標 `e 0, …, e (d-1)`：`x ↦ (x (e k))ₖ`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零、負數平方根、自然數減法：無。
* 空型別：`d = 0` 時值是 `Fin 0 → ℝ` 的唯一元素。 -/
def coordProj {ι : Type*} {d : ℕ} (e : Fin d ↪ ι) (x : ι → ℝ) : Fin d → ℝ :=
  fun k => x (e k)

/-- `S` 的座標投影維度：最大的 `d`，使某個單射 `e : Fin d ↪ ι` 的投影 `coordProj e '' S` 有內點。

Value when the manuscript's conditions fail (closed list, only these):
* 空集合：沒有任何 `d` 符合（投影是空集合），`sSup ∅ = 0`。稿件的慣例是 `dim ∅ = -1`；
  陳述要談稿件意義的維度時須帶 `S.Nonempty`。
* 上界：`Fin d ↪ ι` 只在 `d ≤ Fintype.card ι` 時存在，所以集合有界，`sSup` 是最大值；
  非空的 `S` 至少有 `d = 0`（`ℝ⁰` 是一點，非空集合的投影就是全空間）。
* 除以零、負數平方根、自然數減法：無。

意義：只有對 semialgebraic 的 `S`，這個值才等於 semialgebraic dimension；陳述不證 `S` 是 semialgebraic，
稿件的三個集合由多項式等式與半正定條件定義，是 semialgebraic。`p = 3` 時 `p - 3 = 0`，空集合也有
`coordDim = 0`，所以「維度恰為 `p - 3`」要連同 `S.Nonempty` 一起陳述。 -/
noncomputable def coordDim {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) : ℕ :=
  sSup {d | ∃ e : Fin d ↪ ι, (interior (coordProj e '' S)).Nonempty}

/-- 把 `p × p` 矩陣看成以 `(i, j)` 為座標的向量，讓 `coordDim` 可用於矩陣集合。

Value when the manuscript's conditions fail: 無（純粹改寫索引）。 -/
def matVec {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) : Fin p × Fin p → ℝ :=
  fun ij => R ij.1 ij.2

/-- 把 `p - 3` 個自由係數 `c = (e_4, …, e_p)` 放回稿件的下標：`e j = c (j - 4)`（`4 ≤ j ≤ p`），
其餘下標為 `0`（`basePoly` 不使用它們）。

Value when the manuscript's conditions fail (closed list, only these):
* 自然數減法：`j - 4` 只在 `4 ≤ j ≤ p` 時使用，此時 `j - 4 < p - 3`，不截斷。
* 空型別：`p ≤ 3` 時 `Fin (p - 3) = Fin 0`，沒有自由係數，`e` 恆為 `0`。
* 除以零、負數平方根：無。 -/
def coefExt (p : ℕ) (c : Fin (p - 3) → ℝ) : ℕ → ℝ :=
  fun j => if h : 4 ≤ j ∧ j ≤ p then c ⟨j - 4, by omega⟩ else 0

/-- `cor:equal-corank-two-hermite` 的係數可行域：`c ∈ ℝ^{p-3}` 使
`q(x) = x^p - x^{p-2}/2 + ∑_{j=4}^p (-1)^j e_j x^{p-j}` 的 Hermite 矩陣半正定。

Value when the manuscript's conditions fail (closed list, only these):
* `p < 3`：`Fin (p - 3) = Fin 0`，`basePoly` 也在 `n < 2` 截斷；稿件只談 `p ≥ 3`，陳述須帶 `3 ≤ p`。
* `Hermite.mat` 的索引是 `Fin q.natDegree`；`p ≥ 3` 時 `q` 首一、次數 `p`。
* 除以零、負數平方根：無。 -/
noncomputable def coefRegion (p : ℕ) : Set (Fin (p - 3) → ℝ) :=
  {c | (Hermite.mat (Hermite.EqualCorankTwo.poly p (coefExt p c))).PosSemidef}

/-- `eq:equal-corank-two-v` 的參數集：`𝟙ᵀv = 0`、`vᵀv = 1`、`∑ v_i³ = 0`（即 `CorankTwo.Admissible`）。 -/
def paramSet (p : ℕ) : Set (Fin p → ℝ) := {v | CorankTwo.Admissible v}

/-- 等長、秩 `p - 2` 的不動點全體，以 `matVec` 看成 `ℝ^{p×p}` 的子集。

Value when the manuscript's conditions fail (closed list, only these):
* 自然數減法：`p - 2` 在 `p < 2` 時截為 `0`；陳述須帶 `3 ≤ p`。
* 除以零、負數平方根：無。 -/
def fixedSet (p : ℕ) : Set (Fin p × Fin p → ℝ) :=
  matVec '' {R | R ∈ FixedPointSet p ∧ EqualRowLengths R ∧ R.rank = p - 2}

/-! Sanity lemmas. -/

theorem coordDim_empty {ι : Type*} [Fintype ι] : coordDim (∅ : Set (ι → ℝ)) = 0 := by
  simp [coordDim]

theorem coefExt_four (p : ℕ) (hp : 4 ≤ p) (c : Fin (p - 3) → ℝ) :
    coefExt p c 4 = c ⟨0, by omega⟩ := by
  simp [coefExt, hp]

theorem coefExt_out (p : ℕ) (c : Fin (p - 3) → ℝ) (j : ℕ) (hj : j < 4) : coefExt p c j = 0 := by
  simp [coefExt]; omega

end FixedPoints.SemialgDim
