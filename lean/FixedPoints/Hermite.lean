import FixedPoints.Defs
import FixedPoints.Base

/-!
# Hermite 矩陣與係數多項式

共用層只有 `powerSum`、`mat`、`basePoly`；各卡專用物件放在子命名空間。
手稿路徑皆相對於 `manuscript/fixed_points/en/`：
* `general_rank_two_local_algebraic.tex`：下文簡稱「秩二手稿」。
* `general_equal_length_corank_two.tex`：下文簡稱「等長餘秩二手稿」。
* `general_equal_length_corank_three.tex`：下文簡稱「餘秩三手稿」。

只定義物件並檢查少數邊界值，不陳述 Hermite 判準、參數化或重建定理。
-/

open Matrix Polynomial

namespace FixedPoints.Hermite

/-- 秩二手稿 `lem:real-roots-hermite`，第 9–12 行的 `p_j`。
先在 `ℂ` 中乘冪再求和；`roots` 是保留重數的 multiset，不選根的順序。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：無；自然數減法：無。
* 空型別／空根集合：零多項式與常數多項式的根集合為空，回傳 `0`，包括 `j = 0`。
陳述須帶 `q.Monic` 與所稱次數 `q.natDegree = n`；若只使用 `p₀ = natDegree`，
須帶 `q ≠ 0`。冪和為實數與 `p₀ = n` 都是待證性質，不藏在定義中。 -/
noncomputable def powerSum (q : ℝ[X]) (j : ℕ) : ℂ :=
  (((q.map (algebraMap ℝ ℂ)).roots).map (fun z => z ^ j)).sum

/-- 秩二手稿 `lem:real-roots-hermite`，第 11–12 行的 `ℋ(q) = (p_{i+j})`。
`Fin q.natDegree` 正好對應手稿從 `0` 起算的索引；加法在 `ℕ` 上進行，不在 `Fin` 上取模。
取的是複數冪和的實部，不是各根實部的冪和。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：無；自然數減法：無。
* 空型別：`q.natDegree = 0` 時為 `Fin 0` 的空矩陣，包含零多項式。
陳述須帶 `q.Monic`、所稱次數的等式；要排除空矩陣時另帶 `0 < q.natDegree`。
實係數使冪和的虛部為零，這仍須另證，定義不以此為前提。 -/
noncomputable def mat (q : ℝ[X]) : Matrix (Fin q.natDegree) (Fin q.natDegree) ℝ :=
  Matrix.of fun i j => (powerSum q (i.val + j.val)).re

/-- `X^n - X^(n-2)/2 + ∑_{j=j₀}^n (-1)^j e_j X^(n-j)`。
`j₀ = 4` 是 `eq:equal-corank-two-polynomial`；`j₀ = 3` 是
`eq:corank-three-base-polynomial`。`e j` 保留手稿的下標，未出現在和中的值不使用。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：僅除以常數 `2`，不會為零；負數平方根：無。
* 自然數減法：`n - 2` 在 `n < 2` 時截為 `0`；`Icc j₀ n` 保證每項 `j ≤ n`。
* 空型別／空索引集合：`n < j₀` 時係數和為 `0`，保留前兩項。
陳述須帶 `2 ≤ n`；等長餘秩二使用 `3 ≤ n`、`j₀ = 4`，餘秩三使用
`4 ≤ n`、`j₀ = 3`。其他 `j₀` 不代表這兩個手稿族，尤其可能改變首項係數。 -/
noncomputable def basePoly (n j₀ : ℕ) (e : ℕ → ℝ) : ℝ[X] :=
  X ^ n - Polynomial.C (1 / 2 : ℝ) * X ^ (n - 2) +
    ∑ j ∈ Finset.Icc j₀ n, Polynomial.C ((-1 : ℝ) ^ j * e j) * X ^ (n - j)

namespace RankTwo

/-- 秩二手稿第 41–43 行的 `S = √(gt)`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：`g * t ≤ 0` 時 `S = 0`。
* 自然數減法：無；空型別：無。
不平衡分支的陳述須帶 `0 < g`、`0 < t`；平衡延伸可明確使用 `S = 0`。 -/
noncomputable def S (g t : ℝ) : ℝ := Real.sqrt (g * t)

/-- 秩二手稿第 43 行的 `E = (S² - (g - α))/2`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：分母為非零常數 `2`；負數平方根：`g * t ≤ 0` 時沿用 `S = 0`。
* 自然數減法：無，`g - α` 為實數減法；空型別：無。
不平衡分支的陳述須帶 `g > α > 0`、`g + α = (n : ℝ)`、`0 < t ≤ n`、
`(n : ℝ) * (g - α) ≤ g * t` 及 `5 ≤ n`，不能無條件宣稱 `E > 0`。 -/
noncomputable def E (g α t : ℝ) : ℝ := (S g t ^ 2 - (g - α)) / 2

/-- 秩二手稿第 48–51 行的 `γ = (1 + iv)/(1 - iv)`；`τ` 直接寫成 `gamma v ^ 2`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：對實數 `v`，分母實部為 `1`，不會為零。
* 負數平方根：無；自然數減法：無；空型別：無。
陳述不需額外的分母假設；此座標不包含 `γ = -1`，不可宣稱它涵蓋所有相位代表。 -/
noncomputable def gamma (v : ℝ) : ℂ :=
  (1 + Complex.I * (v : ℂ)) / (1 - Complex.I * (v : ℂ))

/-- 秩二手稿第 48、53 行的奇數階自由參數 `(v, e₃, …, eₘ)`。
以自由複數係數個數 `k` 編號：`m = k + 2`、`n = 2*k + 5`，`a i` 對應 `e_{i+3}`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：無；自然數減法：無。
* 空型別：`k = 0` 時 `Fin 0 → ℂ` 只有空函數，仍有實參數 `v`，對應 `n = 5`。
陳述須使用 `n = 2*k + 5`；這是自由參數空間，不保證參數可行。 -/
abbrev OddParams (k : ℕ) := ℝ × (Fin k → ℂ)

/-- 秩二手稿第 48、54 行的偶數階自由參數 `(v, (e₃, …, eₘ₋₁), u)`。
以 `m = k + 3`、`n = 2*k + 6` 編號；複數係數有 `k` 個，中央係數另為 `γu`。
此處依手稿第 54 行；D5「偶數時再多一個 ℝ」省略了複數係數數目也須減一的差異。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：無；自然數減法：無。
* 空型別：`k = 0` 時複數係數函數為空，留下 `v,u : ℝ`，對應 `n = 6`。
陳述須使用 `n = 2*k + 6`；不可沿用奇數階相同 `m` 的複數係數數目。 -/
abbrev EvenParams (k : ℕ) := ℝ × (Fin k → ℂ) × ℝ

/-- 秩二手稿第 51–54 行的前半係數：`e₀ = 1`、`e₁ = S`、`e₂ = E`、`e_{i+3} = a i`。
這是組裝 `eq:rank-two-local-selfinverse` 的輔助函數，超出此前半範圍時補零。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：無（`s,e₂` 是已給定實數）；自然數減法：無。
* 空型別：`k = 0` 時沒有自由複數係數；所有 `j ≥ k+3` 回傳占位值 `0`。
陳述若將它當成手稿的 `e_j`，須帶 `j < k+3`；不平衡分支須令
`s = S g t`、`e₂ = E g α t` 並帶相應參數假設，平衡延伸則取 `s = e₂ = 0`。 -/
noncomputable def initialCoeff {k : ℕ} (s e₂ : ℝ) (a : Fin k → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (s : ℂ)
  | 2 => (e₂ : ℂ)
  | j + 3 => if h : j < k then a ⟨j, h⟩ else 0

/-- 奇數階的 `eq:rank-two-local-selfinverse`：`e_{n-j} = γ² conjugate(e_j)`。
`n = 2*k+5`，`Fin (n+1)` 從 `e₀` 起算；前半係數使用 `initialCoeff`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：只有 `gamma` 的分母，對實相位參數不為零；負數平方根：無。
* 自然數減法：`n - j.val` 由 `j : Fin (n+1)` 保證不截斷。
* 空型別：係數型別不為空；`k = 0` 對應五次多項式。
陳述須使用上述次數與 `initialCoeff` 的矩參數假設；此定義不要求所有根位於單位圓。 -/
noncomputable def oddCoeff {k : ℕ} (s e₂ : ℝ) (a : OddParams k)
    (j : Fin (2 * k + 6)) : ℂ :=
  if j.val ≤ k + 2 then initialCoeff s e₂ a.2 j.val
  else gamma a.1 ^ 2 * star (initialCoeff s e₂ a.2 (2 * k + 5 - j.val))

/-- 偶數階的 `eq:rank-two-local-selfinverse`，中央係數另取 `eₘ = γu`（第 54 行）。
`n = 2*k+6`、`m = k+3`；`Fin (n+1)` 從 `e₀` 起算。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：只有 `gamma` 的分母，對實相位參數不為零；負數平方根：無。
* 自然數減法：`n - j.val` 由 `j : Fin (n+1)` 保證不截斷。
* 空型別：係數型別不為空；`k = 0` 對應六次多項式。
陳述須使用上述次數與 `initialCoeff` 的矩參數假設，不能將中央係數另當自由複數。 -/
noncomputable def evenCoeff {k : ℕ} (s e₂ : ℝ) (a : EvenParams k)
    (j : Fin (2 * k + 7)) : ℂ :=
  if j.val < k + 3 then initialCoeff s e₂ a.2.1 j.val
  else if j.val = k + 3 then gamma a.1 * (a.2.2 : ℂ)
  else gamma a.1 ^ 2 * star (initialCoeff s e₂ a.2.1 (2 * k + 6 - j.val))

/-- 秩二手稿第 62 行的 `f(z) = ∑_{j=0}^n (-1)^j e_j z^(n-j)`。
`Fin (n+1)` 的第 `0` 項就是 `e₀`，並非手稿根向量的第一個座標。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：無。
* 自然數減法：`n - j.val` 由 `Fin (n+1)` 的界限保證不截斷。
* 空型別：和不為空；`n = 0` 時得到常數 `e₀`。
陳述須帶 `5 ≤ n` 並令 `e` 來自 `oddCoeff` 或 `evenCoeff`，或明列
`e₀ = 1`、指定矩係數及自反關係；任意 `e` 不保證首一或次數為 `n`。 -/
noncomputable def poly {n : ℕ} (e : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ j, Polynomial.C ((-1 : ℂ) ^ j.val * e j) * X ^ (n - j.val)

/-- 秩二手稿第 62–65 行的 `ζ_j = (1 + ij)/(1 - ij)`，保留從 `0` 起算的圖冊下標。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：分母實部為 `1`，不會為零。
* 負數平方根：無；自然數減法：無；空型別：無。
有限圖冊的陳述須帶 `j ≤ n`；較大的 `j` 仍有數值，但不屬於指定的 `n+1` 張圖。 -/
noncomputable def zeta (j : ℕ) : ℂ := gamma (j : ℝ)

/-- `eq:rank-two-cayley` 清除變數分母後的複係數多項式。
令 `d = f.natDegree`，展開為
`f(ζ_j)⁻¹ ∑_{r=0}^d f.coeff r * ζ_j^r * (X-i)^r * (X+i)^(d-r)`。
這避免在多項式環中誤用 `(X+i)⁻¹`；合法圖中正是手稿的 `q_j`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`f.eval (zeta j) = 0` 時整個多項式為 `0`。
* 負數平方根：無；自然數減法：和中 `r ≤ d`，故 `d-r` 不截斷。
* 空型別：和有常數項；`f = 0` 時仍得到 `0`。
陳述須帶 `f.natDegree = n`、`j ≤ n`、`f.eval (zeta j) ≠ 0`；
實係數及首一性另需秩二手稿的係數關係，不在此處當作定義或定理。 -/
noncomputable def cayleyComplex (f : ℂ[X]) (j : ℕ) : ℂ[X] :=
  Polynomial.C ((f.eval (zeta j))⁻¹) *
    ∑ r ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (f.coeff r * zeta j ^ r) *
        (X - Polynomial.C Complex.I) ^ r *
        (X + Polynomial.C Complex.I) ^ (f.natDegree - r)

/-- `eq:rank-two-cayley` 的實多項式版本 `q_j`，逐係數取 `cayleyComplex` 的實部。
手稿的自反關係使其係數為實，此性質須另證；未滿足關係時，取實部是明示的延伸慣例。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`f.eval (zeta j) = 0` 時為零多項式。
* 負數平方根：無；自然數減法：只沿用 `cayleyComplex` 中受界限保護的指數。
* 空型別／空支撐集合：零多項式的係數和為 `0`。
陳述須帶合法圖假設、所稱次數，以及手稿的自反係數關係；若用任意 `f`，須另帶
`∀ r, ((cayleyComplex f j).coeff r).im = 0` 才能把取實部視為原式，否則會捨棄虛部。 -/
noncomputable def q (f : ℂ[X]) (j : ℕ) : ℝ[X] :=
  (cayleyComplex f j).sum fun r a => Polynomial.monomial r a.re

/-- 秩二手稿第 77–80 行的根提升 `z_i = ζ_j (x_i-i)/(x_i+i)`。
只提升給定的實數，不替根集合選排序；後續根向量須自行保留標記與重數。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`x : ℝ` 使分母虛部為 `1`，不會為零。
* 負數平方根：無；自然數減法：無；空型別：無。
重建陳述須帶合法圖、`j ≤ n`、`x` 是 `q f j` 的根及 `f` 的手稿係數假設。 -/
noncomputable def lift (j : ℕ) (x : ℝ) : ℂ :=
  zeta j * (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I))

end RankTwo

namespace EqualCorankTwo

/-- 等長餘秩二手稿 `eq:equal-corank-two-polynomial`，即 `basePoly n 4 e`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：僅非零常數 `2`；負數平方根：無。
* 自然數減法：`n < 2` 時沿用 `basePoly` 的截斷值。
* 空型別／空索引集合：`n < 4` 時沒有自由係數項；`n = 3` 正是手稿的三次式。
陳述須帶 `3 ≤ n`；若要求根為實，另帶實根條件或 `mat (poly n e)` 半正定。 -/
noncomputable def poly (n : ℕ) (e : ℕ → ℝ) : ℝ[X] := basePoly n 4 e

end EqualCorankTwo

namespace CorankTwoBoundary

/-- 秩二手稿 `prop:corank-two-boundary-hermite` 第 165–167 行的
`μ₄ = 4/(n-t) - 3/n`；兩處除法及減法都在 `ℝ` 中進行。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`t = (n : ℝ)` 時第一商為 `0`；`n = 0` 時第二商為 `0`。
* 負數平方根：無；自然數減法：無；空型別：無。
陳述須帶 `4 ≤ n`、`0 < t`、`t < (n : ℝ)`，以及該分支的 `δ = 0` 參數關係。 -/
noncomputable def mu4 (n : ℕ) (t : ℝ) : ℝ := 4 / ((n : ℝ) - t) - 3 / (n : ℝ)

/-- 秩二手稿 `eq:corank-two-boundary-polynomial`：固定第四矩的係數多項式。
`e j` 只用在 `5 ≤ j ≤ n`；第四係數由 `mu4 n t` 決定。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：沿用 `mu4` 的兩個零分母延伸；其餘分母為非零常數 `2,4`。
* 負數平方根：無；自然數減法：`n < 4` 時 `n-4` 截為 `0`，另沿用 `basePoly`。
* 空型別／空索引集合：`n < 5` 時自由係數和為 `0`。
陳述須帶 `4 ≤ n`、`0 < t < (n : ℝ)` 與 `δ = 0` 分支假設；
三點邊界另有手稿專用公式，不能使用此處截斷後的四次矩項。 -/
noncomputable def poly (n : ℕ) (t : ℝ) (e : ℕ → ℝ) : ℝ[X] :=
  basePoly n 5 e + Polynomial.C (((1 / 2 : ℝ) - mu4 n t) / 4) * X ^ (n - 4)

end CorankTwoBoundary

namespace CorankThree

/-- 餘秩三手稿 `eq:corank-three-base-polynomial`，即 `basePoly n 3 e`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：僅非零常數 `2`；負數平方根：無。
* 自然數減法：`n < 2` 時沿用 `basePoly` 的截斷值。
* 空型別／空索引集合：`n < 3` 時沒有自由係數項。
陳述須帶 `4 ≤ n`；插值分支另需 Hermite 半正定與 `3 ≤ d ≤ n` 的秩條件。 -/
noncomputable def poly (n : ℕ) (e : ℕ → ℝ) : ℝ[X] := basePoly n 3 e

/-- 餘秩三手稿第 29–35 行的實線性泛函 `ℒ`：線性延伸 `ℒ(X^j) = p_j`。
用複根冪和的實部組裝，保留重數；不需先為實根選排序。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：無；負數平方根：無；自然數減法：無。
* 空型別／空根集合：`f` 為零或常數多項式時，此泛函為零。
手稿陳述須令 `f = poly n e`、`4 ≤ n`，並帶所有根為實或 Hermite 半正定假設；
對任意實多項式仍是線性泛函，但不能無條件當作對實根的求和或正泛函。 -/
noncomputable def L (f : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton ℝ ℝ (powerSum f j).re

/-- `eq:corank-three-orthogonal-polynomials` 的 `b_j = X^j - p_j/n - p_{j+1}X`。
取 `n = f.natDegree` 以免另傳不一致的次數；`j` 保留手稿從 `2` 起算的下標。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：`f.natDegree = 0` 時常數修正商為 `0`；此時所有冪和也為 `0`，故為 `X^j`。
* 負數平方根：無；自然數減法：無；空型別：無。
陳述須令 `f = poly n e`、`4 ≤ n`、`f.natDegree = n`，並帶
Hermite 半正定、`d = (mat f).rank`、`3 ≤ d`、`2 ≤ j < d`；正交性不在定義中。 -/
noncomputable def b (f : ℝ[X]) (j : ℕ) : ℝ[X] :=
  X ^ j - Polynomial.C ((powerSum f j).re / (f.natDegree : ℝ)) -
    Polynomial.C (powerSum f (j + 1)).re * X

/-- `eq:corank-three-normalization` 的 `B_c = ∑_{j=2}^{d-1} c_j b_j`。
以 `d = k+2` 避免型別中的自然數減法；`c i` 是手稿的 `c_{i+2}`，未選根順序。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：沿用 `b` 在 `f.natDegree = 0` 的延伸；負數平方根：無。
* 自然數減法：無；空型別：`k = 0` 時為空和 `0`；`c = 0` 時也是 `0`。
陳述須帶 `f = poly n e`、`4 ≤ n`、`f.natDegree = n`、Hermite 半正定、
`(mat f).rank = k+2`、`1 ≤ k`；正規化重建另須 `c ≠ 0`。 -/
noncomputable def B {k : ℕ} (f : ℝ[X]) (c : Fin k → ℝ) : ℝ[X] :=
  ∑ i, Polynomial.C (c i) * b f (i.val + 2)

/-- `eq:corank-three-normalization` 的 `N(c) = ℒ(B_c²)`，不把 `N > 0` 藏入定義。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：只沿用 `b` 的零次數延伸；負數平方根：無。
* 自然數減法：無；空型別：`k = 0` 時為 `0`；`c = 0` 或 `f` 為常數時亦為 `0`。
陳述須帶 `B` 所列的多項式、半正定及秩假設，並帶 `c ≠ 0` 才能使用正規化；
沒有實根條件時不可宣稱非負；要除以其平方根時須另帶或證得 `0 < N f c`。 -/
noncomputable def N {k : ℕ} (f : ℝ[X]) (c : Fin k → ℝ) : ℝ := L f (B f c ^ 2)

/-- `eq:corank-three-lowdegree` 的 `A(c) = ℒ(X B_c²) + p₃ N(c)`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：只沿用 `b` 的零次數延伸；負數平方根：無；自然數減法：無。
* 空型別：`k = 0` 時為 `0`；零係數向量也給 `0`。
手稿插值陳述須帶 `B` 所列的多項式、半正定、秩及非零係數假設；
此處只是實數值，沒有把方程 `A(c) = 0` 當作恆等式。 -/
noncomputable def A {k : ℕ} (f : ℝ[X]) (c : Fin k → ℝ) : ℝ :=
  L f (X * B f c ^ 2) + (powerSum f 3).re * N f c

/-- `eq:corank-three-lowdegree` 的 `C(c) = ℒ(B_c³) + N(c) ℒ(X² B_c)`。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零：只沿用 `b` 的零次數延伸；負數平方根：無；自然數減法：無。
* 空型別：`k = 0` 時為 `0`；零係數向量也給 `0`。
手稿插值陳述須帶 `B` 所列的多項式、半正定、秩及非零係數假設；
此處只是實數值，沒有把方程 `C(c) = 0` 當作恆等式。 -/
noncomputable def C {k : ℕ} (f : ℝ[X]) (c : Fin k → ℝ) : ℝ :=
  L f (B f c ^ 3) + N f c * L f (X ^ 2 * B f c)

/-- 餘秩三手稿 `lem:corank-three-interpolation` 第 60–61 行的
`y_i = B_c(x_i)/√N(c)`，在給定實數 `x` 的值。
根向量的標記、順序及重數須由呼叫端保留，此處不做選根。

Value when the manuscript's conditions fail (closed list, only these):
* 除以零及負數平方根：`N f c ≤ 0` 時平方根為 `0`，商也為 `0`，是占位值。
* 自然數減法：無；空型別：`k = 0` 時 `B = N = 0`，故為 `0`。
重建陳述須帶 `B` 所列假設、`0 < N f c`、`x` 是 `f` 的實根，
以及 `A f c = 0`、`C f c = 0`。此定義不宣稱重建滿足任何投影或矩條件。 -/
noncomputable def y {k : ℕ} (f : ℝ[X]) (c : Fin k → ℝ) (x : ℝ) : ℝ :=
  (B f c).eval x / Real.sqrt (N f c)

end CorankThree

/-! 少數基本檢查：只檢查定義的非負性、占位值與具體數值。 -/

theorem powerSum_zero (j : ℕ) : powerSum 0 j = 0 := by
  simp [powerSum]

theorem basePoly_zero (e : ℕ → ℝ) : basePoly 0 4 e = Polynomial.C (1 / 2 : ℝ) := by
  norm_num [basePoly]
  rw [← Polynomial.C_1, ← Polynomial.C_sub]
  norm_num

theorem RankTwo.S_nonneg (g t : ℝ) : 0 ≤ RankTwo.S g t := Real.sqrt_nonneg _

theorem RankTwo.S_of_mul_nonpos {g t : ℝ} (h : g * t ≤ 0) : RankTwo.S g t = 0 :=
  Real.sqrt_eq_zero_of_nonpos h

theorem RankTwo.q_of_eval_eq_zero {f : ℂ[X]} {j : ℕ} (h : f.eval (RankTwo.zeta j) = 0) :
    RankTwo.q f j = 0 := by
  simp [RankTwo.q, RankTwo.cayleyComplex, h]

theorem CorankThree.N_zero (k : ℕ) (f : ℝ[X]) : CorankThree.N f (0 : Fin k → ℝ) = 0 := by
  simp [CorankThree.N, CorankThree.B]

theorem CorankThree.y_of_N_nonpos {k : ℕ} {f : ℝ[X]} {c : Fin k → ℝ}
    (h : CorankThree.N f c ≤ 0) (x : ℝ) : CorankThree.y f c x = 0 := by
  simp [CorankThree.y, Real.sqrt_eq_zero_of_nonpos h]

example : (basePoly 4 4 (fun _ => 3)).coeff 0 = 3 := by
  norm_num [basePoly]

end FixedPoints.Hermite
