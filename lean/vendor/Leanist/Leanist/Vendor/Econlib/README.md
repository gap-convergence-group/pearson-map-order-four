# 來源

來源儲存庫：`danlyng/Econlib`；commit：`003655c`；授權：Apache-2.0（本目錄的 [LICENSE](LICENSE)）。

| 本目錄檔案 | 原始路徑 |
| --- | --- |
| `FreudenthalTriangulation.lean` | `Econlib/Math/Combinatorics/FreudenthalTriangulation.lean` |
| `CubicalSperner.lean` | `Econlib/Math/Combinatorics/CubicalSperner.lean` |
| `ConvexHomeomorph.lean` | `Econlib/Math/Topology/ConvexHomeomorph.lean` |
| `Brouwer.lean` | `Econlib/Math/Topology/Brouwer.lean` |

匯入時已移除模組標頭（`module`、`public import` 的 `public`、`@[expose] public section`），並將內部匯入名稱改為 `Leanist.Vendor.Econlib.*`；保留版權標頭與來源註解。

# Changes for Mathlib v4.34.1

- `FreudenthalTriangulation.lean` — `KuhnSimplex.faceAdj_invol`：在 `convert` 後加入 `congr 1`，完成新版留下的函數更新值等式。
- `FreudenthalTriangulation.lean` — `KuhnSimplex.faceAdj_shared_vertices`：以既有的 `finRotate_pred_eq` 明確改寫末端旋轉值，取代不再能完成證明的 `convert_to`／`simp`。
- `FreudenthalTriangulation.lean` — `KuhnSimplex.fullyColored_rainbow_count`：明確使用 `Set.card_ne_eq`，計算刪去一個元素後的基數，避免依賴新版已改變的自動簡化。
- `FreudenthalTriangulation.lean` — `KuhnSimplex.not_fullyColored_rainbow_zero_or_two`：三處基數證明明確使用 `Set.card_ne_eq`，處理相同的自動簡化差異。
- `FreudenthalTriangulation.lean` — `KuhnSimplex.not_fullyColored_rainbow_zero_or_two`：五處分支後的雙重否定簡化改用 `try simp only`，容許沒有雙重否定可化簡的分支。
- `CubicalSperner.lean` — `projectSimplex_vertex_eq`：先以 `omega` 證明兩側條件等價，再用 `simp only` 改寫並以 `rfl` 完成，取代新版無法完成的四分支 `split_ifs` 證明。
- `CubicalSperner.lean` — `liftSimplex_vertex_childEmbed`：直接以排列座標等式 `h_pl` 與 `Nat.add_lt_add_iff_right` 簡化，避免依賴新版已改變的 `split_ifs` 分支。

`ConvexHomeomorph.lean` 與 `Brouwer.lean` 無需修改即可編譯。上述修正皆位於證明內，所有定理陳述維持不變。

四個檔案皆已使用 `lake env lean`（搭配 `-o`、`-i` 產生匯入檔）逐一編譯通過，未執行整個套件的 `lake build`。獨立暫存檔匯入 `Leanist.Vendor.Econlib.Brouwer` 後，`#print axioms fixedPointUnitCube` 與 `#print axioms brouwerFixedPoint` 均只列出 `propext`、`Classical.choice`、`Quot.sound`；兩個定理皆位於全域命名空間。暫存檔已刪除，完整輸出見套件根目錄的 `result_vendor.txt`。
