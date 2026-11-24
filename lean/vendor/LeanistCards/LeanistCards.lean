/-
LeanistCards — Leanist 定理卡片生成程式碼所需的 Lean 端工具。只依賴 Lean 核心。

`exact_reverting e`：revert 區域情境中的全部假設（略過實作細節用的輔助宣告），
再以 `e` 收尾。生成的卡片寫成
`theorem X : <statement> := by exact_reverting @Proofs.X.solution`，
即使 section 的 `variable` 或 intro 進來的 binder 在情境中，
revert 後的目標仍是全稱化的陳述，與 `solution` 的型別吻合；型別不符則報錯。

Adapted from anthropics/fermats-last-theorem P2M/Util.lean (`p2m_exact_reverting`), Apache-2.0.
-/
import Lean

namespace LeanistCards

open Lean Elab Tactic Meta in
/-- revert 全部區域假設後，以給定項收尾目標。 -/
elab "exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then
      throwError "exact_reverting: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []

end LeanistCards
