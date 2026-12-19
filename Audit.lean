/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All four public theorems in `Solution.lean` depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (with zero `sorryAx`, zero `Lean.ofReduceBool` /
   `native_decide`, and zero custom axioms).
2. `Challenge.lean` and `Solution.lean` share identical public definition blocks for
   `PebbleDistribution`, `NumberOfPebbles`, `IsPebblingMove`, `PebblePath`, `ExistsPebblePath`,
   `IsReachable`, and `PebblingNumber`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``PebblingNumberConjecture.pebbling_number_conjecture,
    ``PebblingNumberConjecture.bipartite_square_unbounded_excess,
    ``PebblingNumberConjecture.appozai_2026_bipartite_square_theorem,
    ``PebblingNumberConjecture.pebblingNumber_mem_admissible
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let defMarker := "noncomputable def PebblingNumber [Fintype V] (G : SimpleGraph V) (_hG : G.Connected) : ℕ :=\n  sInf { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }"
  let chalTail := (chalSrc.splitOn "namespace PebblingNumberConjecture").drop 1
  let solTail := (solSrc.splitOn "namespace PebblingNumberConjecture").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean definition block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Definition marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `namespace PebblingNumberConjecture` block"

#check PebblingNumberConjecture.pebbling_number_conjecture
#check PebblingNumberConjecture.bipartite_square_unbounded_excess
#check PebblingNumberConjecture.appozai_2026_bipartite_square_theorem
#check PebblingNumberConjecture.pebblingNumber_mem_admissible
