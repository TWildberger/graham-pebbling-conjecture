# Disproof of Graham's Pebbling Conjecture — Lean 4.36.0 Mathlib & `FormalConjectures` Bridge

An unconditional, `sorry`-free, custom-axiom-free, and `native_decide`-free **Lean 4 (`v4.36.0`)** package bridging **Sulaiman Appozai's December 2026 bipartite-square counterexample** ([Hexagon `2612.03582v1`](https://hexagonmath.org/2612.03582v1); Apache-2.0 Core Lean `4.34.1` archive [`Appozai/Graph-Pebbling`](https://github.com/Appozai/Graph-Pebbling), Zenodo [`10.5281/zenodo.25340584`](https://doi.org/10.5281/zenodo.25340584)) directly to **stock Mathlib `SimpleGraph`** (`SimpleGraph.Connected`, `SimpleGraph.IsBipartite`, `SimpleGraph.boxProd`) and Google DeepMind's [`FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PebblingNumberConjecture.lean).

## Attribution & Provenance

- **Mathematical Construction & Core Lean `4.34.1` Proof:** Sulaiman Appozai (2026), *"Counterexamples to Graham's pebbling conjecture"* ([Hexagon `2612.03582v1`](https://hexagonmath.org/2612.03582v1), [`Appozai/Graph-Pebbling`](https://github.com/Appozai/Graph-Pebbling), Apache-2.0). Ported cleanly to Lean `4.36.0` `module` headers in `GrahamPebbling/{Balance,Model,PlayBalance,WordGraph,ProductLoss,FactorPrice,Main}.lean`.
- **Stock-Mathlib `SimpleGraph` & `FormalConjectures` Semantic Bridge (`GrahamPebbling/Bridge.lean`, `Challenge.lean`, `Solution.lean`, `Audit.lean`):** Tyler Wildberger (2026, Apache-2.0). Translates `BipartiteSquare.Graph` and `Cart` to Mathlib `SimpleGraph`, `G.IsBipartite`, and `G □ H`, proves universal non-vacuity of the `sInf` admissible budget set on `ℕ` (`card V * 2 ^ card V + 1` suffices on every finite connected `SimpleGraph`, ruling out `sInf ∅ = 0`), and discharges `FormalConjectures`'s `PebblingNumberConjecture` specification verbatim.

## Main Verified Theorems (`Challenge.lean` / `Solution.lean`)

Using the verbatim definitions of `PebbleDistribution`, `NumberOfPebbles`, `IsPebblingMove`, `PebblePath`, `ExistsPebblePath`, `IsReachable`, and `PebblingNumber` from `FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`:

```lean
/-- Disproof of Graham's pebbling number conjecture (`FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`). -/
theorem PebblingNumberConjecture.pebbling_number_conjecture :
    ¬ ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected),
      PebblingNumber (G □ H) (hG.boxProd hH) ≤
        PebblingNumber G hG * PebblingNumber H hH

/-- Unbounded additive excess on Cartesian squares of finite connected bipartite graphs. -/
theorem PebblingNumberConjecture.bipartite_square_unbounded_excess (K : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (hG : G.Connected),
      G.IsBipartite ∧
      PebblingNumber G hG * PebblingNumber G hG + K <
        PebblingNumber (G □ G) (hG.boxProd hG)

/-- Quantitative Theorem 1.1 of Appozai (2026) in stock Mathlib `SimpleGraph` for all `L ≥ 2^21`. -/
theorem PebblingNumberConjecture.appozai_2026_bipartite_square_theorem (L : ℕ) (hL21 : 2 ^ 21 ≤ L) :
    let m := 2 ^ L - 1
    let h := 4 * m ^ 2
    let D := (m + 3) * h
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (hG : G.Connected),
      G.IsBipartite ∧
      PebblingNumber G hG = 2 ^ D ∧
      2 ^ (2 * D) + (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) ≤
        PebblingNumber (G □ G) (hG.boxProd hG)

/-- Explicit `sInf` non-vacuity guard on every finite connected `SimpleGraph`. -/
theorem PebblingNumberConjecture.pebblingNumber_mem_admissible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∀ D : PebbleDistribution V, NumberOfPebbles D = PebblingNumber G hG →
      ∀ v : V, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v
```

## Multi-Kernel Verification (`leanprover/lean4:v4.36.0`)

- `Challenge.lean` imports stock `Mathlib` exclusively.
- `comparator.json` declares zero `definition_names` holes (enforcing full definitional equality across all `PebblingNumberConjecture` definitions) and restricts `permitted_axioms` strictly to `["propext", "Quot.sound", "Classical.choice"]`.
- `Audit.lean` enforces compile-time `collectAxioms` verification and a compile-time source prefix check between `Challenge.lean` and `Solution.lean`.
- Verified across all six independent proof kernels bundled with `leanprover/lean4:v4.36.0` (`844,825` `leanexport` NDJSON records, `5,747` exported closed-cone declarations, `0` `sorryAx`, `0` `Lean.ofReduceBool` / `native_decide`):
  1. `leanchecker Solution` (`15.35s`)
  2. `leanchecker-paranoid Solution` (`15.39s`)
  3. `lean4lean --import` (`12.57s`, `checked 5747 declarations`)
  4. `nanoda_bin` (`5.64s`, `Checked 6353 declarations with no typechecker errors`)
  5. `con-leche --verified` (`4.21s`, `accepted 5746 declarations (--verified)`)
  6. `con-ron --verified` (`6.63s`, `accepted 5746 declarations (--verified)`)

## Reproducing the Build & Six-Kernel Audit

```bash
lake exe cache get
lake build
lake env leanchecker --fresh Solution
# Linux (with bubblewrap sandbox, matching Palomar CI):
./scripts/verify-comparator.sh
lake comparator --paranoid
```
