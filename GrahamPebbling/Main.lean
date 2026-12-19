/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module
public import GrahamPebbling.ProductLoss
public import GrahamPebbling.FactorPrice

@[expose] public section

/-!
# End-to-End Refutation of Graham's Conjecture on Bipartite Squares

This module combines:
- `Balance.lean` (balance certificate),
- `Model.lean` (ordinary graph pebbling, Cartesian products, `HasExactPrice`, `UniversalGraham`),
- `PlayBalance.lean` (finite-play conservation, rank-weight dissipation, crossing bound via `BipartiteBalance.crossing_count`),
- `WordGraph.lean` (symbolic finite graph family `J(L)` with `Connected`, `Bipartite`, `selection_lemma`),
- `ProductLoss.lean` (product unreachability on `J(L) □ J(L)` for all `L ≥ 2^21` via `BipartiteBalance.balance_certificate`,
  `BipartiteBalance.arc_rate`, `BipartiteBalance.crossing_count`, and `BipartiteBalance.square_contradiction`), and
- `FactorPrice.lean` (exact ordinary pebbling number `π(J(L)) = 2^D` for all `L ≥ 4`).

Core Lean 4.34.1 end-to-end refutation module.
-/

namespace BipartiteSquare

/-- Main parametric theorem:
    For every `L ≥ 2^21`, the finite simple graph `J(L)` is connected and bipartite with exact
    ordinary pebbling number `F = 2^D`, and the explicit board `X0` on `J(L) □ J(L)` has total mass
    `F^2 + (3L - 24U)B - 1`, places no 1- or 2-pebble piles anywhere, and fails to solve `(p_D, p_D)`. -/
theorem main_parametric_bipartite_square_disproof (L : Nat) (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    Connected (JGraph L hL) ∧
    Bipartite (JGraph L hL) ∧
    HasExactPrice (JGraph L hL) (FParam L) ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) =
      FParam L * FParam L + (3 * L - 24 * UParam) * BParam L - 1 ∧
    (∀ p, X0 hL p = 0 ∨ 3 ≤ X0 hL p) ∧
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) (pD L, pD L) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  refine ⟨JGraph_connected hL, JGraph_bipartite hL, factor_exact_price hL,
          (X0_mass hL21).2, ?_, X0_not_solves hL21⟩
  intro p
  rcases X0_support_no_one_two hL21 p with h0 | h3 | hge3
  · exact Or.inl h0
  · exact Or.inr (by omega)
  · exact Or.inr hge3

/-- Exact-budget specialization: for every `L ≥ 2^21`, there is a losing board of mass exactly
    `π(J(L))^2 = F^2` on the bipartite square `J(L) □ J(L)`. -/
theorem main_exact_budget_disproof (L : Nat) (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    Connected (JGraph L hL) ∧
    Bipartite (JGraph L hL) ∧
    HasExactPrice (JGraph L hL) (FParam L) ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) = FParam L * FParam L ∧
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) (pD L, pD L) := by
  have hL := (L_ge_2pow21_bounds hL21).1
  rcases X0Exact_mass_and_loss hL21 with ⟨hmass, hloss⟩
  exact ⟨JGraph_connected hL, JGraph_bipartite hL, factor_exact_price hL, hmass, hloss⟩

/-- Unbounded additive excess on bipartite squares: for every prescribed gap `G : Nat`, there exists
    a finite connected bipartite graph `J` with exact ordinary pebbling number `P` and a board `X`
    on `J □ J` of mass at least `P^2 + G` (with no 1- or 2-pebble piles) that fails to solve some target `t`. -/
theorem main_unbounded_additive_gap (G : Nat) :
    ∃ (V : Type) (J : Graph V) (P : Nat) (X : Board (V × V)) (t : V × V),
      Connected J ∧ Bipartite J ∧ HasExactPrice J P ∧
      P * P + G ≤ mass (Cart J J) X ∧
      (∀ p, X p = 0 ∨ 3 ≤ X p) ∧
      ¬ Solves (Cart J J) X t := by
  let L := G + 2 ^ 21
  have hL21 : 2 ^ 21 ≤ L := by omega
  rcases main_parametric_bipartite_square_disproof L hL21 with
    ⟨hconn, hbip, hprice, hmass, hsupp, hloss⟩
  let hL := (L_ge_2pow21_bounds hL21).1
  have hB : 1 ≤ BParam L := two_pow_pos _
  have hU : UParam = 65536 := rfl
  have hgap : G + 1 ≤ (3 * L - 24 * UParam) * BParam L := by
    have h1 : G + 1 ≤ 3 * L - 24 * UParam := by omega
    have h2 : (3 * L - 24 * UParam) * 1 ≤ (3 * L - 24 * UParam) * BParam L :=
      Nat.mul_le_mul_left _ hB
    omega
  refine ⟨JVert L, JGraph L hL, FParam L, X0 hL, (pD L, pD L),
          hconn, hbip, hprice, ?_, hsupp, hloss⟩
  omega

/-- Closed, zero-hypothesis refutation of Graham's conjecture specialized to squares of
    identical connected bipartite graphs. -/
theorem refutes_universal_graham_square_bipartite : ¬ UniversalGrahamSquareBipartite := by
  have hL21 : 2 ^ 21 ≤ 2 ^ 21 := Nat.le_refl _
  rcases main_exact_budget_disproof (2 ^ 21) hL21 with ⟨hconn, hbip, hprice, hmass, hloss⟩
  let hL := (L_ge_2pow21_bounds hL21).1
  exact (refute_graham_from_square_witness (JGraph (2 ^ 21) hL) (FParam (2 ^ 21))
    hconn hbip hprice.2.1 (X0Exact hL) (pD (2 ^ 21), pD (2 ^ 21)) (by omega) hloss).1

/-- Closed, zero-hypothesis refutation of ordinary universal Graham's pebbling conjecture. -/
theorem refutes_universal_graham : ¬ UniversalGraham :=
  fun h => refutes_universal_graham_square_bipartite (universalGraham_implies_square_bipartite h)

end BipartiteSquare
