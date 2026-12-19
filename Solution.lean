/-
Copyright 2025 The Formal Conjectures Authors (original `PebblingNumberConjecture` specification);
2026 Tyler Wildberger (stock-Mathlib solution & bridge discharging `Challenge.lean`).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import GrahamPebbling.Bridge

/-!
# Disproof of Graham's Pebbling Conjecture (`Solution.lean`)

The public definitions and theorem headers below match `Challenge.lean` verbatim and are
discharged unconditionally via `GrahamPebbling.Bridge` (bridging Sulaiman Appozai's 2026
bipartite-square counterexample $J(L)$ to Mathlib `SimpleGraph` and `FormalConjectures`).
-/

@[expose] public section

namespace PebblingNumberConjecture

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

/--
A Pebble distribution is an assignment of zero or more pebbles to each of the vertices.
-/
def PebbleDistribution (V : Type) := V → ℕ

/--
The number of pebbles of a distribution is the total number summed over all vertices.
-/
def NumberOfPebbles [Fintype V] : (PebbleDistribution V) → ℕ := fun D => ∑ v, D v

/--
A pebbling move on a graph consists of choosing a vertex with at least two pebbles, removing
two pebbles from it, and adding one to an adjacent vertex (the second removed pebble is discarded
from play).
-/
def IsPebblingMove (G : SimpleGraph V) (A B : PebbleDistribution V) : Prop :=
    ∃ v w : V, (A v) ≥ 2 ∧ G.Adj v w ∧
    B = (fun u =>
      if u = w then A u + 1
      else if u = v then A u - 2
      else A u)

/--
A pebble path is a series of pebbling moves.
-/
inductive PebblePath {α : Type} (r : α → α → Prop) : α → α → Type
  | refl (a : α) : PebblePath r a a
  | step {a b c : α} (p : PebblePath r a b) (h : r b c) : PebblePath r a c

/--
Indicates whether there exists a sequence of pebbling moves transforming one pebble distribution
to another.
-/
def ExistsPebblePath {α : Type} (r : α → α → Prop) (a b : α) : Prop :=
  Nonempty (PebblePath r a b)

/--
A pebble distribution `B` is reachable from another pebble distribution `A`, if there exists a
sequence of pebbling moves transforming the first into the second.
-/
def IsReachable (G : SimpleGraph V) (A B : PebbleDistribution V) : Prop :=
  ExistsPebblePath (IsPebblingMove G) A B

/--
The pebbling number of a connected graph `G` is the least natural number `n` such that, for
every initial pebble distribution with `n` pebbles and every target vertex, a distribution
is reachable in which the target has at least one pebble.

Connectedness is part of the domain: on a disconnected graph with at least two vertices, no
finite number of pebbles can guarantee reaching every target.
-/
noncomputable def PebblingNumber [Fintype V] (G : SimpleGraph V) (_hG : G.Connected) : ℕ :=
  sInf { n | ∀ D, NumberOfPebbles D = n → ∀ v, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v }

private theorem existsPebblePath_iff_reflTransGen {α : Type} (r : α → α → Prop) (a b : α) :
    ExistsPebblePath r a b ↔ Relation.ReflTransGen r a b := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | refl => exact .refl
    | step _ h ih => exact ih.tail h
  · intro h
    induction h with
    | refl => exact ⟨.refl _⟩
    | tail _ h ih =>
      obtain ⟨p⟩ := ih
      exact ⟨.step p h⟩

private theorem isReachable_iff_reachRTG {W : Type} [DecidableEq W]
    (H : SimpleGraph W) (A B : PebbleDistribution W) :
    IsReachable H A B ↔ GrahamPebbling.Bridge.ReachRTG H A B := by
  have hmove : IsPebblingMove H = GrahamPebbling.Bridge.Move H := rfl
  unfold IsReachable GrahamPebbling.Bridge.ReachRTG
  rw [hmove]
  exact existsPebblePath_iff_reflTransGen _ A B

private theorem pebblingNumber_eq_bridge {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hH : H.Connected) :
    PebblingNumber H hH = GrahamPebbling.Bridge.pebblingNum H := by
  unfold PebblingNumber GrahamPebbling.Bridge.pebblingNum GrahamPebbling.Bridge.AdmissibleBudgets
  congr 1
  ext n
  constructor
  · intro hn D hD v
    obtain ⟨D', hr, hv⟩ := hn D hD v
    exact ⟨D', (isReachable_iff_reachRTG H D D').mp hr, hv⟩
  · intro hn D hD v
    obtain ⟨D', hr, hv⟩ := hn D hD v
    exact ⟨D', (isReachable_iff_reachRTG H D D').mpr hr, hv⟩

/--
Disproof of Graham's pebbling number conjecture (`FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`):
it is false that for all finite connected graphs `G` and `H`, the pebbling number of their
Cartesian product `G □ H` is at most `π(G) * π(H)`.
-/
theorem pebbling_number_conjecture :
    ¬ ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected),
      PebblingNumber (G □ H) (hG.boxProd hH) ≤
        PebblingNumber G hG * PebblingNumber H hH := by
  intro hall
  apply GrahamPebbling.Bridge.pebbling_number_conjecture_false
  intro V W _ _ _ _ G H hG hH
  have h := hall G H hG hH
  simpa only [pebblingNumber_eq_bridge] using h

/--
Unbounded additive failure on bipartite Cartesian squares (Appozai 2026): for every `K : ℕ`,
there exists a finite connected bipartite graph `G` such that `π(G)^2 + K < π(G □ G)`.
-/
theorem bipartite_square_unbounded_excess (K : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (hG : G.Connected),
      G.IsBipartite ∧
      PebblingNumber G hG * PebblingNumber G hG + K <
        PebblingNumber (G □ G) (hG.boxProd hG) := by
  obtain ⟨W, instFW, instDec, H, hH, hbip, hlt⟩ :=
    GrahamPebbling.Bridge.bipartite_square_unbounded_excess K
  refine ⟨W, instFW, instDec, H, hH, hbip, ?_⟩
  simpa only [pebblingNumber_eq_bridge] using hlt

/--
Quantitative bipartite-square theorem of Sulaiman Appozai (2026, Theorem 1.1, Hexagon `2612.03582v1`)
in stock Mathlib `SimpleGraph`: for every `L ≥ 2^21`, with `m = 2^L - 1`, `h = 4 * m^2`, and
`D = (m + 3) * h`, there exists a finite connected bipartite graph `G` with `π(G) = 2^D` and
`π(G □ G) ≥ 2^(2D) + (3L - 24 * 2^16) * 2^(L - 1)`.
-/
theorem appozai_2026_bipartite_square_theorem (L : ℕ) (hL21 : 2 ^ 21 ≤ L) :
    let m := 2 ^ L - 1
    let h := 4 * m ^ 2
    let D := (m + 3) * h
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (hG : G.Connected),
      G.IsBipartite ∧
      PebblingNumber G hG = 2 ^ D ∧
      2 ^ (2 * D) + (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) ≤
        PebblingNumber (G □ G) (hG.boxProd hG) := by
  dsimp only
  obtain ⟨W, instFW, instDec, H, hH, hbip, hπ, hπSq⟩ :=
    GrahamPebbling.Bridge.appozai_2026_bipartite_square_theorem L hL21
  refine ⟨W, instFW, instDec, H, hH, hbip, ?_, ?_⟩
  · simpa only [pebblingNumber_eq_bridge] using hπ
  · simpa only [pebblingNumber_eq_bridge] using hπSq

/--
Non-vacuity guard for `sInf` on `ℕ`: for every finite connected graph `G`, `PebblingNumber G hG`
itself belongs to the admissible pebbling-budget set (ruling out `sInf (∅ : Set ℕ) = 0`).
-/
theorem pebblingNumber_mem_admissible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∀ D : PebbleDistribution V, NumberOfPebbles D = PebblingNumber G hG →
      ∀ v : V, ∃ D', IsReachable G D D' ∧ 1 ≤ D' v := by
  intro D hsum v
  rw [pebblingNumber_eq_bridge G hG] at hsum
  have hmem := GrahamPebbling.Bridge.pebblingNum_mem_admissible G hG
  obtain ⟨D', hreach, hv⟩ := hmem D hsum v
  exact ⟨D', (isReachable_iff_reachRTG G D D').mpr hreach, hv⟩

end PebblingNumberConjecture
