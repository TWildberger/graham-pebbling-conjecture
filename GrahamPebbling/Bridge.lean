/-
Copyright 2026 Tyler Wildberger.
Semantic bridge from Sulaiman Appozai's Core Lean pebbling counterexample (`GrahamPebbling.Main`,
Apache-2.0) to stock Mathlib `SimpleGraph` (`SimpleGraph.Connected`, `SimpleGraph.IsBipartite`,
`SimpleGraph.boxProd`) and Google DeepMind's `FormalConjectures` `PebblingNumber` specification.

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
public import GrahamPebbling.Main

@[expose] public section

namespace GrahamPebbling.Bridge

open SimpleGraph BipartiteSquare

/-! ## 1. Mathlib `SimpleGraph` Counterpart of `FormalConjectures` Pebbling Semantics -/

/-- One pebbling move on `G : SimpleGraph V`, matching `PebblingNumberConjecture.IsPebblingMove`
in `FormalConjectures/Wikipedia/PebblingNumberConjecture.lean` verbatim. -/
def Move {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : V → ℕ) : Prop :=
  ∃ v w : V, A v ≥ 2 ∧ G.Adj v w ∧
    B = fun u =>
      if u = w then A u + 1
      else if u = v then A u - 2
      else A u

/-- Reflexive-transitive closure of `Move G`. -/
abbrev ReachRTG {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : V → ℕ) : Prop :=
  Relation.ReflTransGen (Move G) A B

/-- Set of pebble budgets `n` sufficient to reach every target vertex on `G`. -/
def AdmissibleBudgets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Set ℕ :=
  { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ v : V, ∃ D', ReachRTG G D D' ∧ 1 ≤ D' v }

/-- Mathlib `sInf`-based pebbling number matching `PebblingNumberConjecture.PebblingNumber`. -/
noncomputable def pebblingNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf (AdmissibleBudgets G)

/-! ## 2. Universal Non-Vacuity (`AdmissibleBudgets G` is Nonempty on Finite Connected Graphs)

Because `sInf (∅ : Set ℕ) = 0` in Lean/Mathlib, proving a genuine lower bound on `sInf` requires
establishing that `AdmissibleBudgets G` is nonempty for every finite connected graph `G`. -/

theorem reachRTG_push_edge {V : Type} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    (hadj : G.Adj u w) :
    ∀ (k : ℕ) (D : V → ℕ), 2 * k ≤ D u → ∃ D', ReachRTG G D D' ∧ D w + k ≤ D' w
  | 0, D, _ => ⟨D, .refl, by omega⟩
  | k + 1, D, hD => by
      have huw : u ≠ w := G.ne_of_adj hadj
      let D₁ : V → ℕ := fun x =>
        if x = w then D x + 1
        else if x = u then D x - 2
        else D x
      have hmove : Move G D D₁ := ⟨u, w, by omega, hadj, rfl⟩
      have hD₁u : D₁ u = D u - 2 := by simp [D₁, huw]
      have hD₁w : D₁ w = D w + 1 := by simp [D₁]
      obtain ⟨D', hreach, hle⟩ := reachRTG_push_edge hadj k D₁ (by omega)
      exact ⟨D', .head hmove hreach, by omega⟩

theorem reachRTG_push_walk {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (D : V → ℕ),
      2 ^ p.length ≤ D u → ∃ D', ReachRTG G D D' ∧ 1 ≤ D' v
  | _, _, .nil, D, hD => ⟨D, .refl, by simpa using hD⟩
  | u, _, .cons hadj q, D, hD => by
      have hlen : 2 * 2 ^ q.length ≤ D u := by
        simpa [SimpleGraph.Walk.length_cons, Nat.pow_succ, Nat.mul_comm] using hD
      obtain ⟨D₁, hr₁, hw₁⟩ := reachRTG_push_edge hadj (2 ^ q.length) D hlen
      obtain ⟨D', hr₂, hv⟩ := reachRTG_push_walk q D₁ (by omega)
      exact ⟨D', hr₁.trans hr₂, hv⟩

theorem card_mul_two_pow_succ_mem_admissible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    Fintype.card V * 2 ^ Fintype.card V + 1 ∈ AdmissibleBudgets G := by
  intro D hsum v
  have hex : ∃ u : V, 2 ^ Fintype.card V ≤ D u := by
    by_contra hno
    have hlt : ∀ x : V, D x < 2 ^ Fintype.card V :=
      fun x => Nat.lt_of_not_ge (fun hx => hno ⟨x, hx⟩)
    have hle : (∑ x : V, D x) ≤ ∑ _x : V, 2 ^ Fintype.card V :=
      Finset.sum_le_sum (fun x _ => Nat.le_of_lt (hlt x))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  obtain ⟨u, hu⟩ := hex
  obtain ⟨w⟩ := hG.preconnected u v
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hnodup : p.support.Nodup := hp.support_nodup
  have hsupp_le : p.support.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ _
  have hplen : p.length ≤ Fintype.card V := by
    have := SimpleGraph.Walk.length_support p
    omega
  have hpow : 2 ^ p.length ≤ D u :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hplen) hu
  exact reachRTG_push_walk p D hpow

theorem admissibleBudgets_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    (AdmissibleBudgets G).Nonempty :=
  ⟨Fintype.card V * 2 ^ Fintype.card V + 1, card_mul_two_pow_succ_mem_admissible G hG⟩

theorem pebblingNum_mem_admissible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    pebblingNum G ∈ AdmissibleBudgets G :=
  Nat.sInf_mem (admissibleBudgets_nonempty G hG)

/-! ## 3. Exact Structural Translation: `BipartiteSquare.Graph` ↔ Mathlib `SimpleGraph` -/

/-- Canonical `Fintype` instance induced by `G.verts` and `G.nodup`. -/
@[instance_reducible]
def fintypeOfGraph {V : Type} (G : BipartiteSquare.Graph V) : Fintype V :=
  ⟨⟨G.verts, G.nodup⟩, G.complete⟩

/-- Canonical Mathlib `SimpleGraph V` underlying `G : BipartiteSquare.Graph V`. -/
def toSimpleGraph {V : Type} (G : BipartiteSquare.Graph V) : SimpleGraph V where
  Adj := G.adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := ⟨G.irrefl⟩

@[simp]
theorem toSimpleGraph_adj {V : Type} (G : BipartiteSquare.Graph V) (u v : V) :
    (toSimpleGraph G).Adj u v ↔ G.adj u v := Iff.rfl

/-- `toSimpleGraph` commutes with Cartesian / box products (`Cart` ↔ `SimpleGraph.boxProd`). -/
theorem toSimpleGraph_cart {V W : Type} (G : BipartiteSquare.Graph V)
    (H : BipartiteSquare.Graph W) :
    toSimpleGraph (BipartiteSquare.Cart G H) = (toSimpleGraph G □ toSimpleGraph H) := by
  ext p q
  simp only [toSimpleGraph_adj, BipartiteSquare.Cart, SimpleGraph.boxProd_adj]
  tauto

/-- `BipartiteSquare.Walk` induces `SimpleGraph.Reachable`. -/
theorem walk_to_reachable {V : Type} {G : BipartiteSquare.Graph V} {u v : V}
    (hw : BipartiteSquare.Walk G u v) : (toSimpleGraph G).Reachable u v := by
  induction hw with
  | refl x => exact SimpleGraph.Reachable.refl x
  | step hadj _ ih => exact (SimpleGraph.Adj.reachable hadj).trans ih

/-- `BipartiteSquare.Connected` + `[Nonempty V]` gives `(toSimpleGraph G).Connected`. -/
theorem connected_toSimpleGraph {V : Type} [Nonempty V] {G : BipartiteSquare.Graph V}
    (hconn : BipartiteSquare.Connected G) : (toSimpleGraph G).Connected :=
  { preconnected := fun u v => walk_to_reachable (hconn u v) }

/-- `BipartiteSquare.Bipartite` gives Mathlib `(toSimpleGraph G).IsBipartite` (`Colorable 2`). -/
theorem bipartite_toSimpleGraph {V : Type} {G : BipartiteSquare.Graph V}
    (hbip : BipartiteSquare.Bipartite G) : (toSimpleGraph G).IsBipartite := by
  rcases hbip with ⟨col, hcol⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => if col v then (1 : Fin 2) else 0) ?_⟩
  intro u v hadj
  have hne := hcol u v hadj
  cases hcu : col u <;> cases hcv : col v <;> simp_all

/-- `BipartiteSquare.mass G D` agrees with `∑ v : V, D v` for every `[Fintype V]` instance. -/
theorem sum_eq_mass {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) (D : V → ℕ) :
    (∑ v : V, D v) = BipartiteSquare.mass G D := by
  have huniv : (Finset.univ : Finset V) = G.verts.toFinset := by
    ext x
    simp [G.complete x]
  rw [huniv, List.sum_toFinset D G.nodup]
  rfl

/-- Single pebbling steps coincide (`BipartiteSquare.Step G` ↔ `Move (toSimpleGraph G)`). -/
theorem step_iff_move {V : Type} [DecidableEq V] (G : BipartiteSquare.Graph V) (A B : V → ℕ) :
    BipartiteSquare.Step G A B ↔ Move (toSimpleGraph G) A B := by
  constructor
  · intro hs
    cases hs with
    | move u v hadj hge hu hv hother =>
      have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
      refine ⟨u, v, hge, hadj, ?_⟩
      funext w
      by_cases hwv : w = v
      · subst hwv; simp [hv]
      · by_cases hwu : w = u
        · subst hwu; simp [hwv, hu]
        · simp [hwv, hwu, hother w hwu hwv]
  · rintro ⟨u, v, hge, hadj, rfl⟩
    have huv : u ≠ v := (toSimpleGraph G).ne_of_adj hadj
    refine BipartiteSquare.Step.move u v hadj hge ?_ ?_ ?_
    · simp [huv]
    · simp
    · intro w hwu hwv
      simp [hwv, hwu]

/-- Multi-step pebbling reachability coincides (`BipartiteSquare.Reach G` ↔ `ReachRTG`). -/
theorem reach_iff_reachRTG {V : Type} [DecidableEq V] (G : BipartiteSquare.Graph V)
    (A B : V → ℕ) :
    BipartiteSquare.Reach G A B ↔ ReachRTG (toSimpleGraph G) A B := by
  constructor
  · intro hr
    induction hr with
    | refl _ => exact .refl
    | step hs _ ih => exact .head ((step_iff_move G _ _).mp hs) ih
  · intro hr
    induction hr with
    | refl => exact BipartiteSquare.Reach.refl _
    | tail _ hm ih =>
      exact ih.trans (BipartiteSquare.Reach.single ((step_iff_move G _ _).mpr hm))

/-- Target solvability coincides (`BipartiteSquare.Solves G D t` ↔ `∃ D', ReachRTG ...`). -/
theorem solves_iff_reachRTG {V : Type} [DecidableEq V] (G : BipartiteSquare.Graph V)
    (D : V → ℕ) (t : V) :
    BipartiteSquare.Solves G D t ↔
      ∃ D', ReachRTG (toSimpleGraph G) D D' ∧ 1 ≤ D' t := by
  simp only [BipartiteSquare.Solves, reach_iff_reachRTG]

/-! ## 4. Pebbling Number Bridges (`HasExactPrice` & Losing-Board Lower Bounds) -/

/-- Any losing board `X` of mass `M` on `G` forces every admissible budget `n` to satisfy `M < n`. -/
theorem lt_of_mem_admissible_of_not_solves {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) {X : V → ℕ} {t : V}
    (hlose : ¬ BipartiteSquare.Solves G X t)
    {n : ℕ} (hn : n ∈ AdmissibleBudgets (toSimpleGraph G)) :
    BipartiteSquare.mass G X < n := by
  by_contra hle
  have hle' : n ≤ BipartiteSquare.mass G X := by omega
  rcases BipartiteSquare.exists_subboard_of_le_mass G.verts G.nodup X n hle' with
    ⟨D, hDle, _, hDmass⟩
  have hsum : (∑ v : V, D v) = n := by
    rw [sum_eq_mass G D]
    exact hDmass
  obtain ⟨D', hreach, ht⟩ := hn D hsum t
  have hsolD : BipartiteSquare.Solves G D t :=
    (solves_iff_reachRTG G D t).mpr ⟨D', hreach, ht⟩
  exact hlose (BipartiteSquare.solves_mono hDle hsolD)

/-- If `G` is connected and `X` fails to solve `t`, then `mass G X + 1 ≤ pebblingNum (toSimpleGraph G)`. -/
theorem mass_succ_le_pebblingNum_of_not_solves {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) (hG : (toSimpleGraph G).Connected)
    {X : V → ℕ} {t : V} (hlose : ¬ BipartiteSquare.Solves G X t) :
    BipartiteSquare.mass G X + 1 ≤ pebblingNum (toSimpleGraph G) := by
  have hmem := pebblingNum_mem_admissible (toSimpleGraph G) hG
  have hlt := lt_of_mem_admissible_of_not_solves G hlose hmem
  omega

/-- `BipartiteSquare.HasExactPrice G P` implies `pebblingNum (toSimpleGraph G) = P`. -/
theorem pebblingNum_eq_of_hasExactPrice {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) {P : ℕ}
    (hexact : BipartiteSquare.HasExactPrice G P) :
    pebblingNum (toSimpleGraph G) = P := by
  rcases hexact with ⟨_, hupper, ⟨C₀, t₀, hC₀mass, hC₀lose⟩⟩
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · intro D hsum v
    rw [sum_eq_mass G D] at hsum
    exact (solves_iff_reachRTG G D v).mp (hupper D v (by omega))
  · intro n hn
    have hlt := lt_of_mem_admissible_of_not_solves G hC₀lose hn
    omega

/-- Invariant check: `pebblingNum` depends only on the equality of the `SimpleGraph` when the
vertex `Fintype` and `DecidableEq` instances are fixed. -/
theorem pebblingNum_congr {V : Type} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) :
    pebblingNum G₁ = pebblingNum G₂ := by
  subst h; rfl

/-! ## 5. Main Mathlib `SimpleGraph` Disproof Theorems (Appozai 2026, Theorem 1.1) -/

/-- Quantitative Theorem 1.1 of Appozai (2026) translated to stock Mathlib `SimpleGraph`:
for every `L ≥ 2^21`, with `D = (m + 3) * (4 * m^2)` and `m = 2^L - 1`, there exists a finite
connected bipartite simple graph `G` with `π(G) = 2^D` and
`π(G □ G) ≥ 2^(2D) + (3L - 24 * 2^16) * 2^(L - 1)`. -/
theorem appozai_2026_bipartite_square_theorem (L : ℕ) (hL21 : 2 ^ 21 ≤ L) :
    let m := 2 ^ L - 1
    let h := 4 * m ^ 2
    let D := (m + 3) * h
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : G.Connected),
      G.IsBipartite ∧
      pebblingNum G = 2 ^ D ∧
      2 ^ (2 * D) + (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) ≤ pebblingNum (G □ G) := by
  dsimp only
  rcases BipartiteSquare.main_parametric_bipartite_square_disproof L hL21 with
    ⟨hconn, hbip, hexact, hXmass, _, hXlose⟩
  let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
  let J := BipartiteSquare.JGraph L hL
  let instFV : Fintype (BipartiteSquare.JVert L) := fintypeOfGraph J
  have : Nonempty (BipartiteSquare.JVert L) := ⟨BipartiteSquare.p0 L⟩
  let G := toSimpleGraph J
  have hG : G.Connected := connected_toSimpleGraph hconn
  have hGbip : G.IsBipartite := bipartite_toSimpleGraph hbip
  have hπG : pebblingNum G = 2 ^ ((2 ^ L - 1 + 3) * (4 * (2 ^ L - 1) ^ 2)) := by
    have h1 := pebblingNum_eq_of_hasExactPrice J hexact
    simpa [G, BipartiteSquare.FParam, BipartiteSquare.DParam,
      BipartiteSquare.hParam, BipartiteSquare.mParam] using h1
  have hCartConn : (toSimpleGraph (BipartiteSquare.Cart J J)).Connected := by
    rw [toSimpleGraph_cart J J]
    exact hG.boxProd hG
  have hXlose' : ¬ BipartiteSquare.Solves (BipartiteSquare.Cart J J)
      (BipartiteSquare.X0 hL) (BipartiteSquare.pD L, BipartiteSquare.pD L) := hXlose
  have hXmass' : BipartiteSquare.mass (BipartiteSquare.Cart J J) (BipartiteSquare.X0 hL) =
      BipartiteSquare.FParam L * BipartiteSquare.FParam L +
        (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L - 1 := hXmass
  have hπSq : BipartiteSquare.mass (BipartiteSquare.Cart J J) (BipartiteSquare.X0 hL) + 1 ≤
      pebblingNum (G □ G) := by
    rw [← pebblingNum_congr (toSimpleGraph_cart J J)]
    exact mass_succ_le_pebblingNum_of_not_solves (BipartiteSquare.Cart J J) hCartConn hXlose'
  refine ⟨BipartiteSquare.JVert L, instFV, inferInstance, G, hG, hGbip, hπG, ?_⟩
  have hF : 1 ≤ BipartiteSquare.FParam L := BipartiteSquare.two_pow_pos _
  have hFF : 1 ≤ BipartiteSquare.FParam L * BipartiteSquare.FParam L := by
    simpa using Nat.mul_le_mul hF hF
  have h1 : BipartiteSquare.mass (BipartiteSquare.Cart J J) (BipartiteSquare.X0 hL) + 1 =
      BipartiteSquare.FParam L * BipartiteSquare.FParam L +
        (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L := by
    omega
  have hsq : BipartiteSquare.FParam L * BipartiteSquare.FParam L =
      2 ^ (2 * ((2 ^ L - 1 + 3) * (4 * (2 ^ L - 1) ^ 2))) := by
    unfold BipartiteSquare.FParam BipartiteSquare.DParam BipartiteSquare.hParam BipartiteSquare.mParam
    rw [← Nat.pow_add, Nat.two_mul]
  have hrem : (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L =
      (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) := rfl
  rw [h1, hsq, hrem] at hπSq
  exact hπSq

/-- Unbounded additive violation of Graham's pebbling inequality on Cartesian squares of
finite connected bipartite graphs: for every `K : ℕ`, `π(G)^2 + K < π(G □ G)`. -/
theorem bipartite_square_unbounded_excess (K : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : G.Connected),
      G.IsBipartite ∧
      pebblingNum G * pebblingNum G + K < pebblingNum (G □ G) := by
  let L := K + 1 + 2 ^ 21
  have hL21 : 2 ^ 21 ≤ L := by omega
  obtain ⟨V, instFV, instDec, G, hG, hbip, hπG, hπSq⟩ :=
    appozai_2026_bipartite_square_theorem L hL21
  refine ⟨V, instFV, instDec, G, hG, hbip, ?_⟩
  have hsq : pebblingNum G * pebblingNum G =
      2 ^ (2 * ((2 ^ L - 1 + 3) * (4 * (2 ^ L - 1) ^ 2))) := by
    rw [hπG, ← Nat.pow_add, Nat.two_mul]
  have hB : 1 ≤ 2 ^ (L - 1) := BipartiteSquare.two_pow_pos _
  have hgap : K + 1 ≤ (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) := by
    have h1 : K + 1 ≤ 3 * L - 24 * 2 ^ 16 := by omega
    calc K + 1 = (K + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) := Nat.mul_le_mul h1 hB
  omega

/-- Refutation of Graham's pebbling conjecture (`pebbling_number_conjecture` in
`FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`). -/
theorem pebbling_number_conjecture_false :
    ¬ ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (_ : G.Connected) (_ : H.Connected),
      pebblingNum (G □ H) ≤ pebblingNum G * pebblingNum H := by
  intro hall
  obtain ⟨V, instFV, instDec, G, hG, _, hlt⟩ := bipartite_square_unbounded_excess 0
  have hle := @hall V V instDec instFV instFV instDec G G hG hG
  omega

end GrahamPebbling.Bridge
