/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module
public import GrahamPebbling.Model

@[expose] public section

namespace BipartiteSquare

/-!
# Play-to-Flow Balance, Weight Dissipation, and Crossing Bound (`PlayBalance.lean`)
Core Lean 4.34.1 formalization.

Bridges arbitrary finite legal pebbling plays (`Reach G X X_end`) to:
1. Exact nonnegative integer arc counts `y : V → V → Nat` supported on real graph edges,
   satisfying exact conservation `X_end i + 2 * out_i = X i + in_i` (yielding `BipartiteBalance` `hbalance`).
2. Exact rank-weight dissipation `Φ(X_end) + 3 * downLoss = Φ(X)` for any ±1-ranked graph.
3. Immediate lower-bound criterion (`Φ(X) < 2^(rank t) → ¬ Solves G X t`).
4. Zero downward moves departing at rank `≥ d - 3` and at most `8` crossing moves into
   `{rank ≥ d - 3}` (directly instantiating `BipartiteBalance.crossing_count`).
-/

/-- Exact `BipartiteBalance.total` linearity for pointwise sum. -/
theorem total_add_fn {V : Type} (l : List V) (f g : V → Nat) :
    BipartiteBalance.total l (fun x => f x + g x) = BipartiteBalance.total l f + BipartiteBalance.total l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [total_cons, total_cons, total_cons, ih]
    omega

/-- Incrementing one arc `(u, v)` adds `1` to `out u`, `1` to `in v`, and `0` elsewhere. -/
def arcInc {V : Type} [DecidableEq V] (y : V → V → Nat) (u v : V) : V → V → Nat :=
  fun a b => y a b + if a = u ∧ b = v then 1 else 0

theorem total_arcInc_out {V : Type} [DecidableEq V] {l : List V} (hnodup : l.Nodup)
    (y : V → V → Nat) {u v : V} (hv : v ∈ l) (i : V) :
    BipartiteBalance.total l (arcInc y u v i) =
      BipartiteBalance.total l (y i) + (if i = u then 1 else 0) := by
  change BipartiteBalance.total l (fun b => y i b + if i = u ∧ b = v then 1 else 0) = _
  rw [total_add_fn]
  by_cases hiu : i = u
  · subst hiu
    simp only [true_and, ite_true]
    rw [total_ite_eq hnodup hv 1]
  · simp only [hiu, false_and, ite_false]
    rw [total_zero]

theorem total_scale_left {V : Type} (l : List V) (c : Nat) (f : V → Nat) :
    BipartiteBalance.total l (fun x => c * f x) = c * BipartiteBalance.total l f := by
  induction l with
  | nil => rw [total_nil, total_nil, Nat.mul_zero]
  | cons a t ih => rw [total_cons, total_cons, ih, Nat.mul_add]

theorem arrivals_arcInc {V : Type} [DecidableEq V] {l : List V} (hnodup : l.Nodup)
    (y : V → V → Nat) {u v : V} (hu : u ∈ l) (i : V) :
    BipartiteBalance.arrivals l (arcInc y u v) i =
      BipartiteBalance.arrivals l y i + (if i = v then 1 else 0) := by
  change BipartiteBalance.total l (fun a => y a i + if a = u ∧ i = v then 1 else 0) = _
  rw [total_add_fn]
  by_cases hiv : i = v
  · subst hiv
    simp only [and_true, ite_true]
    rw [total_ite_eq hnodup hu 1]
    rfl
  · simp only [hiv, and_false, ite_false]
    rw [total_zero]
    rfl

/-- Extract exact edge-supported nonnegative integer move counts from any `Reach G X X_end`. -/
theorem reach_to_arc_counts {V : Type} [DecidableEq V] {G : Graph V} {X X_end : Board V}
    (hr : Reach G X X_end) :
    ∃ y : V → V → Nat,
      (∀ u v, 0 < y u v → G.adj u v) ∧
      (∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i) := by
  induction hr with
  | refl C =>
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro u v h; exact absurd h (Nat.lt_irrefl 0)
    · intro i
      simp only [BipartiteBalance.arrivals, total_zero, Nat.mul_zero, Nat.add_zero]
  | @step C₁ C₂ C₃ hs _ ih =>
    rcases ih with ⟨y, hsupp, hcons⟩
    cases hs with
    | move u v hadj hge hu hv hother =>
      refine ⟨arcInc y u v, ?_, ?_⟩
      · intro a b hpos
        simp only [arcInc] at hpos
        by_cases hab : a = u ∧ b = v
        · rcases hab with ⟨rfl, rfl⟩; exact hadj
        · simp only [hab, ite_false, Nat.add_zero] at hpos
          exact hsupp a b hpos
      · intro i
        have hci := hcons i
        rw [total_arcInc_out G.nodup y (G.complete v) i,
            arrivals_arcInc G.nodup y (G.complete u) i]
        have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
        by_cases hiu : i = u
        · subst hiu
          simp only [ite_true, huv, ite_false]
          omega
        · by_cases hiv : i = v
          · subst hiv
            simp only [hiu, ite_false, ite_true]
            omega
          · simp only [hiu, hiv, ite_false]
            have ho := hother i hiu hiv
            omega

/-- Any `Reach G X X_end` hitting `t` yields `BipartiteBalance` `hbalance` for `g i := if i = t then 1 else 0`. -/
theorem hbalance_of_reach {V : Type} [DecidableEq V] {G : Graph V} {X X_end : Board V} {t : V}
    (hr : Reach G X X_end) (ht : 1 ≤ X_end t) :
    ∃ y : V → V → Nat,
      (∀ u v, 0 < y u v → G.adj u v) ∧
      (∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i) ∧
      (∀ i, 2 * BipartiteBalance.total G.verts (y i) + (if i = t then 1 else 0) ≤
            X i + BipartiteBalance.arrivals G.verts y i) := by
  rcases reach_to_arc_counts hr with ⟨y, hsupp, hcons⟩
  refine ⟨y, hsupp, hcons, ?_⟩
  intro i
  have hci := hcons i
  by_cases hit : i = t
  · subst hit; simp only [ite_true]; omega
  · simp only [hit, ite_false]; omega

/-- Rank function where every edge changes rank by `±1`. -/
def ValidRank {V : Type} (G : Graph V) (rank : V → Nat) : Prop :=
  ∀ u v, G.adj u v → rank v = rank u + 1 ∨ rank u = rank v + 1

/-- Total rank weight `Φ(C) = ∑_v C(v) · 2^(rank v)`. -/
def rankWeight {V : Type} (G : Graph V) (rank : V → Nat) (C : Board V) : Nat :=
  BipartiteBalance.total G.verts (fun v => C v * 2 ^ rank v)

/-- Weighted count of downward moves `∑_{rank u = rank v + 1} y(u, v) · 2^(rank v)`. -/
def downLoss {V : Type} (G : Graph V) (rank : V → Nat) (y : V → V → Nat) : Nat :=
  BipartiteBalance.total G.verts (fun u =>
    BipartiteBalance.total G.verts (fun v => if rank u = rank v + 1 then y u v * 2 ^ rank v else 0))

/-- Exact rank-weight conservation with `3 · downLoss` dissipation. -/
theorem rankWeight_dissipation {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat}
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i) :
    rankWeight G rank X_end + 3 * downLoss G rank y = rankWeight G rank X := by
  have hrow : ∀ i,
      X_end i * 2 ^ rank i + BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i)) =
      X i * 2 ^ rank i + BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i) := by
    intro i
    have hci := hcons i
    have hmul : (X_end i + 2 * BipartiteBalance.total G.verts (y i)) * 2 ^ rank i =
                (X i + BipartiteBalance.arrivals G.verts y i) * 2 ^ rank i := congrArg (· * 2 ^ rank i) hci
    rw [Nat.add_mul, Nat.add_mul] at hmul
    have hl : 2 * BipartiteBalance.total G.verts (y i) * 2 ^ rank i =
              BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i)) := by
      rw [total_scale_right G.verts (y i) (2 * 2 ^ rank i)]
      rw [Nat.mul_comm 2 (BipartiteBalance.total G.verts (y i)), Nat.mul_assoc]
    have hr' : BipartiteBalance.arrivals G.verts y i * 2 ^ rank i =
               BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i) := by
      simp only [BipartiteBalance.arrivals]
      rw [total_scale_right]
    rw [hl, hr'] at hmul
    exact hmul
  have hsum :
      BipartiteBalance.total G.verts (fun i => X_end i * 2 ^ rank i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i))) =
      BipartiteBalance.total G.verts (fun i => X i * 2 ^ rank i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i)) := by
    rw [← total_add_fn, ← total_add_fn]
    exact total_congr G.verts _ _ (fun i _ => hrow i)
  have hexch :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * 2 ^ rank j)) :=
    (BipartiteBalance.exchange G.verts G.verts (fun i j => y i j * 2 ^ rank j)).symm
  rw [hexch] at hsum
  have hdiff :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i))) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * 2 ^ rank j)) +
        3 * downLoss G rank y := by
    simp only [downLoss]
    rw [← total_scale_left G.verts 3]
    rw [← total_add_fn]
    apply total_congr
    intro i _
    rw [← total_scale_left G.verts 3]
    rw [← total_add_fn]
    apply total_congr
    intro j _
    by_cases hy : y i j = 0
    · simp [hy]
    · have hpos : 0 < y i j := by omega
      have hadj := hsupp i j hpos
      rcases hrank i j hadj with hup | hdn
      · have hne : ¬ (rank i = rank j + 1) := by omega
        simp only [hne, ite_false, Nat.mul_zero, Nat.add_zero]
        rw [hup, Nat.pow_succ]
        rw [Nat.mul_comm (2 ^ rank i) 2]
      · simp only [hdn, ite_true]
        rw [Nat.pow_succ]
        have hcalc : 2 * (2 ^ rank j * 2) = 2 ^ rank j + 3 * 2 ^ rank j := by omega
        calc y i j * (2 * (2 ^ rank j * 2))
            = y i j * (2 ^ rank j + 3 * 2 ^ rank j) := by rw [hcalc]
          _ = y i j * 2 ^ rank j + y i j * (3 * 2 ^ rank j) := Nat.mul_add _ _ _
          _ = y i j * 2 ^ rank j + 3 * (y i j * 2 ^ rank j) := by
              congr 1
              rw [← Nat.mul_assoc, Nat.mul_comm (y i j) 3, Nat.mul_assoc]
  simp only [rankWeight]
  rw [hdiff] at hsum
  omega

/-- Single-graph or product lower bound: if `Φ(X) < 2^(rank t)` then `X` cannot solve `t`. -/
theorem not_solves_of_rankWeight_lt {V : Type} [DecidableEq V] {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X : Board V} {t : V}
    (hlt : rankWeight G rank X < 2 ^ rank t) : ¬ Solves G X t := by
  rintro ⟨X_end, hr, ht⟩
  rcases reach_to_arc_counts hr with ⟨y, hsupp, hcons⟩
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  have hge : 2 ^ rank t ≤ rankWeight G rank X_end := by
    have h1 : X_end t * 2 ^ rank t ≤ rankWeight G rank X_end :=
      single_le_total (G.complete t) (fun v => X_end v * 2 ^ rank v)
    have h2 : 1 * 2 ^ rank t ≤ X_end t * 2 ^ rank t := Nat.mul_le_mul_right _ ht
    omega
  omega

/-- No downward move departs from `{rank ≥ d - 3}` when `Φ(X) < 2^d + 2^(d - 3)` and `2^d ≤ Φ(X_end)`. -/
theorem no_downward_from_high {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat} {d : Nat}
    (hd : 4 ≤ d)
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i)
    (hX : rankWeight G rank X < 2 ^ d + 2 ^ (d - 3))
    (hEnd : 2 ^ d ≤ rankWeight G rank X_end) :
    ∀ u v, d - 3 ≤ rank u → rank u = rank v + 1 → y u v = 0 := by
  intro u v hru hdn
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  have hterm : y u v * 2 ^ rank v ≤ downLoss G rank y := by
    have h1 : (if rank u = rank v + 1 then y u v * 2 ^ rank v else 0) ≤
              BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) :=
      single_le_total (G.complete v) (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0)
    have h2 : BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) ≤
              downLoss G rank y :=
      single_le_total (G.complete u) (fun i =>
        BipartiteBalance.total G.verts (fun j => if rank i = rank j + 1 then y i j * 2 ^ rank j else 0))
    have h1' : y u v * 2 ^ rank v ≤
               BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) := by
      have hite : (if rank u = rank v + 1 then y u v * 2 ^ rank v else 0) = y u v * 2 ^ rank v := by
        simp only [hdn, ite_true]
      rw [← hite]
      exact h1
    exact Nat.le_trans h1' h2
  have hpow : 2 ^ (d - 4) ≤ 2 ^ rank v := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 2 ^ (d - 3) = 2 * 2 ^ (d - 4) := by
    have heq : d - 3 = (d - 4) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.mul_comm]
  by_cases hy : y u v = 0
  · exact hy
  · have hge1 : 1 ≤ y u v := by omega
    have hmul : 2 ^ (d - 4) ≤ y u v * 2 ^ rank v := by
      calc 2 ^ (d - 4) = 1 * 2 ^ (d - 4) := (Nat.one_mul _).symm
        _ ≤ y u v * 2 ^ rank v := Nat.mul_le_mul hge1 hpow
    have h3 : 3 * 2 ^ (d - 4) ≤ 3 * downLoss G rank y := Nat.mul_le_mul_left 3 (Nat.le_trans hmul hterm)
    omega

/-- Total integer moves crossing from rank `d - 4` to rank `d - 3`. -/
def crossTotal {V : Type} (G : Graph V) (rank : V → Nat) (d : Nat) (y : V → V → Nat) : Nat :=
  BipartiteBalance.total G.verts (fun u =>
    if rank u = d - 4 then
      BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0)
    else 0)

/-- Crossing count into `{rank ≥ d - 3}` is at most `8`, directly invoking `BipartiteBalance.crossing_count`. -/
theorem crossTotal_le_eight {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat} {d : Nat}
    (hd : 4 ≤ d)
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i)
    (hX : rankWeight G rank X < 2 ^ d + 2 ^ (d - 3))
    (hEnd : 2 ^ d ≤ rankWeight G rank X_end)
    (hXhigh : ∀ v, d - 3 ≤ rank v → X v = 0) :
    crossTotal G rank d y ≤ 8 := by
  have hnodn := no_downward_from_high hrank hd hsupp hcons hX hEnd
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  -- Restricted weight sum on H = {i : d - 3 ≤ rank i}
  let inH : V → Nat := fun i => if d - 3 ≤ rank i then 2 ^ rank i else 0
  have hrowH : ∀ i,
      X_end i * inH i + BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i)) =
      X i * inH i + BipartiteBalance.total G.verts (fun j => y j i * inH i) := by
    intro i
    have hci := hcons i
    have hmul : (X_end i + 2 * BipartiteBalance.total G.verts (y i)) * inH i =
                (X i + BipartiteBalance.arrivals G.verts y i) * inH i := congrArg (· * inH i) hci
    rw [Nat.add_mul, Nat.add_mul] at hmul
    have hl : 2 * BipartiteBalance.total G.verts (y i) * inH i =
              BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i)) := by
      rw [total_scale_right G.verts (y i) (2 * inH i)]
      rw [Nat.mul_comm 2 (BipartiteBalance.total G.verts (y i)), Nat.mul_assoc]
    have hr' : BipartiteBalance.arrivals G.verts y i * inH i =
               BipartiteBalance.total G.verts (fun j => y j i * inH i) := by
      simp only [BipartiteBalance.arrivals]
      rw [total_scale_right]
    rw [hl, hr'] at hmul
    exact hmul
  have hsumH :
      BipartiteBalance.total G.verts (fun i => X_end i * inH i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i))) =
      BipartiteBalance.total G.verts (fun i => X i * inH i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * inH i)) := by
    rw [← total_add_fn, ← total_add_fn]
    exact total_congr G.verts _ _ (fun i _ => hrowH i)
  have hXzero : BipartiteBalance.total G.verts (fun i => X i * inH i) = 0 := by
    apply total_eq_zero_of_all_zero
    intro i _
    simp only [inH]
    by_cases hi : d - 3 ≤ rank i
    · simp only [hi, ite_true, hXhigh i hi, Nat.zero_mul]
    · simp only [hi, ite_false, Nat.mul_zero]
  have hexchH :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * inH i)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * inH j)) :=
    (BipartiteBalance.exchange G.verts G.verts (fun i j => y i j * inH j)).symm
  rw [hXzero, Nat.zero_add, hexchH] at hsumH
  -- Compare arc-by-arc: y i j * inH j = y i j * (2 * inH i) + (entering term)
  have harc :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * inH j)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i))) +
        crossTotal G rank d y * 2 ^ (d - 3) := by
    simp only [crossTotal]
    rw [← total_scale_right]
    rw [← total_add_fn]
    apply total_congr
    intro i _
    have hinner :
        (if rank i = d - 4 then BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y i v else 0) else 0) * 2 ^ (d - 3) =
        BipartiteBalance.total G.verts (fun j => if rank i = d - 4 ∧ rank j = d - 3 then y i j * 2 ^ (d - 3) else 0) := by
      by_cases hi : rank i = d - 4
      · simp only [hi, ite_true, true_and]
        rw [← total_scale_right]
        apply total_congr
        intro j _
        by_cases hj : rank j = d - 3
        · simp only [hj, ite_true]
        · simp only [hj, ite_false, Nat.zero_mul]
      · simp only [hi, ite_false, false_and, Nat.zero_mul]
        exact (total_zero G.verts).symm
    rw [hinner, ← total_add_fn]
    apply total_congr
    intro j _
    by_cases hy : y i j = 0
    · simp [hy]
    · have hadj := hsupp i j (by omega)
      rcases hrank i j hadj with hup | hdn
      · -- Upward move: rank j = rank i + 1
        by_cases hiH : d - 3 ≤ rank i
        · have hjH : d - 3 ≤ rank j := by omega
          have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
          simp only [inH, hiH, hjH, hne, ite_true, ite_false, Nat.add_zero]
          rw [hup, Nat.pow_succ, Nat.mul_comm (2 ^ rank i) 2]
        · by_cases hjH : d - 3 ≤ rank j
          · have hi4 : rank i = d - 4 := by omega
            have hj3 : rank j = d - 3 := by omega
            simp only [inH, hiH, hjH, ite_true, ite_false, Nat.mul_zero, Nat.zero_add]
            rw [hi4, hj3]
            simp only [and_self, ite_true]
          · have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
            simp only [inH, hiH, hjH, hne, ite_false, Nat.mul_zero, Nat.add_zero]
      · -- Downward move: rank i = rank j + 1
        by_cases hiH : d - 3 ≤ rank i
        · exact absurd (hnodn i j hiH hdn) hy
        · have hjH : ¬ (d - 3 ≤ rank j) := by omega
          have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
          simp only [inH, hiH, hjH, hne, ite_false, Nat.mul_zero, Nat.add_zero]
  have hweight_eq :
      BipartiteBalance.total G.verts (fun i => X_end i * inH i) = crossTotal G rank d y * 2 ^ (d - 3) := by
    rw [harc] at hsumH
    omega
  have hle_end : BipartiteBalance.total G.verts (fun i => X_end i * inH i) ≤ rankWeight G rank X_end := by
    apply total_le_total
    intro i _
    simp only [inH]
    by_cases hi : d - 3 ≤ rank i
    · simp only [hi, ite_true, Nat.le_refl]
    · simp only [hi, ite_false, Nat.mul_zero, Nat.zero_le]
  have hlt : crossTotal G rank d y * 2 ^ (d - 3) < 2 ^ d + 2 ^ (d - 3) := by omega
  have hord : 2 ^ d = 8 * 2 ^ (d - 3) := by
    have heq : d = (d - 3) + 3 := by omega
    rw [heq, Nat.pow_add, Nat.mul_comm]
    rfl
  exact BipartiteBalance.crossing_count (2 ^ d) (2 ^ (d - 3)) (crossTotal G rank d y) hord hlt

/-- Distinct crossing-source vertices with `rank u = d - 4` having at least one positive arc to rank `d - 3`. -/
def crossingSources {V : Type} (G : Graph V) (rank : V → Nat) (d : Nat) (y : V → V → Nat) : List V :=
  G.verts.filter (fun u =>
    decide (rank u = d - 4 ∧ 0 < BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0)))

theorem crossingSources_length_le_crossTotal {V : Type} (G : Graph V) (rank : V → Nat)
    (d : Nat) (y : V → V → Nat) :
    (crossingSources G rank d y).length ≤ crossTotal G rank d y := by
  unfold crossingSources crossTotal
  let p : V → Bool := fun u =>
    decide (rank u = d - 4 ∧ 0 < BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0))
  let f : V → Nat := fun u =>
    if rank u = d - 4 then BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0) else 0
  have aux : ∀ l : List V, (l.filter p).length ≤ BipartiteBalance.total l f := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      rw [List.filter_cons, total_cons]
      by_cases hpa : p a = true
      · simp only [hpa, ite_true, List.length_cons]
        have h1 : 1 ≤ f a := by
          simp only [p, decide_eq_true_eq] at hpa
          simp only [f, hpa.1, ite_true]
          exact hpa.2
        omega
      · simp only [Bool.not_eq_true] at hpa
        simp only [hpa, Bool.false_eq_true, ite_false]
        omega
  exact aux G.verts

theorem mem_crossingSources_of_arc {V : Type} (G : Graph V) (rank : V → Nat)
    (d : Nat) (y : V → V → Nat) {u v : V}
    (hu : rank u = d - 4) (hv : rank v = d - 3) (hpos : 0 < y u v) :
    u ∈ crossingSources G rank d y := by
  unfold crossingSources
  rw [List.mem_filter]
  refine ⟨G.complete u, ?_⟩
  simp only [decide_eq_true_eq]
  refine ⟨hu, ?_⟩
  have hle : (if rank v = d - 3 then y u v else 0) ≤
             BipartiteBalance.total G.verts (fun w => if rank w = d - 3 then y u w else 0) :=
    single_le_total (G.complete v) (fun w => if rank w = d - 3 then y u w else 0)
  simp only [hv, ite_true] at hle
  omega

end BipartiteSquare
