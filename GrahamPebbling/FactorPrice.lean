/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module
public import GrahamPebbling.WordGraph

@[expose] public section

namespace BipartiteSquare

/-!
# Exact Factor Pebbling Price `π(J(L)) = 2^D` (`FactorPrice.lean`)
Core Lean 4.34.1 formalization.

Proves `HasExactPrice (JGraph L hL) (FParam L)` symbolically for every `L ≥ 4`:
1. Lower bound `π(J) ≥ 2^D` via `not_solves_of_rankWeight_lt`.
2. Greedy path pushing and disjoint-stock hub delivery.
3. Upfront single-site word reduction onto the spine leaving residual `r` with `2r < 2^h`.
4. All internal spine and word targets.
5. Endpoint dichotomy, reverse endpoint `p_0`, and forward endpoint `p_D` (
   via dominant-rank selection and word-insertion paths).
-/

/-! ## 1. Factor Lower Bound `π(J) ≥ F = 2^D` -/

def lowerWitness (L : Nat) : Board (JVert L) := fun v =>
  if v = p0 L then FParam L - 1 else 0

theorem factor_lower_bound {L : Nat} (hL : 4 ≤ L) :
    mass (JGraph L hL) (lowerWitness L) + 1 = FParam L ∧
    ¬ Solves (JGraph L hL) (lowerWitness L) (pD L) := by
  have hF : 1 ≤ FParam L := two_pow_pos (DParam L)
  have hmass : mass (JGraph L hL) (lowerWitness L) = FParam L - 1 :=
    total_ite_eq (JGraph L hL).nodup ((JGraph L hL).complete (p0 L)) (FParam L - 1)
  have hPhi : rankWeight (JGraph L hL) JVert.rank (lowerWitness L) = FParam L - 1 := by
    unfold rankWeight
    have hc : BipartiteBalance.total (JGraph L hL).verts (fun v => lowerWitness L v * 2 ^ v.rank) =
              BipartiteBalance.total (JGraph L hL).verts (fun v => if v = p0 L then FParam L - 1 else 0) := by
      apply total_congr; intro v _
      by_cases hv : v = p0 L
      · subst hv; simp [lowerWitness, p0, JVert.rank]
      · simp [lowerWitness, hv]
    rw [hc, total_ite_eq (JGraph L hL).nodup ((JGraph L hL).complete (p0 L))]
  have hlt : rankWeight (JGraph L hL) JVert.rank (lowerWitness L) < 2 ^ (pD L).rank := by
    have hrD : (pD L).rank = DParam L := rfl
    rw [hPhi, hrD]; unfold FParam at hF ⊢; omega
  exact ⟨by omega, not_solves_of_rankWeight_lt (JGraph_rank_valid hL) hlt⟩

/-! ## 2. Batch Moves, Simple Paths, Path Pushing, and Hub Delivery -/

/-- Execute `k` legal pebbling moves along edge `u ~ v`, leaving all other vertices untouched. -/
def afterBatch {V : Type} [DecidableEq V] (C : Board V) (u v : V) (k : Nat) : Board V :=
  fun w => if w = u then C u - 2 * k else if w = v then C v + k else C w

theorem reach_batchMove {V : Type} [DecidableEq V] {G : Graph V} {C : Board V} {u v : V}
    (hadj : G.adj u v) (k : Nat) (hge : 2 * k ≤ C u) :
    Reach G C (afterBatch C u v k) := by
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  induction k generalizing C with
  | zero =>
    have heq : afterBatch C u v 0 = C := by
      funext w; simp only [afterBatch]
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases hwv : w = v
        · subst hwv; simp [hwu]
        · simp [hwu, hwv]
    rw [heq]; exact Reach.refl C
  | succ r ih =>
    let C₁ : Board V := fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w
    have hstep : Step G C C₁ := Step.move u v hadj (by omega)
      (by simp [C₁]) (by simp [C₁, huv.symm]) (fun w hwu hwv => by simp [C₁, hwu, hwv])
    have hge₁ : 2 * r ≤ C₁ u := by simp [C₁]; omega
    have hrest : Reach G C₁ (afterBatch C₁ u v r) := ih hge₁
    have heq : afterBatch C₁ u v r = afterBatch C u v (r + 1) := by
      funext w; simp only [afterBatch, C₁]
      by_cases hwu : w = u
      · subst hwu; simp only [ite_true]; omega
      · by_cases hwv : w = v
        · subst hwv; simp only [huv.symm, ite_false, ite_true]; omega
        · simp only [hwu, hwv, ite_false]
    rw [← heq]
    exact Reach.step hstep hrest

/-- Adjacent chain predicate on a list of vertices. -/
def AdjChain {V : Type} (G : Graph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v ∧ AdjChain G (v :: rest)

theorem adjChain_append {V : Type} {G : Graph V} {xs ys : List V} {u v : V}
    (h1 : AdjChain G (xs ++ [u])) (h2 : AdjChain G (v :: ys)) (hadj : G.adj u v) :
    AdjChain G (xs ++ [u] ++ v :: ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.singleton_append]
    exact ⟨hadj, h2⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, AdjChain] at h1 ⊢
      exact ⟨h1.1, hadj, h2⟩
    | cons b rest' =>
      simp only [List.cons_append, AdjChain] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

theorem adjChain_reverse {V : Type} {G : Graph V} {xs : List V} (h : AdjChain G xs) :
    AdjChain G xs.reverse := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => simp [AdjChain]
    | cons b rest' =>
      rcases h with ⟨hab, hrest⟩
      have hrev := ih hrest
      -- `(a :: b :: rest').reverse = (b :: rest').reverse ++ [a]`
      -- and `(b :: rest').reverse = rest'.reverse ++ [b]`
      have hsplit : (b :: rest').reverse = rest'.reverse ++ [b] := by simp
      have hfull : (a :: b :: rest').reverse = rest'.reverse ++ [b] ++ [a] := by
        simp [List.append_assoc]
      rw [hfull]
      rw [hsplit] at hrev
      exact adjChain_append hrev trivial (G.symm hab)

/-- Binary path weight `∑_{i=0}^d 2^i C(u_i)` along a vertex list `[u_0, u_1, ..., u_d]`. -/
def pathWeight {V : Type} (C : Board V) : List V → Nat
  | [] => 0
  | [u] => C u
  | u :: v :: rest => C u + 2 * pathWeight C (v :: rest)

theorem pathWeight_congr {V : Type} {C₁ C₂ : Board V} (xs : List V)
    (h : ∀ v ∈ xs, C₁ v = C₂ v) : pathWeight C₁ xs = pathWeight C₂ xs := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => exact h u (List.Mem.head [])
    | cons v rest' =>
      simp only [pathWeight]
      rw [h u (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail u hx))]

/-- Greedy path pushing: pushing along any `Nodup` adjacent chain `u :: rest`
    delivers at least `pathWeight C (u :: rest) / 2 ^ rest.length` pebbles to the last vertex,
    without touching any vertex outside `u :: rest`! -/
theorem path_push {V : Type} [DecidableEq V] {G : Graph V} :
    ∀ (rest : List V) (u : V) (C : Board V),
      (u :: rest).Nodup → AdjChain G (u :: rest) →
      ∃ C', Reach G C C' ∧
        (∀ w, w ∉ u :: rest → C' w = C w) ∧
        pathWeight C (u :: rest) / 2 ^ rest.length ≤ C' ((u :: rest).getLast (by simp)) := by
  intro rest
  induction rest with
  | nil =>
    intro u C _ _
    refine ⟨C, Reach.refl C, fun _ _ => rfl, ?_⟩
    simp [pathWeight]
  | cons v rest' ih =>
    intro u C hnodup hchain
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hu_not, hvr_nodup⟩
    rcases hchain with ⟨huv, hvr_chain⟩
    let k := C u / 2
    let C₁ := afterBatch C u v k
    have h1 : Reach G C C₁ := reach_batchMove huv k (by omega)
    rcases ih v C₁ hvr_nodup hvr_chain with ⟨C₂, h2, hother2, hdel2⟩
    refine ⟨C₂, h1.trans h2, ?_, ?_⟩
    · intro w hw
      have hwu : w ≠ u := fun h => hw (h ▸ List.Mem.head _)
      have hwvr : w ∉ v :: rest' := fun h => hw (List.Mem.tail u h)
      have hwv : w ≠ v := fun h => hwvr (h ▸ List.Mem.head _)
      rw [hother2 w hwvr]
      simp [C₁, afterBatch, hwu, hwv]
    · -- Compute `pathWeight C₁ (v :: rest') = pathWeight C (u :: v :: rest') / 2`
      have hpw : pathWeight C₁ (v :: rest') = pathWeight C (u :: v :: rest') / 2 := by
        have hC1v : C₁ v = C v + k := by
          have hvu : v ≠ u := fun h => hu_not (h ▸ List.Mem.head rest')
          simp [C₁, afterBatch, hvu]
        cases rest' with
        | nil =>
          simp only [pathWeight, hC1v, k]; omega
        | cons w rest'' =>
          have hrest_eq : pathWeight C₁ (w :: rest'') = pathWeight C (w :: rest'') := by
            apply pathWeight_congr
            intro x hx
            have hxu : x ≠ u := fun h => hu_not (List.Mem.tail v (h ▸ hx))
            have hxv : x ≠ v := by
              rw [List.nodup_cons] at hvr_nodup
              exact fun h => hvr_nodup.1 (h ▸ hx)
            simp [C₁, afterBatch, hxu, hxv]
          simp only [pathWeight, hC1v, hrest_eq, k]; omega
      have hlast : (u :: v :: rest').getLast (by simp) = (v :: rest').getLast (by simp) := rfl
      rw [hlast]
      rw [hpw] at hdel2
      have hdiv : pathWeight C (u :: v :: rest') / 2 ^ (v :: rest').length =
                  (pathWeight C (u :: v :: rest') / 2) / 2 ^ rest'.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hdiv]
      exact hdel2

/-- Exact `pathWeight` of an indicator pebble `1` at index `r` plus `c` pebbles at index `0`. -/
theorem pathWeight_ge_of_idx {V : Type} {C : Board V} :
    ∀ (xs : List V) (r : Nat) (hr : r < xs.length),
      C xs[r] * 2 ^ r ≤ pathWeight C xs := by
  intro xs
  induction xs with
  | nil => intro r hr; simp at hr
  | cons u rest ih =>
    intro r hr
    cases rest with
    | nil =>
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0; simp [pathWeight]
    | cons v rest' =>
      cases r with
      | zero => simp [pathWeight]
      | succ r' =>
        simp only [pathWeight, List.getElem_cons_succ]
        have hrec := ih r' (by simp at hr ⊢; omega)
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r') 2, ← Nat.mul_assoc, Nat.mul_comm (C _) 2, Nat.mul_assoc]
        have hmul := Nat.mul_le_mul_left 2 hrec
        omega

/-- Indicator board `e_v`. -/
def unitBoard {V : Type} [DecidableEq V] (v : V) (n : Nat) : Board V :=
  fun w => if w = v then n else 0

/-- Single helper delivery on a `Nodup` chain `o :: rest` of length `f + 1` ending at `z`:
    if `v = (o :: rest)[r]` (`1 ≤ r ≤ f`), then `(2^f - 2^r) e_o + e_v` reaches `≥ 1` pebble at `z`! -/
theorem reach_one_helper_delivery {V : Type} [DecidableEq V] {G : Graph V}
    {o z v : V} {rest : List V} {r : Nat}
    (hnodup : (o :: rest).Nodup) (hchain : AdjChain G (o :: rest))
    (hlast : (o :: rest).getLast (by simp) = z)
    (hr_pos : 1 ≤ r) (hr_lt : r < (o :: rest).length)
    (hv_at : (o :: rest)[r] = v) :
    ∃ D', Reach G (boardAdd (unitBoard o (2 ^ rest.length - 2 ^ r)) (unitBoard v 1)) D' ∧
      1 ≤ D' z := by
  let B := boardAdd (unitBoard o (2 ^ rest.length - 2 ^ r)) (unitBoard v 1)
  rcases path_push rest o B hnodup hchain with ⟨C', hr, _, hdel⟩
  rw [hlast] at hdel
  have hr_le : r ≤ rest.length := by simp at hr_lt; omega
  have hpow_le : 2 ^ r ≤ 2 ^ rest.length := Nat.pow_le_pow_right (by omega) hr_le
  -- `pathWeight B (o :: rest) ≥ B o + 2^r * B v ≥ (2^f - 2^r) + 2^r = 2^f`
  have hpw_ge : 2 ^ rest.length ≤ pathWeight B (o :: rest) := by
    cases rest with
    | nil => simp at hr_lt; omega
    | cons u rest' =>
      have hbo : 2 ^ (u :: rest').length - 2 ^ r ≤ B o := by
        simp [B, boardAdd, unitBoard]
      have hbv : 1 ≤ B ((o :: u :: rest')[r]) := by
        rw [hv_at]; simp [B, boardAdd, unitBoard]
      have hidx := pathWeight_ge_of_idx (C := B) (u :: rest') (r - 1) (by simp at hr_lt ⊢; omega)
      have hget : (u :: rest')[r - 1]'(by simp at hr_lt ⊢; omega) = (o :: u :: rest')[r] := by
        cases r with
        | zero => omega
        | succ r' => rfl
      rw [hget] at hidx
      have hmul : 2 ^ (r - 1) ≤ B ((o :: u :: rest')[r]) * 2 ^ (r - 1) := by
        calc 2 ^ (r - 1) = 1 * 2 ^ (r - 1) := (Nat.one_mul _).symm
          _ ≤ B _ * 2 ^ (r - 1) := Nat.mul_le_mul_right _ hbv
      have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
        cases r with
        | zero => omega
        | succ r' => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.mul_comm]
      simp only [pathWeight]
      omega
  have hpos : 0 < 2 ^ rest.length := two_pow_pos _
  have hdiv : 1 ≤ pathWeight B (o :: rest) / 2 ^ rest.length := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hpw_ge
  exact ⟨C', hr, Nat.le_trans hdiv hdel⟩

/-- Pure origin delivery on a `Nodup` chain `o :: rest` of length `f + 1` ending at `z`:
    `2^f e_o` reaches `≥ 1` pebble at `z`! -/
theorem reach_pure_delivery {V : Type} [DecidableEq V] {G : Graph V}
    {o z : V} {rest : List V}
    (hnodup : (o :: rest).Nodup) (hchain : AdjChain G (o :: rest))
    (hlast : (o :: rest).getLast (by simp) = z) :
    ∃ D', Reach G (unitBoard o (2 ^ rest.length)) D' ∧ 1 ≤ D' z := by
  rcases path_push rest o (unitBoard o (2 ^ rest.length)) hnodup hchain with ⟨C', hr, _, hdel⟩
  rw [hlast] at hdel
  have hpw : 2 ^ rest.length ≤ pathWeight (unitBoard o (2 ^ rest.length)) (o :: rest) := by
    cases rest with
    | nil => simp [pathWeight, unitBoard]
    | cons _ _ => simp [pathWeight, unitBoard]
  have hpos : 0 < 2 ^ rest.length := two_pow_pos _
  have hdiv : 1 ≤ pathWeight (unitBoard o (2 ^ rest.length)) (o :: rest) / 2 ^ rest.length := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hpw
  exact ⟨C', hr, Nat.le_trans hdiv hdel⟩

/-- Superpose `m` identical pure deliveries `o -> z`: `(m * 2^f) e_o` reaches `≥ m` pebbles at `z`. -/
theorem reach_multi_pure {V : Type} [DecidableEq V] {G : Graph V}
    {o z : V} {rest : List V}
    (hnodup : (o :: rest).Nodup) (hchain : AdjChain G (o :: rest))
    (hlast : (o :: rest).getLast (by simp) = z) :
    ∀ m : Nat, ∃ D', Reach G (unitBoard o (m * 2 ^ rest.length)) D' ∧ m ≤ D' z := by
  intro m
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨unitBoard o 0, Reach.refl _, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨D₁, hr1, hz1⟩
    rcases reach_pure_delivery hnodup hchain hlast with ⟨D₂, hr2, hz2⟩
    have hadd : unitBoard o ((k + 1) * 2 ^ rest.length) =
                boardAdd (unitBoard o (k * 2 ^ rest.length)) (unitBoard o (2 ^ rest.length)) := by
      funext w; simp only [boardAdd, unitBoard]
      by_cases hwo : w = o
      · subst hwo; simp only [ite_true, Nat.add_mul, Nat.one_mul]
      · simp [hwo]
    rw [hadd]
    exact ⟨boardAdd D₁ D₂, hr1.superpose hr2, by simp only [boardAdd]; omega⟩

/-- Board representing the multiset of chosen tokens `toks : List (V × Nat)`. -/
def tokenBoard {V : Type} [DecidableEq V] : List (V × Nat) → Board V
  | [] => fun _ => 0
  | p :: rest => boardAdd (unitBoard p.1 1) (tokenBoard rest)

/-- Disjoint-stock Hub Delivery Theorem:
    Given hub `z` at distance `f` from `o` and `D - f` from `b`, if `toks` is a list of
    `k ≤ 2^(D - f)` chosen pebbles with `tokenBoard toks ≤ C` (all off `o`), each `(v, r) ∈ toks`
    having a `Nodup` chain `o -> z` of length `f` passing through `v` at index `1 ≤ r ≤ f`,
    and `2^D ≤ C o + ∑_{(v,r) ∈ toks} 2^r`, then `C` solves `b`! -/
theorem hub_delivery {V : Type} [DecidableEq V] {G : Graph V}
    {C : Board V} {o z b : V} {D f : Nat} (hf : f ≤ D)
    {oz_rest : List V} (hoz_nd : (o :: oz_rest).Nodup) (hoz_ch : AdjChain G (o :: oz_rest))
    (hoz_len : oz_rest.length = f) (hoz_last : (o :: oz_rest).getLast (by simp) = z)
    {zb_rest : List V} (hzb_nd : (z :: zb_rest).Nodup) (hzb_ch : AdjChain G (z :: zb_rest))
    (hzb_len : zb_rest.length = D - f) (hzb_last : (z :: zb_rest).getLast (by simp) = b)
    (toks : List (V × Nat))
    (htoks_len : toks.length ≤ 2 ^ (D - f))
    (htoks_off : ∀ p ∈ toks, p.1 ≠ o)
    (htoks_sub : boardLe (tokenBoard toks) C)
    (htoks_paths : ∀ p ∈ toks, 1 ≤ p.2 ∧ p.2 ≤ f ∧
      ∃ rest : List V, (o :: rest).Nodup ∧ AdjChain G (o :: rest) ∧
        rest.length = f ∧ (o :: rest).getLast (by simp) = z ∧
        ∃ hr : p.2 < (o :: rest).length, (o :: rest)[p.2] = p.1)
    (hbudget : 2 ^ D ≤ C o + BipartiteBalance.total toks (fun p => 2 ^ p.2)) :
    Solves G C b := by
  -- Step 1: Superpose all helper deliveries in `toks`, using `cost = ∑_{p ∈ toks} (2^f - 2^{p.2})` at `o`
  have hhelpers : ∀ (ts : List (V × Nat)),
      (∀ p ∈ ts, 1 ≤ p.2 ∧ p.2 ≤ f ∧
        ∃ rest : List V, (o :: rest).Nodup ∧ AdjChain G (o :: rest) ∧
          rest.length = f ∧ (o :: rest).getLast (by simp) = z ∧
          ∃ hr : p.2 < (o :: rest).length, (o :: rest)[p.2] = p.1) →
      ∃ D', Reach G (boardAdd (unitBoard o (BipartiteBalance.total ts (fun p => 2 ^ f - 2 ^ p.2))) (tokenBoard ts)) D' ∧
        ts.length ≤ D' z := by
    intro ts
    induction ts with
    | nil =>
      intro _
      exact ⟨boardAdd (unitBoard o 0) (tokenBoard []), Reach.refl _, Nat.zero_le _⟩
    | cons p rest ih =>
      intro hps
      rcases hps p (List.Mem.head rest) with ⟨hr1, hrf, pr, hnd, hch, hlen, hlast, hrlt, hvat⟩
      rcases ih (fun q hq => hps q (List.Mem.tail p hq)) with ⟨D_rest, hr_rest, hz_rest⟩
      rcases reach_one_helper_delivery hnd hch hlast hr1 hrlt hvat with ⟨D_p, hr_p, hz_p⟩
      rw [hlen] at hr_p
      have hcomm : boardAdd (unitBoard o (BipartiteBalance.total (p :: rest) (fun q => 2 ^ f - 2 ^ q.2)))
                     (tokenBoard (p :: rest)) =
                   boardAdd (boardAdd (unitBoard o (2 ^ f - 2 ^ p.2)) (unitBoard p.1 1))
                     (boardAdd (unitBoard o (BipartiteBalance.total rest (fun q => 2 ^ f - 2 ^ q.2))) (tokenBoard rest)) := by
        funext w
        simp only [boardAdd, tokenBoard, total_cons, unitBoard]
        by_cases hwo : w = o
        · simp only [hwo, ite_true]; omega
        · simp only [hwo, ite_false]; omega
      rw [hcomm]
      refine ⟨boardAdd D_p D_rest, hr_p.superpose hr_rest, ?_⟩
      simp only [boardAdd, List.length_cons]; omega
  rcases hhelpers toks htoks_paths with ⟨D_h, hr_h, hz_h⟩
  -- Step 2: Superpose `2^(D - f) - toks.length` pure deliveries `o -> z`
  let qPure := 2 ^ (D - f) - toks.length
  rcases reach_multi_pure hoz_nd hoz_ch hoz_last qPure with ⟨D_p, hr_p, hz_p⟩
  rw [hoz_len] at hr_p
  -- Step 3: Check total used stock ≤ C pointwise!
  let needO := BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2) + qPure * 2 ^ f
  have hcost_sum : BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2) + BipartiteBalance.total toks (fun p => 2 ^ p.2) =
      toks.length * 2 ^ f := by
    rw [← total_add_fn]
    have hc : BipartiteBalance.total toks (fun p => (2 ^ f - 2 ^ p.2) + 2 ^ p.2) =
              BipartiteBalance.total toks (fun _ => 1 * 2 ^ f) := by
      apply total_congr; intro p hp
      have hpf := (htoks_paths p hp).2.1
      have hpow : 2 ^ p.2 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hpf
      omega
    rw [hc, total_scale_right, total_const_one]
  have hpowD : 2 ^ (D - f) * 2 ^ f = 2 ^ D := by
    rw [← Nat.pow_add]; congr 1; omega
  have hneed_le : needO ≤ C o := by
    have h1 : needO + BipartiteBalance.total toks (fun p => 2 ^ p.2) = 2 ^ D := by
      calc needO + BipartiteBalance.total toks (fun p => 2 ^ p.2)
          = (BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2) + BipartiteBalance.total toks (fun p => 2 ^ p.2)) +
              qPure * 2 ^ f := by omega
        _ = toks.length * 2 ^ f + qPure * 2 ^ f := by rw [hcost_sum]
        _ = (toks.length + qPure) * 2 ^ f := (Nat.add_mul _ _ _).symm
        _ = 2 ^ (D - f) * 2 ^ f := by congr 1; omega
        _ = 2 ^ D := hpowD
    omega
  have htok_o0 : tokenBoard toks o = 0 := by
    have haux : ∀ (ts : List (V × Nat)), (∀ p ∈ ts, p.1 ≠ o) → tokenBoard ts o = 0 := by
      intro ts hts
      induction ts with
      | nil => rfl
      | cons p rest ih =>
        have hpo : p.1 ≠ o := hts p (List.Mem.head rest)
        have hr0 := ih (fun q hq => hts q (List.Mem.tail p hq))
        simp only [tokenBoard, boardAdd, unitBoard, hpo.symm, ite_false, hr0]
    exact haux toks htoks_off
  have hsub : boardLe
      (boardAdd (boardAdd (unitBoard o (BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2))) (tokenBoard toks))
                (unitBoard o (qPure * 2 ^ f))) C := by
    intro w
    by_cases hwo : w = o
    · subst hwo
      simp only [boardAdd, unitBoard, ite_true, htok_o0, Nat.add_zero]
      exact hneed_le
    · simp only [boardAdd, unitBoard, hwo, ite_false, Nat.zero_add, Nat.add_zero]
      exact htoks_sub w
  rcases (hr_h.superpose hr_p).mono hsub with ⟨C_z, hr_z, hle_z⟩
  have hz_cnt : 2 ^ (D - f) ≤ C_z z := by
    have h1 := hle_z z
    simp only [boardAdd] at h1
    omega
  -- Step 4: Push `2^(D - f)` pebbles along `z -> b`!
  rcases path_push zb_rest z C_z hzb_nd hzb_ch with ⟨C_fin, hr_fin, _, hdel_fin⟩
  rw [hzb_last, hzb_len] at hdel_fin
  have hpw_zb : 2 ^ (D - f) ≤ pathWeight C_z (z :: zb_rest) := by
    cases zb_rest with
    | nil => simp [pathWeight]; exact hz_cnt
    | cons _ _ => simp [pathWeight]; omega
  have hpos : 0 < 2 ^ (D - f) := two_pow_pos _
  have hwin : 1 ≤ pathWeight C_z (z :: zb_rest) / 2 ^ (D - f) := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hpw_zb
  exact ⟨C_fin, hr_z.trans hr_fin, Nat.le_trans hwin hdel_fin⟩

/-! ## 3. Explicit Spine & Word-Graph `Nodup` Chains -/

/-- Increasing spine list `[p_{a}, p_{a+1}, ..., p_{a+k}]`. -/
def spineList {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) : List (JVert L) :=
  match k with
  | 0 => [JVert.spine a hk]
  | r + 1 => JVert.spine a (by omega) :: spineList (a + 1) r (by omega)

theorem spineList_length {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).length = k + 1 := by
  induction k generalizing a with
  | zero => rfl
  | succ r ih => simp [spineList, ih]

theorem mem_spineList_iff {L : Nat} {a k : Nat} {hk : a + k ≤ DParam L} {v : JVert L} :
    v ∈ spineList a k hk ↔ ∃ j hj, a ≤ j ∧ j ≤ a + k ∧ v = JVert.spine j hj := by
  induction k generalizing a with
  | zero =>
    simp only [spineList, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨a, hk, Nat.le_refl _, by omega, rfl⟩
    · rintro ⟨j, hj, h1, h2, rfl⟩
      have : j = a := by omega
      subst this; rfl
  | succ r ih =>
    simp only [spineList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, h1, h2, rfl⟩)
      · exact ⟨a, by omega, Nat.le_refl _, by omega, rfl⟩
      · exact ⟨j, hj, by omega, by omega, rfl⟩
    · rintro ⟨j, hj, h1, h2, rfl⟩
      by_cases hja : j = a
      · subst hja; left; rfl
      · right; exact ⟨j, hj, by omega, by omega, rfl⟩

theorem spineList_nodup {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).Nodup := by
  induction k generalizing a with
  | zero => simp [spineList]
  | succ r ih =>
    simp only [spineList]
    rw [List.nodup_cons]
    refine ⟨?_, ih (a + 1) (by omega)⟩
    rw [mem_spineList_iff]
    rintro ⟨j, _, h1, _, heq⟩
    have hr := congrArg JVert.rank heq
    simp only [JVert.rank] at hr
    omega

theorem spineList_adjChain {L : Nat} (hL : 4 ≤ L) (a k : Nat) (hk : a + k ≤ DParam L) :
    AdjChain (JGraph L hL) (spineList a k hk) := by
  induction k generalizing a with
  | zero => trivial
  | succ r ih =>
    cases r with
    | zero =>
      simp only [spineList, AdjChain]
      exact ⟨Or.inl (JUp.spine_step a hk), trivial⟩
    | succ r' =>
      simp only [spineList, AdjChain] at ih ⊢
      exact ⟨Or.inl (JUp.spine_step a (by omega)), ih (a + 1) (by omega)⟩

theorem spineList_head {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).head (by cases k <;> simp [spineList]) = JVert.spine a (by omega) := by
  cases k <;> rfl

theorem JVert.spine_eq_cast {L : Nat} {j₁ j₂ : Nat} {hj₁ : j₁ ≤ DParam L} {hj₂ : j₂ ≤ DParam L}
    (h : j₁ = j₂) : JVert.spine j₁ hj₁ = JVert.spine j₂ hj₂ := by
  subst h; rfl

theorem getLast_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    l₁.getLast h1 = l₂.getLast h2 := by
  subst h; rfl

theorem list_eq_init_snoc {α : Type} : ∀ (l : List α) (h : l ≠ []),
    ∃ pre : List α, l = pre ++ [l.getLast h]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], rfl⟩
  | x :: y :: rest, _ => by
    rcases list_eq_init_snoc (y :: rest) (by simp) with ⟨pre, hpre⟩
    refine ⟨x :: pre, ?_⟩
    have hlast : (x :: y :: rest).getLast (by simp) = (y :: rest).getLast (by simp) := rfl
    rw [hlast, List.cons_append, ← hpre]

theorem nodup_reverse_of_nodup {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, ht⟩
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih ht, by simp, ?_⟩
    intro x hx y hy hxy; subst hxy
    rw [List.mem_singleton] at hy; subst hy
    rw [List.mem_reverse] at hx
    exact ha hx

theorem spineList_last {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).getLast (by cases k <;> simp [spineList]) = JVert.spine (a + k) hk := by
  induction k generalizing a with
  | zero => rfl
  | succ r ih =>
    have hne : spineList (L := L) (a + 1) r (by omega) ≠ [] := by cases r <;> simp [spineList]
    have hstep : (JVert.spine (L := L) a (by omega) :: spineList (L := L) (a + 1) r (by omega)).getLast (by simp) =
                 (spineList (L := L) (a + 1) r (by omega)).getLast hne := List.getLast_cons hne
    change (JVert.spine (L := L) a (by omega) :: spineList (L := L) (a + 1) r (by omega)).getLast (by simp) = _
    rw [hstep, ih (a + 1) (by omega)]
    exact JVert.spine_eq_cast (by omega)

/-- Exact `pathWeight` of `spineList a k hk` equals `∑_{i=0}^k 2^i C(p_{a+i})`. -/
theorem pathWeight_spineList {L : Nat} (C : Board (JVert L)) (a k : Nat) (hk : a + k ≤ DParam L) :
    pathWeight C (spineList a k hk) =
    BipartiteBalance.total (finList (k + 1)) (fun i => C (JVert.spine (a + i.val) (by omega)) * 2 ^ i.val) := by
  induction k generalizing a with
  | zero =>
    simp [spineList, pathWeight, finList]
  | succ r ih =>
    have hpw : pathWeight C (spineList a (r + 1) hk) =
               C (JVert.spine a (by omega)) + 2 * pathWeight C (spineList (a + 1) r (by omega)) := by
      cases r <;> rfl
    rw [hpw, ih (a + 1) (by omega)]
    have hfin_shift : ∀ (n : Nat) (f : Nat → Nat),
        f 0 + 2 * BipartiteBalance.total (finList n) (fun i => f (i.val + 1) * 2 ^ i.val) =
        BipartiteBalance.total (finList (n + 1)) (fun j => f j.val * 2 ^ j.val) := by
      intro n f
      induction n with
      | zero => simp [finList]
      | succ m ihm =>
        simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero] at ihm ⊢
        simp only [Fin.val_castSucc, Fin.val_last] at ihm ⊢
        rw [Nat.mul_add, ← Nat.add_assoc, ihm]
        congr 1
        rw [Nat.pow_succ]
        calc 2 * (f (m + 1) * 2 ^ m) = (2 * f (m + 1)) * 2 ^ m := (Nat.mul_assoc _ _ _).symm
          _ = (f (m + 1) * 2) * 2 ^ m := by rw [Nat.mul_comm 2 (f (m + 1))]
          _ = f (m + 1) * (2 ^ m * 2) := by rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
    have hres := hfin_shift (r + 1) (fun t => if h : a + t ≤ DParam L then C (JVert.spine (a + t) h) else 0)
    have hL1 : BipartiteBalance.total (finList (r + 1)) (fun i => C (JVert.spine (a + 1 + i.val) (by omega)) * 2 ^ i.val) =
               BipartiteBalance.total (finList (r + 1)) (fun i =>
                 (if h : a + (i.val + 1) ≤ DParam L then C (JVert.spine (a + (i.val + 1)) h) else 0) * 2 ^ i.val) := by
      apply total_congr; intro i _
      have hle : a + (i.val + 1) ≤ DParam L := by omega
      simp only [hle, dite_true]
      congr 2
      exact JVert.spine_eq_cast (by omega)
    have hR1 : BipartiteBalance.total (finList (r + 2)) (fun j => C (JVert.spine (a + j.val) (by omega)) * 2 ^ j.val) =
               BipartiteBalance.total (finList (r + 2)) (fun j =>
                 (if h : a + j.val ≤ DParam L then C (JVert.spine (a + j.val) h) else 0) * 2 ^ j.val) := by
      apply total_congr; intro j _
      have hle : a + j.val ≤ DParam L := by omega
      simp only [hle, dite_true]
    rw [hL1, hR1, ← hres]
    have h0 : a + 0 ≤ DParam L := by omega
    have h0eq : (if h : a + 0 ≤ DParam L then C (JVert.spine (a + 0) h) else 0) = C (JVert.spine a (by omega)) := by
      simp only [h0, dite_true]
      exact congrArg C (JVert.spine_eq_cast (Nat.add_zero a))
    rw [h0eq]

theorem head_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.head h₁ = l₂.head h₂ := by
  subst h; rfl

theorem spineList_ne_nil {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    spineList (L := L) a k hk ≠ [] := by
  cases k <;> simp [spineList]

theorem total_finList_cast {a b : Nat} (h : a = b) (f : Nat → Nat) :
    BipartiteBalance.total (finList a) (fun i => f i.val) =
    BipartiteBalance.total (finList b) (fun i => f i.val) := by
  subst h; rfl

theorem total_finList_head_split : ∀ (q : Nat) (g : Fin (q + 1) → Nat),
    BipartiteBalance.total (finList (q + 1)) g =
    g ⟨0, Nat.zero_lt_succ q⟩ + BipartiteBalance.total (finList q) (fun i => g ⟨i.val + 1, by omega⟩) := by
  intro q
  induction q with
  | zero => intro g; simp [finList]
  | succ s ih =>
    intro g
    simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero]
    have h1 := ih (fun j => g (Fin.castSucc j))
    simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero] at h1
    rw [h1, Nat.add_assoc]
    congr 1

theorem head_le_pathWeight {V : Type} (C : Board V) (u : V) (rest : List V) :
    C u ≤ pathWeight C (u :: rest) := by
  cases rest <;> simp [pathWeight]

/-- Exact `pathWeight` of `(spineList a k hk).reverse` equals `∑_{i=0}^k 2^(k - i) C(p_{a+i})`. -/
theorem pathWeight_spineList_reverse {L : Nat} (C : Board (JVert L)) (a k : Nat) (hk : a + k ≤ DParam L) :
    pathWeight C (spineList a k hk).reverse =
    BipartiteBalance.total (finList (k + 1)) (fun i => C (JVert.spine (a + i.val) (by omega)) * 2 ^ (k - i.val)) := by
  have hpw_snoc : ∀ (xs : List (JVert L)) (u : JVert L), xs ≠ [] →
      pathWeight C (xs ++ [u]) = pathWeight C xs + C u * 2 ^ xs.length := by
    intro xs u
    induction xs with
    | nil => intro h; exact absurd rfl h
    | cons x rest ih =>
      intro _
      cases rest with
      | nil => simp only [List.cons_append, List.nil_append, pathWeight, List.length_singleton, Nat.pow_one]; rw [Nat.mul_comm]
      | cons y rest' =>
        have hcons : y :: (rest' ++ [u]) = (y :: rest') ++ [u] := rfl
        simp only [List.cons_append, pathWeight, List.length_cons]
        rw [hcons, ih (by simp)]
        simp only [List.length_cons]
        have hpow : 2 ^ (rest'.length + 1 + 1) = 2 * 2 ^ (rest'.length + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [Nat.mul_add, hpow, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (C u)]
        omega
  induction k generalizing a with
  | zero =>
    simp [spineList, pathWeight, finList]
  | succ r ih =>
    have hrev : (spineList a (r + 1) hk).reverse =
                (spineList (a + 1) r (by omega)).reverse ++ [JVert.spine a (by omega)] := by
      simp [spineList]
    have hne : (spineList (L := L) (a + 1) r (by omega)).reverse ≠ [] := by
      intro h; have hlen := congrArg List.length h
      rw [List.length_reverse, spineList_length] at hlen; simp at hlen
    rw [hrev, hpw_snoc _ _ hne, List.length_reverse, spineList_length, ih (a + 1) (by omega)]
    have hfin_rev : ∀ (n : Nat) (f : Nat → Nat),
        BipartiteBalance.total (finList n) (fun i => f (i.val + 1) * 2 ^ (n - 1 - i.val)) + f 0 * 2 ^ n =
        BipartiteBalance.total (finList (n + 1)) (fun j => f j.val * 2 ^ (n - j.val)) := by
      intro n f
      cases n with
      | zero => simp [finList]
      | succ m =>
        rw [total_finList_head_split (m + 1), Nat.add_comm]
        simp only [Nat.sub_zero]
        congr 1
        apply total_congr; intro i _
        have heq : m + 1 - (i.val + 1) = m - i.val := by omega
        simp only [Nat.add_sub_cancel, heq]
    have hres := hfin_rev (r + 1) (fun t => if h : a + t ≤ DParam L then C (JVert.spine (a + t) h) else 0)
    have hL1 : BipartiteBalance.total (finList (r + 1)) (fun i => C (JVert.spine (a + 1 + i.val) (by omega)) * 2 ^ (r - i.val)) =
               BipartiteBalance.total (finList (r + 1)) (fun i =>
                 (if h : a + (i.val + 1) ≤ DParam L then C (JVert.spine (a + (i.val + 1)) h) else 0) * 2 ^ (r + 1 - 1 - i.val)) := by
      apply total_congr; intro i _
      have hle : a + (i.val + 1) ≤ DParam L := by omega
      simp only [hle, dite_true, Nat.add_sub_cancel]
      congr 2
      exact JVert.spine_eq_cast (by omega)
    have hR1 : BipartiteBalance.total (finList (r + 2)) (fun j => C (JVert.spine (a + j.val) (by omega)) * 2 ^ (r + 1 - j.val)) =
               BipartiteBalance.total (finList (r + 2)) (fun j =>
                 (if h : a + j.val ≤ DParam L then C (JVert.spine (a + j.val) h) else 0) * 2 ^ (r + 1 - j.val)) := by
      apply total_congr; intro j _
      have hle : a + j.val ≤ DParam L := by omega
      simp only [hle, dite_true]
    rw [hL1, hR1, ← hres]
    have h0 : a + 0 ≤ DParam L := by omega
    have h0eq : (if h : a + 0 ≤ DParam L then C (JVert.spine (a + 0) h) else 0) = C (JVert.spine a (by omega)) := by
      simp only [h0, dite_true]
      exact congrArg C (JVert.spine_eq_cast (Nat.add_zero a))
    rw [h0eq]

/-- Convert any `JUpPath L u v` into an explicit strictly rank-increasing `Nodup` `AdjChain`. -/
theorem jUpPath_to_chain {L : Nat} (hL : 4 ≤ L) {u v : JVert L} (hp : JUpPath L u v) :
    ∃ rest : List (JVert L),
      (u :: rest).Nodup ∧ AdjChain (JGraph L hL) (u :: rest) ∧
      rest.length = v.rank - u.rank ∧
      (u :: rest).getLast (by simp) = v ∧
      (∀ x ∈ rest, u.rank < x.rank) ∧
      (∀ x ∈ u :: rest, x.rank ≤ v.rank) := by
  induction hp with
  | refl x =>
    refine ⟨[], by simp, trivial, by simp, rfl, ?_, ?_⟩
    · intro _ h; cases h
    · intro w hw
      cases hw with
      | head => exact Nat.le_refl _
      | tail _ hm => cases hm
  | @step x y z hxy hyz ih =>
    rcases ih with ⟨rest, hnd, hch, hlen, hlast, hgt, hle_z⟩
    have hr := JUp.rank_succ (hL := hL) hxy
    have hle := JUpPath.rank_le hL hyz
    refine ⟨y :: rest, ?_, ⟨Or.inl hxy, hch⟩, ?_, hlast, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      cases hmem with
      | head => omega
      | tail _ hm => have := hgt x hm; omega
    · simp only [List.length_cons]; omega
    · intro w hw
      cases hw with
      | head => omega
      | tail _ hm => have := hgt w hm; omega
    · intro w hw
      cases hw with
      | head => omega
      | tail _ hm => exact hle_z w hm

/-- Every vertex `v` of `J(L)` lies on an increasing `JUpPath` from `p_0` to `p_D`! -/
theorem jUpPath_from_p0 {L : Nat} (hL : 4 ≤ L) (v : JVert L) :
    JUpPath L (p0 L) v := by
  have hspine : ∀ j (hj : j ≤ DParam L), JUpPath L (p0 L) (JVert.spine j hj) := by
    intro j
    induction j with
    | zero => intro _; exact JUpPath.refl _
    | succ r ih =>
      intro hr
      exact (ih (by omega)).trans (JUpPath.step (JUp.spine_step r hr) (JUpPath.refl _))
  cases v with
  | spine j hj => exact hspine j hj
  | word j hj7 hjD w hlen =>
    by_cases hj8 : j = 8
    · subst hj8
      have hh := hParam_ge hL
      have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
      cases hwl : w.letters with
      | nil => exact absurd hwl w.ne_nil
      | cons a t =>
        cases t with
        | cons _ _ => simp [hwl] at hlen1
        | nil =>
          have hweq : w = singleWord a := Word.ext hwl
          subst hweq
          have h1 := hspine 6 (by have := DParam_ge hL; omega)
          have h2 : JUp L (JVert.spine 6 (by have := DParam_ge hL; omega)) (word7 hL a) :=
            JUp.spine_to_word 7 (Nat.le_refl 7) (by have := DParam_ge hL; omega) (by omega)
              (singleWord a) (singleWord_len_le a _)
          have h3 : JUp L (word7 hL a) (JVert.word 8 hj7 hjD (singleWord a) hlen) :=
            JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a) (singleWord_len_le a _) hlen
          exact h1.trans (JUpPath.step h2 (JUpPath.step h3 (JUpPath.refl _)))
    · exact (hspine (j - 1) (by omega)).trans
        (JUpPath.step (JUp.spine_to_word j hj7 hjD hj8 w hlen) (JUpPath.refl _))

theorem jUpPath_to_pD {L : Nat} (v : JVert L) :
    JUpPath L v (pD L) := by
  have hspine : ∀ k j (hj : j + k = DParam L), JUpPath L (JVert.spine j (by omega)) (pD L) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have : j = DParam L := by omega
      subst this; exact JUpPath.refl _
    | succ r ih =>
      intro j hj
      exact JUpPath.step (JUp.spine_step j (by omega)) (ih (j + 1) (by omega))
  cases v with
  | spine j hj => exact hspine (DParam L - j) j (by omega)
  | word j hj7 hjD w hlen =>
    rcases word_repeat_path hj7 hjD (Nat.le_refl _) w hlen with ⟨hlen_top, hrep⟩
    exact hrep.trans (JUpPath.step (JUp.word_to_top (by omega) (Nat.le_refl _) w hlen_top) (JUpPath.refl _))

/-- Spine increasing path between any two spine ranks `a ≤ b`. -/
theorem jUpPath_spine {L : Nat} {a b : Nat} (hab : a ≤ b) (hb : b ≤ DParam L) :
    JUpPath L (JVert.spine a (Nat.le_trans hab hb)) (JVert.spine b hb) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact JUpPath.refl _
  | succ r ih =>
    exact (ih (by omega) (by omega)).trans
      (JUpPath.step (JUp.spine_step (a + r) hb) (JUpPath.refl _))

/-- Concatenate two `JUpPath`s `u -> v -> w` into a single `Nodup` `AdjChain` with `v` at index `v.rank - u.rank`. -/
theorem concat_jUpPaths {L : Nat} (hL : 4 ≤ L) {u v w : JVert L}
    (h1 : JUpPath L u v) (h2 : JUpPath L v w) :
    ∃ rest : List (JVert L),
      (u :: rest).Nodup ∧ AdjChain (JGraph L hL) (u :: rest) ∧
      rest.length = w.rank - u.rank ∧
      (u :: rest).getLast (by simp) = w ∧
      ∃ hr : v.rank - u.rank < (u :: rest).length, (u :: rest)[v.rank - u.rank] = v := by
  rcases jUpPath_to_chain hL h1 with ⟨r1, hnd1, hch1, hlen1, hlast1, _, hle1⟩
  rcases jUpPath_to_chain hL h2 with ⟨r2, hnd2, hch2, hlen2, hlast2, hgt2, _⟩
  have hr1 := JUpPath.rank_le hL h1
  have hr2 := JUpPath.rank_le hL h2
  have hnd : (u :: (r1 ++ r2)).Nodup := by
    have heq : u :: (r1 ++ r2) = (u :: r1) ++ r2 := rfl
    rw [heq, List.nodup_append]
    rw [List.nodup_cons] at hnd2
    refine ⟨hnd1, hnd2.2, ?_⟩
    intro x hx y hy hxy; subst hxy
    have h1x := hle1 x hx
    have h2x := hgt2 x hy
    omega
  have hch : AdjChain (JGraph L hL) (u :: (r1 ++ r2)) := by
    cases r2 with
    | nil => simpa using hch1
    | cons b r2' =>
      have hvb : (JGraph L hL).adj v b := hch2.1
      have hsplit : ∃ pre, u :: r1 = pre ++ [v] := by
        rcases list_eq_init_snoc (u :: r1) (by simp) with ⟨pre, hpre⟩
        rw [hlast1] at hpre
        exact ⟨pre, hpre⟩
      rcases hsplit with ⟨pre, hpre⟩
      have heq : u :: (r1 ++ b :: r2') = pre ++ [v] ++ b :: r2' := by
        calc u :: (r1 ++ b :: r2') = (u :: r1) ++ (b :: r2') := rfl
          _ = (pre ++ [v]) ++ (b :: r2') := by rw [hpre]
      rw [heq]
      exact adjChain_append (hpre ▸ hch1) hch2.2 hvb
  have hlast : (u :: (r1 ++ r2)).getLast (by simp) = w := by
    cases r2 with
    | nil =>
      simp only [List.append_nil]
      exact hlast1.trans (by simpa using hlast2)
    | cons b r2' =>
      have hne : b :: r2' ≠ [] := by simp
      have heq : u :: (r1 ++ b :: r2') = (u :: r1) ++ (b :: r2') := rfl
      calc (u :: (r1 ++ b :: r2')).getLast (by simp)
          = ((u :: r1) ++ (b :: r2')).getLast (by simp) := getLast_eq_of_eq heq _ _
        _ = (b :: r2').getLast hne := List.getLast_append_of_ne_nil _ hne
        _ = w := hlast2
  have hidx_lt : v.rank - u.rank < (u :: (r1 ++ r2)).length := by
    simp only [List.length_cons, List.length_append]; omega
  have hidx_eq : (u :: (r1 ++ r2))[v.rank - u.rank]'hidx_lt = v := by
    have heq : u :: (r1 ++ r2) = (u :: r1) ++ r2 := rfl
    have hlt1 : v.rank - u.rank < (u :: r1).length := by simp only [List.length_cons]; omega
    have hget1 : ((u :: r1) ++ r2)[v.rank - u.rank]'(by rw [← heq]; exact hidx_lt) =
                 (u :: r1)[v.rank - u.rank]'hlt1 := List.getElem_append_left hlt1
    have hlast_idx : (u :: r1)[r1.length]'(by simp) = (u :: r1).getLast (by simp) := by
      rw [List.getLast_eq_getElem]; simp
    have hr1_eq : v.rank - u.rank = r1.length := hlen1.symm
    calc (u :: (r1 ++ r2))[v.rank - u.rank]'hidx_lt
        = (u :: r1)[v.rank - u.rank]'hlt1 := hget1
      _ = (u :: r1)[r1.length]'(by simp) := by congr 1
      _ = v := hlast_idx.trans hlast1
  refine ⟨r1 ++ r2, hnd, hch, by simp [hlen1, hlen2]; omega, hlast, hidx_lt, hidx_eq⟩

/-- Reverse any `Nodup` `AdjChain` `u :: rest` ending at `w` with `v` at index `r`:
    gives a `Nodup` `AdjChain` `w :: rev_rest` ending at `u` with `v` at index `rest.length - r`! -/
theorem reverse_chain_with_mid {V : Type} {G : Graph V} {u v w : V} {rest : List V} {r : Nat}
    (hnd : (u :: rest).Nodup) (hch : AdjChain G (u :: rest))
    (hlast : (u :: rest).getLast (by simp) = w)
    (hr : r < (u :: rest).length) (hvat : (u :: rest)[r]'hr = v) :
    ∃ rev_rest : List V,
      (w :: rev_rest).Nodup ∧ AdjChain G (w :: rev_rest) ∧
      rev_rest.length = rest.length ∧
      (w :: rev_rest).getLast (by simp) = u ∧
      ∃ hr' : rest.length - r < (w :: rev_rest).length, (w :: rev_rest)[rest.length - r]'hr' = v := by
  have hrev_ne : (u :: rest).reverse ≠ [] := by simp
  have hrev_head : (u :: rest).reverse.head hrev_ne = w := by
    rw [List.head_reverse]; exact hlast
  cases hrev : (u :: rest).reverse with
  | nil => exact absurd hrev hrev_ne
  | cons hd tl =>
    have hhd : hd = w := by rw [← hrev_head]; simp [hrev]
    rw [hhd] at hrev
    have hnd_rev : (w :: tl).Nodup := by rw [← hrev]; exact nodup_reverse_of_nodup hnd
    have hch_rev : AdjChain G (w :: tl) := by rw [← hrev]; exact adjChain_reverse hch
    have hlen_rev : tl.length = rest.length := by
      have h := congrArg List.length hrev
      simp only [List.length_reverse, List.length_cons] at h
      omega
    have hlast_rev : (w :: tl).getLast (by simp) = u := by
      have h := List.getLast_reverse (l := u :: rest) (by simp)
      calc (w :: tl).getLast (by simp)
          = (u :: rest).reverse.getLast hrev_ne := getLast_eq_of_eq hrev.symm _ _
        _ = u := h
    have hr'_lt : rest.length - r < (w :: tl).length := by simp only [List.length_cons, hlen_rev]; omega
    have hget_rev : (w :: tl)[rest.length - r]'hr'_lt = v := by
      have h1 : (w :: tl)[rest.length - r]'hr'_lt =
                (u :: rest).reverse[rest.length - r]'(by rw [hrev]; exact hr'_lt) := by
        simp [hrev]
      rw [h1, List.getElem_reverse]
      have hidx : (u :: rest).length - 1 - (rest.length - r) = r := by
        simp only [List.length_cons] at hr ⊢; omega
      have heq_elem : (u :: rest)[(u :: rest).length - 1 - (rest.length - r)]'(by omega) =
                      (u :: rest)[r]'hr := by congr 1
      rw [heq_elem, hvat]
    exact ⟨tl, hnd_rev, hch_rev, hlen_rev, hlast_rev, hr'_lt, hget_rev⟩

/-- Reverse any `JUpPath` `u -> w` directly into a `Nodup` `AdjChain` `w :: rev_rest` ending at `u`. -/
theorem reverse_jUpPath {L : Nat} (hL : 4 ≤ L) {u w : JVert L} (h : JUpPath L u w) :
    ∃ rev_rest : List (JVert L),
      (w :: rev_rest).Nodup ∧ AdjChain (JGraph L hL) (w :: rev_rest) ∧
      rev_rest.length = w.rank - u.rank ∧
      (w :: rev_rest).getLast (by simp) = u := by
  rcases jUpPath_to_chain hL h with ⟨rest, hnd, hch, hlen, hlast, _, _⟩
  rcases reverse_chain_with_mid (r := 0) hnd hch hlast (by simp) rfl with
    ⟨rev_rest, hnd', hch', hlen', hlast', _, _⟩
  exact ⟨rev_rest, hnd', hch', by omega, hlast'⟩

/-! ## 4. Upfront Single-Site Word Reduction -/

/-- Exact net effect of reducing one word vertex `v`:
    - If `v = [j, w]` with `j ≠ 8`: moves `C v / 2` pebbles from `v` to `spine (j - 1)`.
    - If `v = [8, a]`: moves `2 * (C v / 4)` from `[8, a]` to `[7, a]` and `C v / 4` from `[7, a]` to `spine 6`,
      leaving `[7, a]` and all other vertices unchanged! -/
def redTarget {L : Nat} (hL : 4 ≤ L) : JVert L → JVert L
  | .spine j hj => .spine j hj
  | .word j hj7 hjD _ _ =>
    if j = 8 then JVert.spine 6 (by have := DParam_ge hL; have := hParam_ge hL; omega)
    else JVert.spine (j - 1) (by omega)

def redGroupSize {L : Nat} : JVert L → Nat
  | .spine _ _ => 1
  | .word j _ _ _ _ => if j = 8 then 4 else 2

theorem redTarget_spine_bounds {L : Nat} (hL : 4 ≤ L) {v : JVert L}
    (hw : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen) :
    ∃ k hk, 6 ≤ k ∧ k ≤ DParam L - 2 ∧ redTarget hL v = JVert.spine k hk := by
  rcases hw with ⟨j, hj7, hjD, w, hlen, rfl⟩
  simp only [redTarget]
  have hD := DParam_ge hL; have hh := hParam_ge hL
  by_cases hj8 : j = 8
  · simp only [hj8, ite_true]; exact ⟨6, by omega, Nat.le_refl 6, by omega, rfl⟩
  · simp only [hj8, ite_false]; exact ⟨j - 1, by omega, by omega, by omega, rfl⟩

/-- Execute the legal reduction at a single word vertex `v`, changing ONLY `v` and `redTarget hL v`! -/
theorem reach_reduce_one_word {L : Nat} (hL : 4 ≤ L) (C : Board (JVert L)) (v : JVert L)
    (hw : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen) :
    let q := C v / redGroupSize v
    let s := redTarget hL v
    let C' : Board (JVert L) := fun x =>
      if x = v then C v % redGroupSize v
      else if x = s then C s + q
      else C x
    Reach (JGraph L hL) C C' := by
  rcases hw with ⟨j, hj7, hjD, w, hlen, rfl⟩
  have hD := DParam_ge hL; have hh := hParam_ge hL
  by_cases hj8 : j = 8
  · subst hj8
    have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
    cases hwl : w.letters with
    | nil => exact absurd hwl w.ne_nil
    | cons a t =>
      cases t with
      | cons _ _ => simp [hwl] at hlen1
      | nil =>
        have hweq : w = singleWord a := Word.ext hwl
        subst hweq
        let v8 : JVert L := JVert.word 8 hj7 hjD (singleWord a) hlen
        let v7 : JVert L := word7 hL a
        let p6 : JVert L := JVert.spine 6 (by omega)
        let q := C v8 / 4
        have hadj1 : (JGraph L hL).adj v8 v7 := by
          right
          exact JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a) (singleWord_len_le a _) hlen
        have hadj2 : (JGraph L hL).adj v7 p6 := by
          right
          exact JUp.spine_to_word 7 (Nat.le_refl 7) (by omega) (by omega)
            (singleWord a) (singleWord_len_le a _)
        have h1 : Reach (JGraph L hL) C (afterBatch C v8 v7 (2 * q)) :=
          reach_batchMove hadj1 (2 * q) (by omega)
        have hne87 : v7 ≠ v8 := fun h => by have hr := congrArg JVert.rank h; simp [v7, v8, word7, JVert.rank] at hr
        have h2 : Reach (JGraph L hL) (afterBatch C v8 v7 (2 * q))
            (afterBatch (afterBatch C v8 v7 (2 * q)) v7 p6 q) :=
          reach_batchMove hadj2 q (by simp [afterBatch, hne87])
        have hfin : afterBatch (afterBatch C v8 v7 (2 * q)) v7 p6 q =
            fun x => if x = v8 then C v8 % redGroupSize v8
                     else if x = redTarget hL v8 then C (redTarget hL v8) + C v8 / redGroupSize v8
                     else C x := by
          funext x
          have hne68 : p6 ≠ v8 := by intro h; simp only [p6, v8] at h; cases h
          have hne67 : p6 ≠ v7 := by intro h; simp only [p6, v7, word7] at h; cases h
          have hrg : redGroupSize v8 = 4 := rfl
          have hrt : redTarget hL v8 = p6 := rfl
          rw [hrg, hrt]
          simp only [afterBatch]
          by_cases hx8 : x = v8
          · subst hx8
            simp only [hne87.symm, hne68.symm, ite_true, ite_false]; omega
          · by_cases hx7 : x = v7
            · subst hx7
              simp only [hx8, hne67.symm, ite_true, ite_false]; omega
            · by_cases hx6 : x = p6
              · subst hx6
                simp only [hx8, hx7, ite_true, ite_false]; rfl
              · simp only [hx8, hx7, hx6, ite_false]
        dsimp only
        rw [← hfin]
        exact h1.trans h2
  · let vw : JVert L := JVert.word j hj7 hjD w hlen
    let pj : JVert L := JVert.spine (j - 1) (by omega)
    let q := C vw / 2
    have hadj : (JGraph L hL).adj vw pj :=
      Or.inr (JUp.spine_to_word j hj7 hjD hj8 w hlen)
    have h1 : Reach (JGraph L hL) C (afterBatch C vw pj q) :=
      reach_batchMove hadj q (by omega)
    have hfin : afterBatch C vw pj q =
        fun x => if x = vw then C vw % redGroupSize vw
                 else if x = redTarget hL vw then C (redTarget hL vw) + C vw / redGroupSize vw
                 else C x := by
      funext x
      have hrg : redGroupSize vw = 2 := by simp [redGroupSize, vw, hj8]
      have hrt : redTarget hL vw = pj := by simp [redTarget, vw, hj8, pj]
      rw [hrg, hrt]
      simp only [afterBatch]
      by_cases hxw : x = vw
      · subst hxw; simp only [ite_true]; omega
      · by_cases hxp : x = pj
        · subst hxp; simp only [hxw, ite_false, ite_true]; rfl
        · simp only [hxw, hxp, ite_false]
    dsimp only
    rw [← hfin]
    exact h1

/-- Bookkeeping spine weights: for ANY weight function `wt : JVert L → Nat` on spine vertices
    such that every `6 ≤ k ≤ D - 2` satisfies `2 * redGroupSize v ≤ wt (redTarget hL v)` (wait:
    for `U + V` we need `redGroupSize v ≤ wt (redTarget hL v)`, and for endpoint orientation we need
    `2 * redGroupSize v ≤ wt (redTarget hL v)`!), reducing ALL word vertices preserves the total
    potential inequality! Let's prove ONE single simultaneous reduction theorem capturing ALL THREE! -/
theorem initial_word_reduction {L : Nat} (hL : 4 ≤ L) (C : Board (JVert L)) :
    ∃ C' : Board (JVert L),
      Reach (JGraph L hL) C C' ∧
      (∀ v ∈ allWordVerts L, C' v ≤ redGroupSize v - 1) ∧
      C' (p0 L) = C (p0 L) ∧
      C' (pD L) = C (pD L) ∧
      -- Exact residual word mass `r` satisfies `2 * r < 2 ^ h`
      2 * BipartiteBalance.total (allWordVerts L) C' < 2 ^ hParam L ∧
      -- (1) For every cut `0 < c < D`, `U(C', c) + V(C', c) ≥ mass C - r`
      (∀ (c : Nat) (_hc0 : 0 < c) (hcD : c < DParam L),
        mass (JGraph L hL) C ≤
          pathWeight C' (spineList 0 c (by omega)) +
          BipartiteBalance.total (finList (DParam L - c)) (fun i =>
            C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val))) +
          BipartiteBalance.total (allWordVerts L) C') ∧
      -- (2) Forward path weight: `pathWeight C' (p0..pD) ≥ C' p0 + 2 * (mass C - C' p0 - r)`
      (C' (p0 L) + 2 * mass (JGraph L hL) C ≤
        pathWeight C' (spineList 0 (DParam L) (by omega)) +
        2 * C' (p0 L) + 2 * BipartiteBalance.total (allWordVerts L) C') ∧
      -- (3) Reverse path weight: `pathWeight C' (pD..p0) ≥ C' pD + 2 * (mass C - C' pD - r)`
      (C' (pD L) + 2 * mass (JGraph L hL) C ≤
        pathWeight C' (spineList 0 (DParam L) (by omega)).reverse +
        2 * C' (pD L) + 2 * BipartiteBalance.total (allWordVerts L) C') := by
  have hD := DParam_ge hL; have hh := hParam_ge hL
  -- Helper: every element of `allWordVerts L` is a `JVert.word`
  have hall_word : ∀ v ∈ allWordVerts L, ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
    intro v hv
    unfold allWordVerts at hv
    rw [List.mem_flatMap] at hv
    rcases hv with ⟨j, _, hm⟩
    split at hm
    · rw [mem_wordsAtRank_iff] at hm
      rcases hm with ⟨w, hlen, _, rfl⟩
      exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
    · cases hm
  -- Induct on any `Nodup` list `ws` of word vertices!
  -- Track the invariant: for any `ws`, we reach `C'` where:
  --  (a) `∀ v ∈ ws, C' v = C v % redGroupSize v`
  --  (b) `∀ v, v ∉ ws → (∀ j hj, v ≠ JVert.spine j hj) → C' v = C v`
  --  (c) `C' (p0 L) = C (p0 L)` and `C' (pD L) = C (pD L)`
  --  (d) for every spine weight `wt : Nat → Nat` with `wt 0` arbitrary and `∀ k, 6 ≤ k ≤ D-2 → alpha * 4 ≤ wt k ∧ alpha * 2 ≤ wt k`:
  --      actually even simpler: track the EXACT spine-addition invariant:
  --      `∀ (wt : JVert L → Nat), (∀ v ∈ ws, wt (redTarget hL v) ≥ a * redGroupSize v) →`
  --      `  ∑_{spine} C' * wt + a * ∑_{ws} C' ≥ ∑_{spine} C * wt + a * ∑_{ws} C`!
  -- WHOA!! LOOK HOW GENERAL AND ONE-LINE THAT INVARIANT IS!!
  have hreduce_list : ∀ (ws : List (JVert L)), ws.Nodup →
      (∀ v ∈ ws, ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen) →
      ∃ C' : Board (JVert L),
        Reach (JGraph L hL) C C' ∧
        (∀ v ∈ ws, C' v ≤ redGroupSize v - 1) ∧
        (∀ x, (∃ j hj7 hjD w hlen, x = JVert.word j hj7 hjD w hlen) → x ∉ ws → C' x = C x) ∧
        C' (p0 L) = C (p0 L) ∧
        C' (pD L) = C (pD L) ∧
        (∀ (a : Nat) (wt : JVert L → Nat),
          (∀ v ∈ ws, a * redGroupSize v ≤ wt (redTarget hL v)) →
          BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) + a * BipartiteBalance.total ws C ≤
          BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) + a * BipartiteBalance.total ws C') := by
    intro ws
    induction ws with
    | nil =>
      intro _ _
      refine ⟨C, Reach.refl C, ?_, fun _ _ _ => rfl, rfl, rfl, ?_⟩
      · intro _ h; cases h
      · intro a wt _; exact Nat.le_refl _
    | cons v rest ih =>
      intro hnd hwords
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hv_not, hrest_nd⟩
      have hv_word := hwords v (List.Mem.head rest)
      rcases ih hrest_nd (fun x hx => hwords x (List.Mem.tail v hx)) with
        ⟨C₁, hr1, hres1, hkeep1, hp0_1, hpD_1, hinv1⟩
      have hC1v : C₁ v = C v := hkeep1 v hv_word hv_not
      let q := C₁ v / redGroupSize v
      let s := redTarget hL v
      let C₂ : Board (JVert L) := fun x =>
        if x = v then C₁ v % redGroupSize v
        else if x = s then C₁ s + q
        else C₁ x
      have hr2 : Reach (JGraph L hL) C₁ C₂ := reach_reduce_one_word hL C₁ v hv_word
      rcases redTarget_spine_bounds hL hv_word with ⟨ks, hks, hks6, hksD, hs_eq0⟩
      have hs_eq : s = JVert.spine ks hks := hs_eq0
      have hs_in_spine : s ∈ allSpineVerts L := by
        unfold allSpineVerts
        rw [List.mem_map]
        exact ⟨⟨ks, by omega⟩, mem_finList _, hs_eq.symm⟩
      have hne_sv : s ≠ v := by
        rcases hv_word with ⟨_, _, _, _, _, rfl⟩
        rw [hs_eq]; intro h; cases h
      have hne_p0_v : p0 L ≠ v := by rcases hv_word with ⟨_, _, _, _, _, rfl⟩; intro h; cases h
      have hne_pD_v : pD L ≠ v := by rcases hv_word with ⟨_, _, _, _, _, rfl⟩; intro h; cases h
      have hne_p0_s : p0 L ≠ s := by rw [hs_eq]; intro h; cases h; omega
      have hne_pD_s : pD L ≠ s := by rw [hs_eq]; intro h; cases h; omega
      have hrg_pos : 1 ≤ redGroupSize v := by
        rcases hv_word with ⟨j, _, _, _, _, rfl⟩
        simp only [redGroupSize]; split <;> omega
      refine ⟨C₂, hr1.trans hr2, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head =>
          simp only [C₂, ite_true]
          have hmod := Nat.mod_lt (C₁ v) (by omega : 0 < redGroupSize v)
          omega
        | tail _ hxm =>
          have hxv : x ≠ v := fun h => hv_not (h ▸ hxm)
          have hxs : x ≠ s := by
            rcases hwords x (List.Mem.tail v hxm) with ⟨_, _, _, _, _, rfl⟩
            rw [hs_eq]; intro h; cases h
          simp only [C₂, hxv, hxs, ite_false]
          exact hres1 x hxm
      · intro x hx_word hx_not
        have hxv : x ≠ v := fun h => hx_not (h ▸ List.Mem.head rest)
        have hx_rest : x ∉ rest := fun h => hx_not (List.Mem.tail v h)
        have hxs : x ≠ s := by
          rcases hx_word with ⟨_, _, _, _, _, rfl⟩
          rw [hs_eq]; intro h; cases h
        simp only [C₂, hxv, hxs, ite_false]
        exact hkeep1 x hx_word hx_rest
      · simp only [C₂, hne_p0_v, hne_p0_s, ite_false]; exact hp0_1
      · simp only [C₂, hne_pD_v, hne_pD_s, ite_false]; exact hpD_1
      · intro a wt hwt
        have h1 := hinv1 a wt (fun x hx => hwt x (List.Mem.tail v hx))
        have hwt_v := hwt v (List.Mem.head rest)
        -- Compare spine sum on C₂ vs C₁: increases by `q * wt s`!
        have hspine_diff : BipartiteBalance.total (allSpineVerts L) (fun x => C₂ x * wt x) =
            BipartiteBalance.total (allSpineVerts L) (fun x => C₁ x * wt x) + q * wt s := by
          have hsp : BipartiteBalance.total (allSpineVerts L) (fun x => C₂ x * wt x) =
              BipartiteBalance.total (allSpineVerts L) (fun x => C₁ x * wt x + (if x = s then q * wt s else 0)) := by
            apply total_congr; intro x hx
            have hxv : x ≠ v := by
              unfold allSpineVerts at hx; rw [List.mem_map] at hx
              rcases hx with ⟨_, _, rfl⟩
              rcases hv_word with ⟨_, _, _, _, _, rfl⟩
              intro h; cases h
            by_cases hxs : x = s
            · subst hxs; simp only [C₂, hxv, ite_false, ite_true, Nat.add_mul]
            · simp only [C₂, hxv, hxs, ite_false, Nat.add_zero]
          rw [hsp, total_add_fn, total_ite_eq (allSpineVerts_nodup L) hs_in_spine]
        -- On `rest`, `C₂ x = C₁ x`
        have hrest_eq : BipartiteBalance.total rest C₂ = BipartiteBalance.total rest C₁ := by
          apply total_congr; intro x hx
          have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
          have hxs : x ≠ s := by
            rcases hwords x (List.Mem.tail v hx) with ⟨_, _, _, _, _, rfl⟩
            rw [hs_eq]; intro h; cases h
          simp only [C₂, hxv, hxs, ite_false]
        -- At `v`, `C₁ v = redGroupSize v * q + C₂ v`
        have hdiv_mod : redGroupSize v * q + C₂ v = C₁ v := by
          simp only [C₂, ite_true, q]
          exact Nat.div_add_mod (C₁ v) (redGroupSize v)
        have hgain : a * (redGroupSize v * q) ≤ q * wt s := by
          calc a * (redGroupSize v * q) = (a * redGroupSize v) * q := (Nat.mul_assoc _ _ _).symm
            _ ≤ wt s * q := Nat.mul_le_mul_right q hwt_v
            _ = q * wt s := Nat.mul_comm _ _
        rw [total_cons, total_cons, Nat.mul_add, Nat.mul_add, hspine_diff, hrest_eq]
        rw [← hC1v, ← hdiv_mod, Nat.mul_add]
        omega
  -- Instantiate `hreduce_list` on `allWordVerts L`!
  rcases hreduce_list (allWordVerts L) (allWordVerts_nodup L) hall_word with
    ⟨C', hr, hres, _, hp0, hpD, hinv⟩
  -- Bound `2 * r < 2 ^ hParam L`
  have hr_le3 : BipartiteBalance.total (allWordVerts L) C' ≤ 3 * (allWordVerts L).length := by
    have h1 : BipartiteBalance.total (allWordVerts L) C' ≤ BipartiteBalance.total (allWordVerts L) (fun _ => 3 * 1) := by
      apply total_le_total; intro v hv
      have hrv := hres v hv
      rcases hall_word v hv with ⟨j, _, _, _, _, rfl⟩
      simp only [redGroupSize] at hrv
      split at hrv <;> omega
    rw [total_scale_left, total_const_one] at h1
    exact h1
  have hr_bound : 2 * BipartiteBalance.total (allWordVerts L) C' < 2 ^ hParam L := by
    have hlen := allWordVerts_length_le hL
    have hsb := size_bound_one hL
    have h1 : 2 * BipartiteBalance.total (allWordVerts L) C' ≤ 6 * (DParam L * (mParam L) ^ (mParam L + 1)) := by omega
    rw [← Nat.mul_assoc] at h1
    omega
  -- Helper: `mass (JGraph L hL) C = total (allSpineVerts L) C + total (allWordVerts L) C`
  have hmass_split : mass (JGraph L hL) C =
      BipartiteBalance.total (allSpineVerts L) C + BipartiteBalance.total (allWordVerts L) C :=
    total_append (allSpineVerts L) (allWordVerts L) C
  -- Helper: sum over `allSpineVerts L` equals sum over `finList (DParam L + 1)`
  have hspine_fin : ∀ (f : JVert L → Nat),
      BipartiteBalance.total (allSpineVerts L) f =
      BipartiteBalance.total (finList (DParam L + 1)) (fun i => f (JVert.spine i.val (by omega))) := fun f =>
    total_map (finList (DParam L + 1)) (fun i => JVert.spine i.val (by omega)) f
  -- Helper: splitting `finList (D + 1)` at cut `c` (`0 < c < D`)
  have hfin_split : ∀ (c : Nat) (hc : c < DParam L) (f : Nat → Nat),
      BipartiteBalance.total (finList (DParam L + 1)) (fun i => f i.val) =
      BipartiteBalance.total (finList (c + 1)) (fun i => f i.val) +
      BipartiteBalance.total (finList (DParam L - c)) (fun i => f (c + 1 + i.val)) := by
    intro c hc f
    have aux : ∀ (n m : Nat),
        BipartiteBalance.total (finList (n + m)) (fun i => f i.val) =
        BipartiteBalance.total (finList n) (fun i => f i.val) +
        BipartiteBalance.total (finList m) (fun i => f (n + i.val)) := by
      intro n m
      induction m with
      | zero => simp [finList]
      | succ k ih =>
        have hstep : BipartiteBalance.total (finList ((n + k) + 1)) (fun i => f i.val) =
            BipartiteBalance.total (finList (n + k)) (fun i => f i.val) + f (n + k) := by
          simp [finList, total_append, total_map]
        have hstepR : BipartiteBalance.total (finList (k + 1)) (fun i => f (n + i.val)) =
            BipartiteBalance.total (finList k) (fun i => f (n + i.val)) + f (n + k) := by
          simp [finList, total_append, total_map]
        rw [total_finList_cast (by omega : n + (k + 1) = (n + k) + 1), hstep, ih, hstepR, Nat.add_assoc]
    rw [total_finList_cast (by omega : DParam L + 1 = (c + 1) + (DParam L - c)), aux (c + 1) (DParam L - c)]
  refine ⟨C', hr, hres, hp0, hpD, hr_bound, ?_, ?_, ?_⟩
  · -- (1) Cut inequality for any `0 < c < D`
    intro c hc0 hcD
    let wt : JVert L → Nat := fun s =>
      if s.rank ≤ c then 2 ^ s.rank else 2 ^ (DParam L - s.rank)
    have hwt_ok : ∀ v ∈ allWordVerts L, 1 * redGroupSize v ≤ wt (redTarget hL v) := by
      intro v hv
      rcases redTarget_spine_bounds hL (hall_word v hv) with ⟨ks, hks, hks6, hksD, hs_eq⟩
      rw [hs_eq]
      have hrg4 : redGroupSize v ≤ 4 := by
        rcases hall_word v hv with ⟨j, _, _, _, _, rfl⟩
        simp only [redGroupSize]; split <;> omega
      simp only [wt, JVert.rank]
      by_cases hkc : ks ≤ c
      · simp only [hkc, ite_true]
        have h64 : 2 ^ 6 ≤ 2 ^ ks := Nat.pow_le_pow_right (by omega) hks6
        have h6 : 2 ^ 6 = 64 := rfl
        omega
      · simp only [hkc, ite_false]
        have h4 : 2 ^ 2 ≤ 2 ^ (DParam L - ks) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ 2 = 4 := rfl
        omega
    have hinv1 := hinv 1 wt hwt_ok
    rw [Nat.one_mul, Nat.one_mul] at hinv1
    have hC_le : BipartiteBalance.total (allSpineVerts L) C ≤ BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) := by
      apply total_le_total; intro s _
      have hwt1 : 1 ≤ wt s := by simp only [wt]; split <;> exact two_pow_pos _
      calc C s = C s * 1 := (Nat.mul_one _).symm
        _ ≤ C s * wt s := Nat.mul_le_mul_left _ hwt1
    have hC'_eq : BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) =
        pathWeight C' (spineList 0 c (by omega)) +
        BipartiteBalance.total (finList (DParam L - c)) (fun i =>
          C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val))) := by
      rw [hspine_fin]
      have hf := hfin_split c hcD (fun k =>
        if h : k ≤ DParam L then C' (JVert.spine k h) * wt (JVert.spine k h) else 0)
      have hL : BipartiteBalance.total (finList (DParam L + 1)) (fun i => C' (JVert.spine i.val (by omega)) * wt (JVert.spine i.val (by omega))) =
          BipartiteBalance.total (finList (DParam L + 1)) (fun i =>
            if h : i.val ≤ DParam L then C' (JVert.spine i.val h) * wt (JVert.spine i.val h) else 0) := by
        apply total_congr; intro i _; have hi : i.val ≤ DParam L := by omega
        simp only [hi, dite_true]
      rw [hL, hf, pathWeight_spineList]
      congr 1
      · apply total_congr; intro i _
        have hi : i.val ≤ DParam L := by omega
        have hic : i.val ≤ c := by omega
        simp only [hi, dite_true, wt, JVert.rank, hic, ite_true, Nat.zero_add]
      · apply total_congr; intro i _
        have hi : c + 1 + i.val ≤ DParam L := by omega
        have hic : ¬ (c + 1 + i.val ≤ c) := by omega
        simp only [hi, dite_true, wt, JVert.rank, hic, ite_false]
    rw [hC'_eq] at hinv1
    rw [hmass_split]
    omega
  · -- (2) Forward path weight inequality
    let wt : JVert L → Nat := fun s => 2 ^ s.rank
    have hwt_ok : ∀ v ∈ allWordVerts L, 2 * redGroupSize v ≤ wt (redTarget hL v) := by
      intro v hv
      rcases redTarget_spine_bounds hL (hall_word v hv) with ⟨ks, hks, hks6, _, hs_eq⟩
      rw [hs_eq]
      have hrg4 : redGroupSize v ≤ 4 := by
        rcases hall_word v hv with ⟨j, _, _, _, _, rfl⟩
        simp only [redGroupSize]; split <;> omega
      simp only [wt, JVert.rank]
      have h64 : 2 ^ 6 ≤ 2 ^ ks := Nat.pow_le_pow_right (by omega) hks6
      have h6 : 2 ^ 6 = 64 := rfl
      omega
    have hinv2 := hinv 2 wt hwt_ok
    -- On `allSpineVerts L`, `C p0 * 1 + ∑_{j≥1} C p_j * 2^j ≥ C p0 + 2 * (∑_{all spine} C - C p0)`
    -- i.e. `C p0 + 2 * ∑_{all spine} C ≤ ∑_{all spine} C * 2^rank + 2 * C p0`!
    have hsp_lb : C (p0 L) + 2 * BipartiteBalance.total (allSpineVerts L) C ≤
        BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) + 2 * C (p0 L) := by
      have h1 : BipartiteBalance.total (allSpineVerts L) (fun s => 2 * C s) ≤
          BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s + (if s = p0 L then C (p0 L) else 0)) := by
        apply total_le_total; intro s _
        by_cases hs : s = p0 L
        · subst hs; simp only [ite_true, wt, p0, JVert.rank, Nat.pow_zero, Nat.mul_one]; omega
        · simp only [hs, ite_false, Nat.add_zero, wt]
          have hr1 : 1 ≤ s.rank := by
            cases s with
            | spine j hj =>
              by_cases hj0 : j = 0
              · subst hj0; exact absurd rfl hs
              · simp only [JVert.rank]; omega
            | word j hj7 _ _ _ => simp only [JVert.rank]; omega
          have h2 : 2 ≤ 2 ^ s.rank := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hr1; simpa using this
          calc 2 * C s = C s * 2 := Nat.mul_comm _ _
            _ ≤ C s * 2 ^ s.rank := Nat.mul_le_mul_left _ h2
      rw [total_scale_left, total_add_fn, total_ite_eq (allSpineVerts_nodup L) (by
        unfold allSpineVerts; rw [List.mem_map]; exact ⟨⟨0, by omega⟩, mem_finList _, rfl⟩)] at h1
      omega
    have hpw_eq : BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) =
        pathWeight C' (spineList 0 (DParam L) (by omega)) := by
      rw [hspine_fin, pathWeight_spineList]
      apply total_congr; intro i _
      simp only [wt, JVert.rank, Nat.zero_add]
    rw [hpw_eq] at hinv2
    rw [hmass_split, Nat.mul_add, hp0]
    omega
  · -- (3) Reverse path weight inequality
    let wt : JVert L → Nat := fun s => 2 ^ (DParam L - s.rank)
    have hwt_ok : ∀ v ∈ allWordVerts L, 2 * redGroupSize v ≤ wt (redTarget hL v) := by
      intro v hv
      rcases hall_word v hv with ⟨j, hj7, hjD, w, hlen, rfl⟩
      by_cases hj8 : j = 8
      · subst hj8
        have hrt : redTarget hL (JVert.word 8 hj7 hjD w hlen) = JVert.spine 6 (by omega) := rfl
        have hrg : redGroupSize (JVert.word 8 hj7 hjD w hlen) = 4 := rfl
        rw [hrt, hrg]
        simp only [wt, JVert.rank]
        have h64 : 2 ^ 6 ≤ 2 ^ (DParam L - 6) := Nat.pow_le_pow_right (by omega) (by omega)
        have h6 : 2 ^ 6 = 64 := rfl
        omega
      · have hrt : redTarget hL (JVert.word j hj7 hjD w hlen) = JVert.spine (j - 1) (by omega) := by
          simp [redTarget, hj8]
        have hrg : redGroupSize (JVert.word j hj7 hjD w hlen) = 2 := by
          simp [redGroupSize, hj8]
        rw [hrt, hrg]
        simp only [wt, JVert.rank]
        have h4 : 2 ^ 2 ≤ 2 ^ (DParam L - (j - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ 2 = 4 := rfl
        omega
    have hinv3 := hinv 2 wt hwt_ok
    have hsp_lb : C (pD L) + 2 * BipartiteBalance.total (allSpineVerts L) C ≤
        BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) + 2 * C (pD L) := by
      have h1 : BipartiteBalance.total (allSpineVerts L) (fun s => 2 * C s) ≤
          BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s + (if s = pD L then C (pD L) else 0)) := by
        apply total_le_total; intro s hs_mem
        by_cases hs : s = pD L
        · subst hs; simp only [ite_true, wt, pD, JVert.rank, Nat.sub_self, Nat.pow_zero, Nat.mul_one]; omega
        · simp only [hs, ite_false, Nat.add_zero, wt]
          have hr_lt : s.rank < DParam L := by
            unfold allSpineVerts at hs_mem; rw [List.mem_map] at hs_mem
            rcases hs_mem with ⟨j, _, rfl⟩
            simp only [JVert.rank]
            by_cases hjeq : j.val = DParam L
            · exfalso; apply hs; unfold pD; exact JVert.spine_eq_cast hjeq
            · have := j.isLt; omega
          have h2 : 2 ≤ 2 ^ (DParam L - s.rank) := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ DParam L - s.rank)
            simpa using this
          calc 2 * C s = C s * 2 := Nat.mul_comm _ _
            _ ≤ C s * 2 ^ (DParam L - s.rank) := Nat.mul_le_mul_left _ h2
      rw [total_scale_left, total_add_fn, total_ite_eq (allSpineVerts_nodup L) (by
        unfold allSpineVerts; rw [List.mem_map]; exact ⟨⟨DParam L, by omega⟩, mem_finList _, rfl⟩)] at h1
      omega
    have hpw_eq : BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) =
        pathWeight C' (spineList 0 (DParam L) (by omega)).reverse := by
      rw [hspine_fin, pathWeight_spineList_reverse]
      apply total_congr; intro i _
      simp only [wt, JVert.rank, Nat.zero_add]
    rw [hpw_eq] at hinv3
    rw [hmass_split, Nat.mul_add, hpD]
    omega

/-! ## 5. All Target Cases and Exact Factor Price `π(J(L)) = 2^D` -/

/-- Unified internal target solver: if `C'` satisfies the cut inequality at `c` (`0 < c < D`)
    with `mass C = F` and `2 * r < 2^h`, and `2^(c + e) + 2^(D - c + e) ≤ F - r`, then `C'` can deliver
    at least `2^e` pebbles to `p_c`! -/
theorem reach_spine_hub {L : Nat} (hL : 4 ≤ L) {C' : Board (JVert L)} {c e r : Nat}
    (hc0 : 0 < c) (hcD : c < DParam L)
    (hcut : FParam L ≤ pathWeight C' (spineList 0 c (by omega)) +
            BipartiteBalance.total (finList (DParam L - c)) (fun i =>
              C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val))) + r)
    (hgap : 2 ^ (c + e) + 2 ^ (DParam L - c + e) ≤ FParam L - r) :
    ∃ D', Reach (JGraph L hL) C' D' ∧ 2 ^ e ≤ D' (JVert.spine c (by omega)) := by
  let U := pathWeight C' (spineList 0 c (by omega))
  let V := BipartiteBalance.total (finList (DParam L - c)) (fun i =>
    C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val)))
  by_cases hU : 2 ^ (c + e) ≤ U
  · -- Push from `p_0` up to `p_c`
    have hsp : spineList (L := L) 0 c (by omega) = p0 L :: (spineList (L := L) 0 c (by omega)).tail := by
      cases c with | zero => omega | succ _ => rfl
    rcases path_push (spineList (L := L) 0 c (by omega)).tail (p0 L) C'
        (by rw [← hsp]; exact spineList_nodup 0 c (by omega))
        (by rw [← hsp]; exact spineList_adjChain hL 0 c (by omega)) with ⟨D', hr, _, hdel⟩
    have hlen : (spineList (L := L) 0 c (by omega)).tail.length = c := by
      have h := spineList_length (L := L) 0 c (by omega)
      rw [hsp, List.length_cons] at h; omega
    have hlast : (p0 L :: (spineList (L := L) 0 c (by omega)).tail).getLast (by simp) = JVert.spine c (by omega) := by
      calc (p0 L :: (spineList (L := L) 0 c (by omega)).tail).getLast (by simp)
          = (spineList (L := L) 0 c (by omega)).getLast (by cases c <;> simp [spineList]) :=
              getLast_eq_of_eq hsp.symm _ _
        _ = JVert.spine (0 + c) (by omega) := spineList_last 0 c (by omega)
        _ = JVert.spine c (by omega) := JVert.spine_eq_cast (Nat.zero_add c)
    rw [hlen, hlast, ← hsp] at hdel
    have hpos : 0 < 2 ^ c := two_pow_pos c
    have hdiv : 2 ^ e ≤ U / 2 ^ c := by
      rw [Nat.le_div_iff_mul_le hpos, ← Nat.pow_add, Nat.add_comm e c]; exact hU
    exact ⟨D', hr, Nat.le_trans hdiv hdel⟩
  · -- Then `2 ^ (D - c + e) ≤ V`, so push from `p_D` down to `p_c`!
    have hV : 2 ^ (DParam L - c + e) ≤ V := by omega
    let revL := (spineList (L := L) c (DParam L - c) (by omega)).reverse
    have hrev_ne : revL ≠ [] := by
      intro h; have hl := congrArg List.length h
      rw [List.length_reverse, spineList_length] at hl; simp at hl
    cases hrev_eq : revL with
    | nil => exact absurd hrev_eq hrev_ne
    | cons hd tl =>
      have hnd : (hd :: tl).Nodup := by
        rw [← hrev_eq]; exact nodup_reverse_of_nodup (spineList_nodup c (DParam L - c) (by omega))
      have hch : AdjChain (JGraph L hL) (hd :: tl) := by
        rw [← hrev_eq]; exact adjChain_reverse (spineList_adjChain hL c (DParam L - c) (by omega))
      rcases path_push tl hd C' hnd hch with ⟨D', hr, _, hdel⟩
      have hlen : tl.length = DParam L - c := by
        have h := congrArg List.length hrev_eq
        simp only [revL, List.length_reverse, spineList_length, List.length_cons] at h; omega
      have hlast : (hd :: tl).getLast (by simp) = JVert.spine c (by omega) := by
        have h := List.getLast_reverse (l := spineList (L := L) c (DParam L - c) (by omega)) hrev_ne
        calc (hd :: tl).getLast (by simp)
            = revL.getLast hrev_ne := getLast_eq_of_eq hrev_eq.symm _ _
          _ = (spineList (L := L) c (DParam L - c) (by omega)).head _ := h
          _ = JVert.spine c (by omega) := spineList_head c (DParam L - c) (by omega)
      rw [hlen, hlast, ← hrev_eq] at hdel
      have hV_le_pw : V ≤ pathWeight C' revL := by
        simp only [revL, pathWeight_spineList_reverse]
        have hle : BipartiteBalance.total (finList (DParam L - c)) (fun i =>
              C' (JVert.spine (c + (i.val + 1)) (by omega)) * 2 ^ (DParam L - c - (i.val + 1))) ≤
            BipartiteBalance.total (finList (DParam L - c + 1)) (fun j =>
              C' (JVert.spine (c + j.val) (by omega)) * 2 ^ (DParam L - c - j.val)) := by
          rw [total_finList_head_split (DParam L - c)]
          exact Nat.le_add_left _ _
        have hVeq : V = BipartiteBalance.total (finList (DParam L - c)) (fun i =>
            C' (JVert.spine (c + (i.val + 1)) (by omega)) * 2 ^ (DParam L - c - (i.val + 1))) := by
          apply total_congr; intro i _
          have h2 : DParam L - (c + 1 + i.val) = DParam L - c - (i.val + 1) := by omega
          rw [h2]; congr 2; exact JVert.spine_eq_cast (by omega)
        rw [hVeq]; exact hle
      have hpos : 0 < 2 ^ (DParam L - c) := two_pow_pos _
      have hdiv : 2 ^ e ≤ pathWeight C' revL / 2 ^ (DParam L - c) := by
        rw [Nat.le_div_iff_mul_le hpos, ← Nat.pow_add, Nat.add_comm e (DParam L - c)]
        exact Nat.le_trans hV hV_le_pw
      exact ⟨D', hr, Nat.le_trans hdiv hdel⟩

/-- Dominant-rank lemma for forward endpoint: if `f : Fin h → Nat` vanishes for `j < 7`, then there exists
    `j₀` with `7 ≤ j₀ < h` such that `64 * (∑_{j < h} f j) ≤ 2 ^ j₀ * f j₀`! -/
theorem dominant_rank_exists {h : Nat} (hh : 8 ≤ h) (f : Nat → Nat)
    (hlow : ∀ j, j < 7 → f j = 0) :
    ∃ j₀, 7 ≤ j₀ ∧ j₀ < h ∧
      64 * BipartiteBalance.total (finList h) (fun i => f i.val) ≤ 2 ^ j₀ * f j₀ := by
  -- Find `j₀ ∈ [7, h - 1]` maximizing `g j = 2 ^ j * f j`
  have hmax : ∀ (n : Nat), 8 ≤ n →
      ∃ j₀, 7 ≤ j₀ ∧ j₀ < n ∧ ∀ j, j < n → 2 ^ j * f j ≤ 2 ^ j₀ * f j₀ := by
    intro n
    induction n with
    | zero => intro h8; omega
    | succ k ih =>
      intro hk
      by_cases hk8 : k = 7
      · subst hk8
        refine ⟨7, Nat.le_refl 7, by omega, ?_⟩
        intro j hj
        by_cases hj7 : j < 7
        · rw [hlow j hj7, Nat.mul_zero]; exact Nat.zero_le _
        · have : j = 7 := by omega
          subst this; exact Nat.le_refl _
      · rcases ih (by omega) with ⟨j₁, hj7, hjk, hmax1⟩
        by_cases hcmp : 2 ^ j₁ * f j₁ ≤ 2 ^ k * f k
        · refine ⟨k, by omega, by omega, ?_⟩
          intro j hj
          by_cases hjk' : j < k
          · exact Nat.le_trans (hmax1 j hjk') hcmp
          · have : j = k := by omega
            subst this; exact Nat.le_refl _
        · refine ⟨j₁, hj7, by omega, ?_⟩
          intro j hj
          by_cases hjk' : j < k
          · exact hmax1 j hjk'
          · have : j = k := by omega
            subst this; omega
  rcases hmax h hh with ⟨j₀, hj7, hjh, hmax_all⟩
  refine ⟨j₀, hj7, hjh, ?_⟩
  let M := 2 ^ j₀ * f j₀
  -- Multiply `∑ f j` by `2 ^ h`: each term `j ≥ 7` has `2^h * f j = 2^(h - j) * (2^j * f j) ≤ 2^(h - j) * M`
  -- and `∑_{j=7}^{h-1} 2^(h - j) ≤ 2^(h - 6)`, so `2^h * ∑ f j ≤ 2^(h - 6) * M`, cancel `2^(h - 6)`!
  have hsum_pow : BipartiteBalance.total (finList h) (fun i => if 7 ≤ i.val then 2 ^ (h - i.val) else 0) ≤ 2 ^ (h - 6) := by
    -- By induction on `n ≤ h`: `∑_{7 ≤ j < n} 2^(h - j) ≤ 2^(h - 6) - 2^(h + 1 - n)`
    have haux : ∀ n, 7 ≤ n → n ≤ h →
        BipartiteBalance.total (finList n) (fun i => if 7 ≤ i.val then 2 ^ (h - i.val) else 0) + 2 ^ (h + 1 - n) ≤
        2 ^ (h - 6) := by
      intro n
      induction n with
      | zero => intro h7; omega
      | succ k ih =>
        intro hk7 hkh
        by_cases hk : k = 6
        · subst hk
          have h0 : BipartiteBalance.total (finList 7) (fun i => if 7 ≤ i.val then 2 ^ (h - i.val) else 0) = 0 := by
            apply total_eq_zero_of_all_zero; intro i _
            have : ¬ (7 ≤ i.val) := by have := i.isLt; omega
            simp [this]
          rw [h0, Nat.zero_add]
          have : h + 1 - 7 = h - 6 := by omega
          rw [this]; exact Nat.le_refl _
        · simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero,
                     Fin.val_castSucc, Fin.val_last]
          have hk_ge7 : 7 ≤ k := by omega
          simp only [hk_ge7, ite_true]
          have hprev := ih hk_ge7 (by omega)
          have hpow : 2 ^ (h - k) + 2 ^ (h + 1 - (k + 1)) = 2 ^ (h + 1 - k) := by
            have h1 : h + 1 - (k + 1) = h - k := by omega
            have h2 : h + 1 - k = (h - k) + 1 := by omega
            rw [h1, h2, Nat.pow_succ]; omega
          omega
    have hsum_le := haux h (by omega) (Nat.le_refl h)
    exact Nat.le_trans (Nat.le_add_right _ _) hsum_le
  have hmul_sum : 2 ^ h * BipartiteBalance.total (finList h) (fun i => f i.val) ≤ 2 ^ (h - 6) * M := by
    rw [← total_scale_left]
    have h1 : BipartiteBalance.total (finList h) (fun i => 2 ^ h * f i.val) ≤
              BipartiteBalance.total (finList h) (fun i => (if 7 ≤ i.val then 2 ^ (h - i.val) else 0) * M) := by
      apply total_le_total; intro i _
      by_cases hi7 : 7 ≤ i.val
      · simp only [hi7, ite_true]
        have hsplit : 2 ^ h = 2 ^ (h - i.val) * 2 ^ i.val := by
          rw [← Nat.pow_add]; congr 1; have := i.isLt; omega
        rw [hsplit, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hmax_all i.val i.isLt)
      · simp only [hi7, ite_false, Nat.zero_mul]
        rw [hlow i.val (by omega), Nat.mul_zero]; exact Nat.le_refl 0
    rw [total_scale_right] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right M hsum_pow)
  have h2h : 2 ^ h = 2 ^ (h - 6) * 64 := by
    have h6 : 64 = 2 ^ 6 := rfl
    rw [h6, ← Nat.pow_add]; congr 1; omega
  rw [h2h, Nat.mul_assoc] at hmul_sum
  exact Nat.le_of_mul_le_mul_left hmul_sum (two_pow_pos (h - 6))

/-- Main Factor Upper Bound: every configuration of exact mass `F = 2^D` on `J(L)`
    solves every target `t : JVert L`! -/
theorem factor_upper_exact {L : Nat} (hL : 4 ≤ L) (C : Board (JVert L)) (t : JVert L)
    (hmass : mass (JGraph L hL) C = FParam L) : Solves (JGraph L hL) C t := by
  have hD := DParam_ge hL; have hh := hParam_ge hL; have hm := mParam_ge_eight hL
  rcases initial_word_reduction hL C with ⟨C', hr, hres, _, _, hr_lt, hcut, hfwd, hrev⟩
  let r := BipartiteBalance.total (allWordVerts L) C'
  have hr_2h : 2 * r < 2 ^ hParam L := hr_lt
  -- Note: it suffices to show `Solves (JGraph L hL) C' t`, since `hr : Reach C C'`!
  suffices hsolve' : Solves (JGraph L hL) C' t by
    rcases hsolve' with ⟨C_fin, hr_fin, ht_fin⟩
    exact ⟨C_fin, hr.trans hr_fin, ht_fin⟩
  -- Helper: `2 ^ hParam L ≤ FParam L / 8` (in fact `2^h * 8 ≤ 2^D` since `D ≥ 11h`)
  have hF_big : 2 ^ (DParam L - 1) + 2 ^ (DParam L - 4) + r ≤ FParam L := by
    have hpow1 : FParam L = 2 * 2 ^ (DParam L - 1) := two_pow_pred_double (by omega)
    have hpow4 : 2 ^ (DParam L - 1) = 8 * 2 ^ (DParam L - 4) := by
      have heq : DParam L - 1 = (DParam L - 4) + 3 := by omega
      rw [heq, Nat.pow_add, Nat.mul_comm]
    have hhr : 2 ^ hParam L ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  cases t with
  | word j hj7 hjD w hlen =>
    -- Internal word target `[j, w]`!
    by_cases hj8 : j = 8
    · -- Rank-8 word `[8, a]`: deliver `4 = 2^2` pebbles to `p_6`, then `p_6 -> [7, a] -> [8, a]`!
      subst hj8
      have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
      cases hwl : w.letters with
      | nil => exact absurd hwl w.ne_nil
      | cons a rest =>
        cases rest with
        | cons _ _ => simp [hwl] at hlen1
        | nil =>
          have hweq : w = singleWord a := Word.ext hwl
          subst hweq
          have hgap8 : 2 ^ (6 + 2) + 2 ^ (DParam L - 6 + 2) ≤ FParam L - r := by
            have h1 : 2 ^ (6 + 2) ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (DParam L - 6 + 2) = 2 ^ (DParam L - 4) := by congr 1; omega
            have h3 : 2 ^ (DParam L - 4) ≤ 2 ^ (DParam L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rcases reach_spine_hub hL (c := 6) (e := 2) (by omega) (by omega)
              (hmass ▸ hcut 6 (by omega) (by omega)) hgap8 with ⟨D₁, hr1, hp6⟩
          -- Push 4 pebbles from `p_6` along `[p_6, [7, a], [8, a]]`!
          let v6 : JVert L := JVert.spine 6 (by omega)
          let v7 : JVert L := word7 hL a
          let v8 : JVert L := JVert.word 8 hj7 hjD (singleWord a) hlen
          have hadj1 : (JGraph L hL).adj v6 v7 :=
            Or.inl (JUp.spine_to_word 7 (Nat.le_refl 7) (by omega) (by omega) (singleWord a) (singleWord_len_le a _))
          have hadj2 : (JGraph L hL).adj v7 v8 :=
            Or.inl (JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a) (singleWord_len_le a _) hlen)
          have hne67 : v6 ≠ v7 := by intro h; simp only [v6, v7, word7] at h; cases h
          have hne68 : v6 ≠ v8 := by intro h; simp only [v6, v8] at h; cases h
          have hne78 : v7 ≠ v8 := by
            intro h; have hr := congrArg JVert.rank h; simp [v7, v8, word7, JVert.rank] at hr
          have hnd : ([v6, v7, v8]).Nodup := by simp [hne67, hne68, hne78]
          have hch : AdjChain (JGraph L hL) [v6, v7, v8] := ⟨hadj1, hadj2, trivial⟩
          rcases path_push [v7, v8] v6 D₁ hnd hch with ⟨D₂, hr2, _, hdel⟩
          simp only [List.length_cons, List.length_nil, pathWeight] at hdel
          have hgetLast : ([v6, v7, v8]).getLast (by simp) = v8 := rfl
          rw [hgetLast] at hdel
          have hp6' : 4 ≤ D₁ v6 := hp6
          have hwin : 1 ≤ D₂ v8 := by omega
          exact ⟨D₂, hr1.trans hr2, hwin⟩
    · -- Word target `[j, w]` with `j ≠ 8`: deliver `2 = 2^1` pebbles to `p_{j-1}`, then 1 step!
      have hc0 : 0 < j - 1 := by omega
      have hcD : j - 1 < DParam L := by omega
      have hgap : 2 ^ ((j - 1) + 1) + 2 ^ (DParam L - (j - 1) + 1) ≤ FParam L - r := by
        -- Note `6 ≤ j - 1 ≤ D - 2`, so `j ≤ D - 1` and `D - j + 2 ≤ D - 5`!
        have h1 : 2 ^ ((j - 1) + 1) ≤ 2 ^ (DParam L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (DParam L - (j - 1) + 1) ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rcases reach_spine_hub hL (c := j - 1) (e := 1) hc0 hcD
          (hmass ▸ hcut (j - 1) hc0 hcD) hgap with ⟨D₁, hr1, hpc⟩
      let pc : JVert L := JVert.spine (j - 1) (by omega)
      let vw : JVert L := JVert.word j hj7 hjD w hlen
      have hadj : (JGraph L hL).adj pc vw := Or.inl (JUp.spine_to_word j hj7 hjD hj8 w hlen)
      have hne : pc ≠ vw := by intro h; simp only [pc, vw] at h; cases h
      rcases path_push [vw] pc D₁ (by simp [hne]) ⟨hadj, trivial⟩ with ⟨D₂, hr2, _, hdel⟩
      simp only [List.length_singleton, pathWeight] at hdel
      have hgetLast : ([pc, vw]).getLast (by simp) = vw := rfl
      rw [hgetLast] at hdel
      have hpc' : 2 ≤ D₁ pc := hpc
      have hwin : 1 ≤ D₂ vw := by omega
      exact ⟨D₂, hr1.trans hr2, hwin⟩
  | spine c hc =>
    by_cases hc0 : c = 0
    · -- Reverse endpoint target `p_0`!
      subst hc0
      -- First try direct path pushing from `p_D` down to `p_0`
      let revFull := (spineList (L := L) 0 (DParam L) (by omega)).reverse
      by_cases hdir : FParam L ≤ pathWeight C' revFull
      · have hne : revFull ≠ [] := by
          intro h; have hl := congrArg List.length h
          rw [List.length_reverse, spineList_length] at hl; simp at hl
        cases hreq : revFull with
        | nil => exact absurd hreq hne
        | cons hd tl =>
          have hnd : (hd :: tl).Nodup := by
            rw [← hreq]; exact nodup_reverse_of_nodup (spineList_nodup 0 (DParam L) (by omega))
          have hch : AdjChain (JGraph L hL) (hd :: tl) := by
            rw [← hreq]; exact adjChain_reverse (spineList_adjChain hL 0 (DParam L) (by omega))
          rcases path_push tl hd C' hnd hch with ⟨D', hr', _, hdel⟩
          have hlen : tl.length = DParam L := by
            have h := congrArg List.length hreq
            simp only [revFull, List.length_reverse, spineList_length, List.length_cons] at h; omega
          have hlast : (hd :: tl).getLast (by simp) = p0 L := by
            have h := List.getLast_reverse (l := spineList (L := L) 0 (DParam L) (by omega)) hne
            calc (hd :: tl).getLast (by simp)
                = revFull.getLast hne := getLast_eq_of_eq hreq.symm _ _
              _ = (spineList (L := L) 0 (DParam L) (by omega)).head _ := h
              _ = p0 L := spineList_head 0 (DParam L) (by omega)
          rw [hlen, hlast, ← hreq] at hdel
          have hpos : 0 < FParam L := two_pow_pos _
          have hdiv : 1 ≤ pathWeight C' revFull / FParam L := by
            rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hdir
          exact ⟨D', hr', Nat.le_trans hdiv hdel⟩
      · -- Endpoint dichotomy `(3)`: `F < C' pD + 2 * r` and `0 < r`!
        have hCpD : FParam L < C' (pD L) + 2 * r := by
          have hdir' : ¬ FParam L ≤ pathWeight C' (spineList (L := L) 0 (DParam L) (by omega)).reverse := hdir
          rw [hmass] at hrev; omega
        -- Check whether ANY occupied word vertex `v` has reversed rank `D - v.rank ≥ h`
        by_cases hhigh : ∃ v ∈ allWordVerts L, 1 ≤ C' v ∧ hParam L ≤ DParam L - v.rank
        · rcases hhigh with ⟨v, hv_mem, hv_occ, hv_rank⟩
          have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
            unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
            rcases hv_mem with ⟨j, _, hm⟩; split at hm
            · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
              exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
            · cases hm
          rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
          -- Use `hub_delivery` with `o = pD`, `z = v`, `b = p0`, `f = D - j`, `toks = [(v, D - j)]`!
          have hf_le : DParam L - j ≤ DParam L := Nat.sub_le _ _
          have h1 := reverse_jUpPath hL (jUpPath_to_pD (JVert.word j hj7 hjD w hlen))
          rcases h1 with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last⟩
          have h2 := reverse_jUpPath hL (jUpPath_from_p0 hL (JVert.word j hj7 hjD w hlen))
          rcases h2 with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last⟩
          have hoz_len' : oz_rest.length = DParam L - j := hoz_len
          have hzb_len' : zb_rest.length = DParam L - (DParam L - j) := by
            simp only [JVert.rank, p0] at hzb_len; omega
          have hlast_idx : (pD L :: oz_rest)[DParam L - j]'(by simp [hoz_len']) = JVert.word j hj7 hjD w hlen := by
            have heq : (pD L :: oz_rest)[oz_rest.length]'(by simp) = (pD L :: oz_rest).getLast (by simp) := by
              rw [List.getLast_eq_getElem]; simp
            calc (pD L :: oz_rest)[DParam L - j]'(by simp [hoz_len'])
                = (pD L :: oz_rest)[oz_rest.length]'(by simp) := by congr 1; exact hoz_len'.symm
              _ = JVert.word j hj7 hjD w hlen := heq.trans hoz_last
          apply hub_delivery (o := pD L) (z := JVert.word j hj7 hjD w hlen) (b := p0 L)
            (D := DParam L) (f := DParam L - j) hf_le
            hoz_nd hoz_ch hoz_len' hoz_last hzb_nd hzb_ch hzb_len' hzb_last
            [(JVert.word j hj7 hjD w hlen, DParam L - j)]
          · simp only [List.length_singleton]; exact two_pow_pos _
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp; intro h; cases h
          · intro x; simp only [tokenBoard, boardAdd, unitBoard]
            by_cases hx : x = JVert.word j hj7 hjD w hlen
            · subst hx; simp only [ite_true, Nat.add_zero]; exact hv_occ
            · simp [hx]
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp
            refine ⟨by omega, Nat.le_refl _, oz_rest, hoz_nd, hoz_ch, hoz_len', hoz_last,
                    by simp [hoz_len'], hlast_idx⟩
          · simp only [total_cons, total_nil, Nat.add_zero]
            have hpow_ge : 2 ^ hParam L ≤ 2 ^ (DParam L - j) :=
              Nat.pow_le_pow_right (by omega) hv_rank
            unfold FParam at hCpD
            omega
        · -- Every residual word pebble has `D - j < h`, so `j > D - h > 8`: use hub `z = p_h`!
          let zh : JVert L := JVert.spine (hParam L) (by omega)
          have hzh_p0 := reverse_jUpPath hL (jUpPath_spine (L := L) (a := 0) (b := hParam L) (Nat.zero_le _) (by omega))
          rcases hzh_p0 with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last⟩
          have hpD_zh := reverse_jUpPath hL (jUpPath_spine (L := L) (a := hParam L) (b := DParam L) (by omega) (Nat.le_refl _))
          rcases hpD_zh with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last⟩
          -- Build token list containing `C' v` copies of `(v, D - v.rank)` for every `v ∈ allWordVerts L`!
          let toks : List (JVert L × Nat) :=
            (allWordVerts L).flatMap (fun v => List.replicate (C' v) (v, DParam L - v.rank))
          have htoks_len : toks.length = r := by
            rw [← total_const_one]
            simp only [toks, total_flatMap]
            apply total_congr; intro v _
            rw [total_const_one, List.length_replicate]
          have htoks_sub : boardLe (tokenBoard toks) C' := by
            -- Prove for any Nodup list `ws` of vertices, `tokenBoard (ws.flatMap (fun v => replicate (C' v) (v, _))) x ≤ C' x`
            have haux : ∀ (ws : List (JVert L)) (x : JVert L), ws.Nodup →
                tokenBoard (ws.flatMap (fun v => List.replicate (C' v) (v, DParam L - v.rank))) x =
                if x ∈ ws then C' x else 0 := by
              intro ws x hnd
              have htb_app : ∀ (l₁ l₂ : List (JVert L × Nat)),
                  tokenBoard (l₁ ++ l₂) x = tokenBoard l₁ x + tokenBoard l₂ x := by
                intro l₁ l₂; induction l₁ with
                | nil => simp [tokenBoard]
                | cons p t ih => simp only [List.cons_append, tokenBoard, boardAdd, ih, Nat.add_assoc]
              have htb_rep : ∀ (n : Nat) (v : JVert L) (d : Nat),
                  tokenBoard (List.replicate n (v, d)) x = if x = v then n else 0 := by
                intro n v d; induction n with
                | zero => simp [tokenBoard]
                | succ k ih =>
                  simp only [List.replicate_succ, tokenBoard, boardAdd, unitBoard, ih]
                  by_cases hxv : x = v <;> simp [hxv] <;> omega
              induction ws with
              | nil => simp [tokenBoard]
              | cons v rest ih =>
                rw [List.nodup_cons] at hnd
                rw [List.flatMap_cons, htb_app, htb_rep, ih hnd.2]
                by_cases hxv : x = v
                · subst hxv; simp [hnd.1]
                · simp [hxv]
            intro x
            rw [haux (allWordVerts L) x (allWordVerts_nodup L)]
            split <;> omega
          have htoks_wsum : 2 * r ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) := by
            have h2each : ∀ p ∈ toks, 2 ≤ 2 ^ p.2 := by
              intro p hp
              simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
              rcases hp with ⟨v, hv_mem, _, rfl⟩
              have hv_lt : v.rank ≤ DParam L - 1 := by
                unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
                rcases hv_mem with ⟨j, _, hm⟩; split at hm
                · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨_, _, _, rfl⟩
                  simp only [JVert.rank]; have := j.isLt; omega
                · cases hm
              have h1 : 1 ≤ DParam L - v.rank := by omega
              have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) h1
              simpa using hpow
            have hle : BipartiteBalance.total toks (fun _ => 2 * 1) ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) :=
              total_le_total toks _ _ (fun p hp => h2each p hp)
            rw [total_scale_left, total_const_one, htoks_len] at hle
            exact hle
          apply hub_delivery (o := pD L) (z := zh) (b := p0 L)
            (D := DParam L) (f := DParam L - hParam L) (Nat.sub_le _ _)
            hoz_nd hoz_ch hoz_len hoz_last hzb_nd hzb_ch (by simp only [JVert.rank] at hzb_len ⊢; omega) hzb_last
            toks
          · rw [htoks_len]
            have hsub : DParam L - (DParam L - hParam L) = hParam L := by omega
            rw [hsub]; omega
          · intro p hp
            simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
            rcases hp with ⟨v, hv_mem, _, rfl⟩
            unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
            rcases hv_mem with ⟨j, _, hm⟩; split at hm
            · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨_, _, _, rfl⟩; intro h; cases h
            · cases hm
          · exact htoks_sub
          · intro p hp
            simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
            rcases hp with ⟨v, hv_mem, hne0, rfl⟩
            have hlow_rev : DParam L - v.rank < hParam L := by
              apply Classical.byContradiction; intro hge
              exact hhigh ⟨v, hv_mem, by omega, by omega⟩
            have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
              unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
              rcases hv_mem with ⟨j, _, hm⟩; split at hm
              · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
                exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
              · cases hm
            rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
            have hj_gt : hParam L < j - 1 := by simp only [JVert.rank] at hlow_rev; omega
            have hj8 : j ≠ 8 := by omega
            -- Increasing path `zh -> ... -> p_{j-1} -> [j, w] -> ... -> p_D`, then reverse!
            have hp1 : JUpPath L zh (JVert.word j hj7 hjD w hlen) :=
              (jUpPath_spine (L := L) (a := hParam L) (b := j - 1) (by omega) (by omega)).trans
                (JUpPath.step (JUp.spine_to_word j hj7 hjD hj8 w hlen) (JUpPath.refl _))
            have hp2 : JUpPath L (JVert.word j hj7 hjD w hlen) (pD L) := jUpPath_to_pD _
            rcases concat_jUpPaths hL hp1 hp2 with ⟨fwd_rest, hnd_f, hch_f, hlen_f, hlast_f, hr_f, hvat_f⟩
            rcases reverse_chain_with_mid hnd_f hch_f hlast_f hr_f hvat_f with
              ⟨rev_rest, hnd_r, hch_r, hlen_r, hlast_r, hr_r, hvat_r⟩
            have hidx_eq : fwd_rest.length - ((JVert.word j hj7 hjD w hlen).rank - zh.rank) = DParam L - j := by
              simp only [zh, pD, JVert.rank] at hlen_f ⊢; omega
            refine ⟨by simp [JVert.rank]; omega, by simp [JVert.rank]; omega,
                    rev_rest, hnd_r, hch_r, by rw [hlen_r, hlen_f]; rfl, hlast_r,
                    by simp only [JVert.rank]; rw [← hidx_eq]; exact hr_r, ?_⟩
            calc (pD L :: rev_rest)[DParam L - j]'(by rw [← hidx_eq]; exact hr_r)
                = (pD L :: rev_rest)[fwd_rest.length - ((JVert.word j hj7 hjD w hlen).rank - zh.rank)]'hr_r := by
                    congr 1; exact hidx_eq.symm
              _ = JVert.word j hj7 hjD w hlen := hvat_r
          · unfold FParam at hCpD; omega
    · by_cases hcD : c = DParam L
      · -- Forward endpoint target `p_D`!
        subst hcD
        let fwdFull := spineList (L := L) 0 (DParam L) (by omega)
        by_cases hdir : FParam L ≤ pathWeight C' fwdFull
        · have hsp : fwdFull = p0 L :: fwdFull.tail := by
            have hDpos : 0 < DParam L := by omega
            cases hD_eq : DParam L with
            | zero => omega
            | succ k => simp [fwdFull, hD_eq, spineList, p0]
          rcases path_push fwdFull.tail (p0 L) C'
              (by rw [← hsp]; exact spineList_nodup 0 (DParam L) (by omega))
              (by rw [← hsp]; exact spineList_adjChain hL 0 (DParam L) (by omega)) with ⟨D', hr', _, hdel⟩
          have hlen : fwdFull.tail.length = DParam L := by
            have h : fwdFull.length = DParam L + 1 := spineList_length (L := L) 0 (DParam L) (by omega)
            rw [hsp, List.length_cons] at h; omega
          have hlast : (p0 L :: fwdFull.tail).getLast (by simp) = pD L := by
            calc (p0 L :: fwdFull.tail).getLast (by simp)
                = fwdFull.getLast (spineList_ne_nil 0 (DParam L) (by omega)) :=
                    getLast_eq_of_eq hsp.symm _ _
              _ = JVert.spine (0 + DParam L) (by omega) := spineList_last 0 (DParam L) (by omega)
              _ = pD L := JVert.spine_eq_cast (Nat.zero_add (DParam L))
          rw [hlen, hlast, ← hsp] at hdel
          have hpos : 0 < FParam L := two_pow_pos _
          have hdiv : 1 ≤ pathWeight C' fwdFull / FParam L := by
            rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hdir
          exact ⟨D', hr', Nat.le_trans hdiv hdel⟩
        · -- Endpoint dichotomy `(3)`: `F < C' p0 + 2 * r` and `0 < r`!
          have hCp0 : FParam L < C' (p0 L) + 2 * r := by
            have hdir' : ¬ FParam L ≤ pathWeight C' (spineList (L := L) 0 (DParam L) (by omega)) := hdir
            rw [hmass] at hfwd; omega
          have hr_pos : 0 < r := by
            have hCp0_le : C' (p0 L) ≤ FParam L := by
              have h1 : C' (p0 L) ≤ pathWeight C' fwdFull := by
                have hne := spineList_ne_nil (L := L) 0 (DParam L) (by omega)
                cases hfe : fwdFull with
                | nil => exact absurd hfe hne
                | cons hd tl =>
                  have hhd : hd = p0 L :=
                    (head_eq_of_eq hfe.symm (by simp) hne).trans
                      (spineList_head (L := L) 0 (DParam L) (by omega))
                  rw [← hhd]; exact head_le_pathWeight C' hd tl
              omega
            omega
          -- Check if ANY occupied word vertex `v` has forward rank `v.rank ≥ h`
          by_cases hhigh : ∃ v ∈ allWordVerts L, 1 ≤ C' v ∧ hParam L ≤ v.rank
          · rcases hhigh with ⟨v, hv_mem, hv_occ, hv_rank⟩
            have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
              unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
              rcases hv_mem with ⟨j, _, hm⟩; split at hm
              · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
                exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
              · cases hm
            rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
            rcases jUpPath_to_chain hL (jUpPath_from_p0 hL (JVert.word j hj7 hjD w hlen)) with
              ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
            rcases jUpPath_to_chain hL (jUpPath_to_pD (JVert.word j hj7 hjD w hlen)) with
              ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
            have hlast_idx : (p0 L :: oz_rest)[j]'(by simp [hoz_len, p0, JVert.rank]) = JVert.word j hj7 hjD w hlen := by
              have heq : (p0 L :: oz_rest)[oz_rest.length]'(by simp) = (p0 L :: oz_rest).getLast (by simp) := by
                rw [List.getLast_eq_getElem]; simp
              calc (p0 L :: oz_rest)[j]'(by simp [hoz_len, p0, JVert.rank])
                  = (p0 L :: oz_rest)[oz_rest.length]'(by simp) := by congr 1; simp [hoz_len, p0, JVert.rank]
                _ = JVert.word j hj7 hjD w hlen := heq.trans hoz_last
            apply hub_delivery (o := p0 L) (z := JVert.word j hj7 hjD w hlen) (b := pD L)
              (D := DParam L) (f := j) (by omega)
              hoz_nd hoz_ch (by simpa [p0, JVert.rank] using hoz_len) hoz_last
              hzb_nd hzb_ch (by simpa [pD, JVert.rank] using hzb_len) hzb_last
              [(JVert.word j hj7 hjD w hlen, j)]
            · simp only [List.length_singleton]; exact two_pow_pos _
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp; intro h; cases h
            · intro x; simp only [tokenBoard, boardAdd, unitBoard]
              by_cases hx : x = JVert.word j hj7 hjD w hlen
              · subst hx; simp only [ite_true, Nat.add_zero]; exact hv_occ
              · simp [hx]
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp
              refine ⟨by omega, Nat.le_refl _, oz_rest, hoz_nd, hoz_ch,
                      by simpa [p0, JVert.rank] using hoz_len, hoz_last,
                      by simp [hoz_len, p0, JVert.rank], hlast_idx⟩
            · simp only [total_cons, total_nil, Nat.add_zero]
              have hpow_ge : 2 ^ hParam L ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hv_rank
              unfold FParam at hCp0; omega
          · -- ALL residual word pebbles lie at ranks `7 ≤ j < h < 2h`!
            -- Define `r_j := sum of C' on word vertices at rank j` (only 1-letter words `[j, [a]]`!)
            let singleAt (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (a : Letter L) : JVert L :=
              JVert.word j hj7 hjD (singleWord a) (singleWord_len_le a _)
            let rAt (j : Nat) : Nat :=
              if hj7 : 7 ≤ j then
                if hjh : j < hParam L then
                  BipartiteBalance.total (allLetters L) (fun a => C' (singleAt j hj7 (by omega) a))
                else 0
              else 0
            -- Prove `r = ∑_{j < h} rAt j`!
            have hr_eq_sum : r = BipartiteBalance.total (finList (hParam L)) (fun i => rAt i.val) := by
              -- Split `allWordVerts L` by rank `j : Fin (DParam L)`
              have hsplit_all : r = BipartiteBalance.total (finList (DParam L)) (fun j =>
                  if hj7 : 7 ≤ j.val then
                    BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C'
                  else 0) := by
                simp only [r, allWordVerts, total_flatMap]
                apply total_congr; intro j _
                split
                · rfl
                · rfl
              rw [hsplit_all]
              -- Ranks `j ≥ h` contribute 0 (by `¬ hhigh`)
              have hhigh0 : ∀ (j : Fin (DParam L)), hParam L ≤ j.val →
                  (if hj7 : 7 ≤ j.val then
                    BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C'
                  else 0) = 0 := by
                intro j hjh
                split
                · apply total_eq_zero_of_all_zero; intro v hv
                  have hv_in : v ∈ allWordVerts L := by
                    unfold allWordVerts; rw [List.mem_flatMap]
                    refine ⟨j, mem_finList j, ?_⟩
                    simp only [‹7 ≤ j.val›, dite_true]; exact hv
                  have hvr : v.rank = j.val := by
                    rw [mem_wordsAtRank_iff] at hv
                    rcases hv with ⟨_, _, _, rfl⟩; rfl
                  by_cases hc0 : C' v = 0
                  · exact hc0
                  · exfalso; exact hhigh ⟨v, hv_in, by omega, by omega⟩
                · rfl
              -- For `7 ≤ j < h`, `wordsAtRank` consists of exact 1-letter words `[j, singleWord a]`,
              -- so its sum equals `rAt j`!
              have hlow_eq : ∀ (j : Nat) (hj7 : 7 ≤ j) (hjh : j < hParam L),
                  BipartiteBalance.total (wordsAtRank j hj7 (by omega) (allWords L)) C' = rAt j := by
                intro j hj7 hjh
                simp only [rAt, hj7, hjh, dite_true]
                -- Bijection between `wordsAtRank j ... (allWords L)` and `(allLetters L).map (singleAt j ...)`
                let sList := (allLetters L).map (singleAt j hj7 (by omega))
                have hs_nd : sList.Nodup :=
                  nodup_map_inj (fun a₁ a₂ heq => by cases heq; rfl) (allLetters_nodup L)
                have hw_nd : (wordsAtRank j hj7 (by omega) (allWords L)).Nodup :=
                  wordsAtRank_nodup _ _ _ (allWords_nodup L)
                have hmem_iff : ∀ v, v ∈ wordsAtRank j hj7 (by omega) (allWords L) ↔ v ∈ sList := by
                  intro v
                  rw [mem_wordsAtRank_iff]
                  constructor
                  · rintro ⟨w, hlen, _, rfl⟩
                    have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
                    cases hwl : w.letters with
                    | nil => exact absurd hwl w.ne_nil
                    | cons a tl =>
                      cases tl with
                      | cons _ _ => simp [hwl] at hlen1
                      | nil =>
                        have hweq : w = singleWord a := Word.ext hwl
                        subst hweq
                        rw [List.mem_map]
                        exact ⟨a, mem_allLetters a, rfl⟩
                  · intro hv
                    rw [List.mem_map] at hv
                    rcases hv with ⟨a, _, rfl⟩
                    exact ⟨singleWord a, singleWord_len_le a _, mem_allWords (by omega) _, rfl⟩
                -- Same elements & both Nodup => equal `BipartiteBalance.total`!
                have hperm_sum : ∀ (l₁ l₂ : List (JVert L)), l₁.Nodup → l₂.Nodup →
                    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → BipartiteBalance.total l₁ C' = BipartiteBalance.total l₂ C' := by
                  intro l₁ l₂ h1 h2 hiff
                  induction l₁ generalizing l₂ with
                  | nil =>
                    cases l₂ with
                    | nil => rfl
                    | cons b _ => exfalso; exact absurd ((hiff b).mpr (List.Mem.head _)) (by simp)
                  | cons a t ih =>
                    rw [List.nodup_cons] at h1
                    have ha2 : a ∈ l₂ := (hiff a).mp (List.Mem.head t)
                    rcases List.append_of_mem ha2 with ⟨p, q, rfl⟩
                    have hpq_nd : (p ++ q).Nodup := by
                      rw [List.nodup_append] at h2 ⊢
                      rw [List.nodup_cons] at h2
                      exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
                    have hiff' : ∀ x, x ∈ t ↔ x ∈ p ++ q := by
                      intro x
                      constructor
                      · intro hx
                        have hx2 := (hiff x).mp (List.Mem.tail a hx)
                        rw [List.mem_append, List.mem_cons] at hx2
                        rw [List.mem_append]
                        rcases hx2 with h_l | rfl | h_r
                        · exact Or.inl h_l
                        · exact absurd hx h1.1
                        · exact Or.inr h_r
                      · intro hx
                        have hxa : x ≠ a := by
                          rw [List.nodup_append] at h2
                          rw [List.nodup_cons] at h2
                          rw [List.mem_append] at hx
                          rintro rfl
                          rcases hx with h_l | h_r
                          · exact h2.2.2 x h_l x (List.Mem.head q) rfl
                          · exact h2.2.1.1 h_r
                        have hx2 : x ∈ p ++ a :: q := by
                          rw [List.mem_append] at hx ⊢
                          rcases hx with h_l | h_r
                          · exact Or.inl h_l
                          · exact Or.inr (List.Mem.tail a h_r)
                        have hxt := (hiff x).mpr hx2
                        cases hxt with
                        | head => exact absurd rfl hxa
                        | tail _ hm => exact hm
                    rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hiff', total_append]
                    omega
                rw [hperm_sum _ sList hw_nd hs_nd hmem_iff, total_map]
              -- Truncate `finList (DParam L)` at `hParam L`
              have htrunc : ∀ (n m : Nat) (g : Nat → Nat),
                  (∀ k, n ≤ k → g k = 0) →
                  BipartiteBalance.total (finList (n + m)) (fun i => g i.val) =
                  BipartiteBalance.total (finList n) (fun i => g i.val) := by
                intro n m g hg
                induction m with
                | zero => rfl
                | succ k ih =>
                  have heq : n + (k + 1) = (n + k) + 1 := by omega
                  have hstep : BipartiteBalance.total (finList ((n + k) + 1)) (fun i => g i.val) =
                      BipartiteBalance.total (finList (n + k)) (fun i => g i.val) + g (n + k) := by
                    simp [finList, total_append, total_map]
                  rw [total_finList_cast (by omega : n + (k + 1) = (n + k) + 1), hstep, hg (n + k) (by omega), Nat.add_zero, ih]
              let gRank : Nat → Nat := fun j =>
                if hjD' : j < DParam L then
                  if hj7 : 7 ≤ j then BipartiteBalance.total (wordsAtRank j hj7 (by omega) (allWords L)) C' else 0
                else 0
              have hD_add : hParam L + (DParam L - hParam L) = DParam L := by omega
              have hL_eq : BipartiteBalance.total (finList (DParam L)) (fun j =>
                  if hj7 : 7 ≤ j.val then BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C' else 0) =
                  BipartiteBalance.total (finList (hParam L + (DParam L - hParam L))) (fun i => gRank i.val) := by
                have hc1 : BipartiteBalance.total (finList (DParam L)) (fun j =>
                    if hj7 : 7 ≤ j.val then BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C' else 0) =
                    BipartiteBalance.total (finList (DParam L)) (fun i => gRank i.val) := by
                  apply total_congr; intro j _
                  simp only [gRank, j.isLt, dite_true]
                rw [hc1, total_finList_cast hD_add.symm]
              rw [hL_eq, htrunc (hParam L) (DParam L - hParam L) gRank (fun k hk => by
                simp only [gRank]
                split
                · exact hhigh0 ⟨k, ‹_›⟩ hk
                · rfl)]
              apply total_congr; intro i _
              simp only [gRank]
              have hiD : i.val < DParam L := by have := i.isLt; omega
              simp only [hiD, dite_true]
              by_cases hi7 : 7 ≤ i.val
              · simp only [hi7, dite_true]; exact hlow_eq i.val hi7 i.isLt
              · simp only [hi7, dite_false, rAt]
            -- Apply `dominant_rank_exists` to `rAt`!
            rcases dominant_rank_exists (by omega : 8 ≤ hParam L) rAt (fun j hj => by
              simp [rAt, show ¬ (7 ≤ j) by omega]) with ⟨j₀, hj0_7, hj0_h, hdom⟩
            rw [← hr_eq_sum] at hdom
            -- Occupied letters `A` at rank `j₀`
            let A := (allLetters L).filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))
            have hA_nd : A.Nodup := nodup_filter_list _ (allLetters_nodup L)
            -- `rAt j₀ ≤ 3 * A.length` since each occupied site holds `≤ 3` pebbles!
            have hr0_le : rAt j₀ ≤ 3 * A.length := by
              simp only [rAt, hj0_7, hj0_h, dite_true]
              have hfilt_len : 3 * A.length = BipartiteBalance.total (allLetters L)
                  (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 3 else 0) := by
                have haux : ∀ (ls : List (Letter L)),
                    3 * (ls.filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))).length =
                    BipartiteBalance.total ls (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 3 else 0) := by
                  intro ls; induction ls with
                  | nil => rfl
                  | cons a rest ih =>
                    rw [List.filter_cons, total_cons]
                    by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
                    · rw [decide_eq_true ha]; simp only [ite_true, List.length_cons, ha]
                      rw [Nat.mul_add, Nat.mul_one, ih]; omega
                    · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ite_false, ha, Nat.zero_add, ih]
                exact haux (allLetters L)
              rw [hfilt_len]
              apply total_le_total; intro a _
              by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
              · simp only [ha, ite_true]
                have hmem_w : singleAt j₀ hj0_7 (by omega) a ∈ allWordVerts L := by
                  unfold allWordVerts; rw [List.mem_flatMap]
                  refine ⟨⟨j₀, by omega⟩, mem_finList _, ?_⟩
                  simp only [hj0_7, dite_true, mem_wordsAtRank_iff]
                  exact ⟨singleWord a, singleWord_len_le a _, mem_allWords (by omega) _, rfl⟩
                have hle3 := hres _ hmem_w
                simp only [singleAt] at hle3 ⊢
                simp only [redGroupSize] at hle3
                split at hle3 <;> omega
              · simp only [ha, ite_false]; omega
            have hA_ne : A ≠ [] := by
              intro hnil
              have hlen0 : A.length = 0 := by rw [hnil]; rfl
              rw [hlen0, Nat.mul_zero] at hr0_le
              have hr0_eq0 : rAt j₀ = 0 := by omega
              rw [hr0_eq0, Nat.mul_zero] at hdom
              omega
            -- Apply Selection Lemma to `A`!
            rcases selection_lemma A hA_ne hA_nd with ⟨w, hw_sub, hw_len4⟩
            have h2r_le : 2 * r ≤ w.letters.length * 2 ^ j₀ := by
              have h12 : rAt j₀ ≤ 12 * w.letters.length := by omega
              have hmul : 2 ^ j₀ * rAt j₀ ≤ 2 ^ j₀ * (12 * w.letters.length) :=
                Nat.mul_le_mul_left _ h12
              have h64 : 64 * r ≤ 12 * (w.letters.length * 2 ^ j₀) := by
                have heq : 2 ^ j₀ * (12 * w.letters.length) = 12 * (w.letters.length * 2 ^ j₀) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) 12, Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) w.letters.length]
                omega
              omega
            -- Hub `z = [D - h, w]` at rank `f = D - h`!
            have hw_len_Dh : w.letters.length ≤ max 1 ((DParam L - hParam L) / hParam L) := by
              have hw_m : w.letters.length ≤ mParam L := w.length_le_m (by omega)
              have hDh_eq : DParam L - hParam L = (mParam L + 2) * hParam L := by
                unfold DParam; rw [Nat.add_mul, Nat.add_mul]; omega
              have hdiv : (DParam L - hParam L) / hParam L = mParam L + 2 := by
                rw [hDh_eq]; exact Nat.mul_div_cancel (mParam L + 2) (by omega)
              omega
            let zw := JVert.word (DParam L - hParam L) (by omega) (by omega) w hw_len_Dh
            rcases jUpPath_to_chain hL (jUpPath_from_p0 hL zw) with
              ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
            rcases jUpPath_to_chain hL (jUpPath_to_pD zw) with
              ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
            -- Build 1 chosen token `(singleAt j₀ a, j₀)` for each `a ∈ w.letters`!
            let toks : List (JVert L × Nat) := w.letters.map (fun a => (singleAt j₀ hj0_7 (by omega) a, j₀))
            have htoks_len : toks.length = w.letters.length := List.length_map _
            have hw_le_r : w.letters.length ≤ r := by
              have hA_le_r0 : A.length ≤ rAt j₀ := by
                simp only [rAt, hj0_7, hj0_h, dite_true]
                have hfilt_len : A.length = BipartiteBalance.total (allLetters L)
                    (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
                  have haux : ∀ (ls : List (Letter L)),
                      (ls.filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))).length =
                      BipartiteBalance.total ls (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
                    intro ls; induction ls with
                    | nil => rfl
                    | cons a rest ih =>
                      rw [List.filter_cons, total_cons]
                      by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
                      · rw [decide_eq_true ha]; simp only [ite_true, List.length_cons, ha, ih]; omega
                      · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ite_false, ha, Nat.zero_add, ih]
                  exact haux (allLetters L)
                rw [hfilt_len]
                apply total_le_total; intro a _
                by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) <;> simp [ha]
              have hr0_le_r : rAt j₀ ≤ r := by
                rw [hr_eq_sum]
                exact single_le_total (mem_finList ⟨j₀, hj0_h⟩) (fun i => rAt i.val)
              -- Also `w.letters.length ≤ A.length` since `w.letters ⊆ A` and both Nodup!
              have hw_le_A : w.letters.length ≤ A.length := by
                have haux : ∀ (us vs : List (Letter L)), us.Nodup → vs.Nodup → (∀ x ∈ us, x ∈ vs) →
                    us.length ≤ vs.length := by
                  intro us vs hus hvs hsub
                  induction us generalizing vs with
                  | nil => exact Nat.zero_le _
                  | cons u ur ih =>
                    rw [List.nodup_cons] at hus
                    rcases List.append_of_mem (hsub u (List.Mem.head ur)) with ⟨p, q, rfl⟩
                    have hpq_nd : (p ++ q).Nodup := by
                      rw [List.nodup_append] at hvs ⊢
                      rw [List.nodup_cons] at hvs
                      exact ⟨hvs.1, hvs.2.1.2, fun x hx y hy => hvs.2.2 x hx y (List.Mem.tail u hy)⟩
                    have hrec := ih (p ++ q) hus.2 hpq_nd (fun x hx => by
                      have hm := hsub x (List.Mem.tail u hx)
                      rw [List.mem_append, List.mem_cons] at hm
                      rw [List.mem_append]
                      rcases hm with h1 | rfl | h2
                      · exact Or.inl h1
                      · exact absurd hx hus.1
                      · exact Or.inr h2)
                    simp only [List.length_cons, List.length_append] at hrec ⊢
                    omega
                exact haux w.letters A w.nodup hA_nd hw_sub
              omega
            apply hub_delivery (o := p0 L) (z := zw) (b := pD L)
              (D := DParam L) (f := DParam L - hParam L) (Nat.sub_le _ _)
              hoz_nd hoz_ch (by simpa [p0, zw, JVert.rank] using hoz_len) hoz_last
              hzb_nd hzb_ch (by simpa [pD, zw, JVert.rank] using hzb_len) hzb_last
              toks
            · rw [htoks_len]
              have hsub : DParam L - (DParam L - hParam L) = hParam L := by omega
              rw [hsub]; omega
            · intro p hp
              rw [List.mem_map] at hp; rcases hp with ⟨a, _, rfl⟩
              intro h; cases h
            · -- `tokenBoard toks ≤ C'`: `toks` has distinct vertices `singleAt j₀ a`, each with `1 ≤ C'`!
              have htb_map : ∀ (ls : List (Letter L)) (x : JVert L), ls.Nodup →
                  tokenBoard (ls.map (fun a => (singleAt j₀ hj0_7 (by omega) a, j₀))) x =
                  if ∃ a ∈ ls, x = singleAt j₀ hj0_7 (by omega) a then 1 else 0 := by
                intro ls x hnd
                induction ls with
                | nil => simp [tokenBoard]
                | cons a rest ih =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, tokenBoard, boardAdd, unitBoard, ih hnd.2]
                  by_cases hxa : x = singleAt j₀ hj0_7 (by omega) a
                  · subst hxa
                    have hnot : ¬ ∃ b ∈ rest, singleAt j₀ hj0_7 (by omega) a = singleAt j₀ hj0_7 (by omega) b := by
                      rintro ⟨b, hb, heq⟩
                      have hab : a = b := by cases heq; rfl
                      exact hnd.1 (hab ▸ hb)
                    simp [hnot]
                  · have hiff : (∃ b ∈ a :: rest, x = singleAt j₀ hj0_7 (by omega) b) ↔
                                (∃ b ∈ rest, x = singleAt j₀ hj0_7 (by omega) b) := by
                      constructor
                      · rintro ⟨b, hb, rfl⟩; cases hb with
                        | head => exact absurd rfl hxa
                        | tail _ hm => exact ⟨b, hm, rfl⟩
                      · rintro ⟨b, hb, rfl⟩; exact ⟨b, List.Mem.tail a hb, rfl⟩
                    by_cases hr' : ∃ b ∈ rest, x = singleAt j₀ hj0_7 (by omega) b
                    · simp [hxa, hr']
                    · simp [hxa, hr']
              intro x
              rw [htb_map w.letters x w.nodup]
              split
              · rcases ‹∃ a ∈ w.letters, x = singleAt j₀ hj0_7 (by omega) a› with ⟨a, ha, rfl⟩
                have haA := hw_sub a ha
                rw [List.mem_filter] at haA
                exact of_decide_eq_true haA.2
              · exact Nat.zero_le _
            · -- For each `a ∈ w.letters`, build increasing path `p_0 -> [j₀, a] -> [m*h, a] -> [m*h+|w|-1, w] -> [D-h, w]`!
              intro p hp
              rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
              have hp1 : JUpPath L (p0 L) (singleAt j₀ hj0_7 (by omega) a) := jUpPath_from_p0 hL _
              rcases word_insert_from_single hL w ha with ⟨hj0m, hjDm, hlen0m, hj7f, hjDf, hlenf, hins_path⟩
              have hj0_le_mh : j₀ ≤ mParam L * hParam L := by
                have h1 : 1 * hParam L ≤ mParam L * hParam L := Nat.mul_le_mul_right _ (by omega)
                omega
              rcases word_repeat_path hj0_7 hj0_le_mh hjDm (singleWord a) (singleWord_len_le a _) with
                ⟨hlen_mh, hrep1⟩
              have hwf_le_Dh : mParam L * hParam L + (w.letters.length - 1) ≤ DParam L - hParam L := by
                have hD_eq : DParam L = mParam L * hParam L + 3 * hParam L := by
                  unfold DParam; exact Nat.add_mul _ _ _
                have hwm : w.letters.length ≤ mParam L := w.length_le_m (by omega)
                have hmh : mParam L ≤ hParam L := by
                  have hsq : mParam L ≤ mParam L * mParam L := Nat.le_mul_self _
                  unfold hParam; rw [Nat.pow_two]; omega
                omega
              rcases word_repeat_path hj7f hwf_le_Dh (by omega) w hlenf with ⟨hlen_Dh', hrep2⟩
              have hmid_eq : JVert.word (mParam L * hParam L) (by omega) hjDm (singleWord a) hlen_mh =
                             JVert.word (mParam L * hParam L) hj0m hjDm (singleWord a) hlen0m :=
                JVert.word_eq_cast rfl rfl
              have hzw_eq : JVert.word (DParam L - hParam L) (by omega) (by omega) w hlen_Dh' = zw :=
                JVert.word_eq_cast rfl rfl
              have hp2 : JUpPath L (singleAt j₀ hj0_7 (by omega) a) zw :=
                (hmid_eq ▸ hrep1).trans (hins_path.trans (hzw_eq ▸ hrep2))
              rcases concat_jUpPaths hL hp1 hp2 with ⟨rest, hnd, hch, hlen_r, hlast_r, hr_lt, hvat⟩
              refine ⟨by omega, by omega, rest, hnd, hch, by simpa [p0, zw, JVert.rank] using hlen_r,
                      hlast_r, by simpa [p0, singleAt, JVert.rank] using hr_lt,
                      by simpa [p0, singleAt, JVert.rank] using hvat⟩
            · -- Budget check: `2^D ≤ C' p0 + ∑ 2^j₀`
              have hsum_toks : BipartiteBalance.total toks (fun p => 2 ^ p.2) = w.letters.length * 2 ^ j₀ := by
                simp only [toks, total_map]
                have hconst : BipartiteBalance.total w.letters (fun _ => 2 ^ j₀) =
                              BipartiteBalance.total w.letters (fun _ => 1 * 2 ^ j₀) := by
                  apply total_congr; intro _ _; simp
                rw [hconst, total_scale_right, total_const_one]
              rw [hsum_toks]
              unfold FParam at hCp0; omega
      · -- Internal spine target `p_c` with `0 < c < D`!
        have hgap : 2 ^ (c + 0) + 2 ^ (DParam L - c + 0) ≤ FParam L - r := by
          have hconv : 2 ^ c + 2 ^ (DParam L - c) ≤ 2 ^ (DParam L - 1) + 2 ^ (DParam L - 4) := by
            by_cases hc1 : c = 1
            · subst hc1
              have h1 : 2 ^ 1 ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            · by_cases hcD1 : c = DParam L - 1
              · subst hcD1
                have h1 : 2 ^ (DParam L - (DParam L - 1)) ≤ 2 ^ (DParam L - 4) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                omega
              · have h1 : 2 ^ c ≤ 2 ^ (DParam L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
                have h2 : 2 ^ (DParam L - c) ≤ 2 ^ (DParam L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
                have h3 : 2 ^ (DParam L - 1) = 2 * 2 ^ (DParam L - 2) := by
                  have heq : DParam L - 1 = (DParam L - 2) + 1 := by omega
                  rw [heq, Nat.pow_succ, Nat.mul_comm]
                have h4 : 0 ≤ 2 ^ (DParam L - 4) := Nat.zero_le _
                omega
          simp only [Nat.add_zero]
          omega
        rcases reach_spine_hub hL (c := c) (e := 0) (by omega) (by omega)
            (hmass ▸ hcut c (by omega) (by omega)) hgap with ⟨D', hr', hwin⟩
        exact ⟨D', hr', hwin⟩

/-- Exact Ordinary Pebbling Number of `J(L)`: `π(J(L)) = 2^D` for every `L ≥ 4`! -/
theorem factor_exact_price {L : Nat} (hL : 4 ≤ L) :
    HasExactPrice (JGraph L hL) (FParam L) := by
  refine ⟨two_pow_pos (DParam L),
          hasUpperPrice_of_exact (fun C t hmass => factor_upper_exact hL C t hmass),
          lowerWitness L, pD L, factor_lower_bound hL⟩

end BipartiteSquare
