/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module
public import GrahamPebbling.PlayBalance

@[expose] public section

namespace BipartiteSquare

/-!
# Symbolic Word-Insertion Graph `J(L)` (`WordGraph.lean`)
Core Lean 4.34.1 formalization.

Encodes `J(L)` symbolically for arbitrary `L ≥ 4` (in particular `L ≥ 2^21`) without
ever expanding `2^(2^21)`. Proves:
- Cleared-denominator duration equivalence (`durNum a * 2^(a.cls) = 2^(L-1)`).
- Exact alphabet count `m = 2^L - 1`, exact complementary pair count `M = L * 2^(L-1)`,
  and per-word complementary pair cap `≤ B = 2^(L-1)`.
- Symbolic `Nodup` enumeration of all valid words and size bound `(1)`:
  `6 * D * m^(m+1) < 2^h`.
- Selection Lemma: from any `a ≥ 1` distinct letters, at least `⌈a/4⌉` form a valid word.
- `JGraph L hL`: finite, simple, connected, bipartite, ±1-ranked, degree-2 rank-8 vertices
  `[8, a]`, increasing-path letter persistence, and increasing word-insertion paths.
-/

/-! ## 1. Symbolic Parameters and Elementary Estimates -/

def mParam (L : Nat) : Nat := 2 ^ L - 1
def hParam (L : Nat) : Nat := 4 * (mParam L) ^ 2
def DParam (L : Nat) : Nat := (mParam L + 3) * hParam L
def FParam (L : Nat) : Nat := 2 ^ DParam L
def BParam (L : Nat) : Nat := 2 ^ (L - 1)
def UParam : Nat := 65536 -- = 2^16

theorem two_pow_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ]; omega

theorem mParam_ge_eight {L : Nat} (hL : 4 ≤ L) : 8 ≤ mParam L := by
  unfold mParam
  have h1 : 2 ^ 4 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have h2 : 2 ^ 4 = 16 := rfl
  omega

theorem mParam_pos {L : Nat} (hL : 1 ≤ L) : 1 ≤ mParam L := by
  unfold mParam
  have h1 : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have h2 : 2 ^ 1 = 2 := rfl
  omega

theorem hParam_ge {L : Nat} (hL : 4 ≤ L) : 256 ≤ hParam L := by
  have hm := mParam_ge_eight hL
  unfold hParam
  have hsq : 8 * 8 ≤ mParam L * mParam L := Nat.mul_le_mul hm hm
  simp only [Nat.pow_two]
  omega

theorem DParam_ge {L : Nat} (hL : 4 ≤ L) : 11 * hParam L ≤ DParam L := by
  have hm := mParam_ge_eight hL
  unfold DParam
  exact Nat.mul_le_mul_right (hParam L) (by omega)

/-- Elementary exponent bound `n ≤ 2^n` and `n < 2^n`. -/
theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have hp := two_pow_pos k
    omega

/-- Geometric sum `∑_{i=1}^k m^i ≤ m^(k+1)` for `m ≥ 2`. -/
theorem geom_pow_sum_le (m : Nat) (hm : 2 ≤ m) :
    ∀ k, (List.range k).foldl (fun acc i => acc + m ^ (i + 1)) 0 ≤ m ^ (k + 1) := by
  intro k
  have haux : ∀ n, (List.range n).foldl (fun acc i => acc + m ^ (i + 1)) 0 + m ^ (n + 1) ≤ 2 * m ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp; omega
    | succ r ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hr : (List.range r).foldl (fun acc i => acc + m ^ (i + 1)) 0 ≤ m ^ (r + 1) := by omega
      have hpow : 2 * m ^ (r + 1) ≤ m ^ (r + 1 + 1) := by
        rw [Nat.pow_succ m (r + 1), Nat.mul_comm (m ^ (r + 1)) m]
        exact Nat.mul_le_mul_right _ hm
      omega
  have := haux k
  omega

/-- Key size bound `(1)`: `6 * D * m^(m+1) < 2^h` for all `m ≥ 8`. -/
theorem size_bound_one_of_m {m : Nat} (hm : 8 ≤ m) :
    6 * ((m + 3) * (4 * m ^ 2)) * m ^ (m + 1) < 2 ^ (4 * m ^ 2) := by
  have hm_lt : m < 2 ^ m := lt_two_pow m
  have hm_le : m ≤ 2 ^ m := Nat.le_of_lt hm_lt
  have h1 : 6 * ((m + 3) * (4 * m ^ 2)) ≤ 48 * m ^ 3 := by
    have hle : m + 3 ≤ 2 * m := by omega
    have hmul : (m + 3) * m ^ 2 ≤ (2 * m) * m ^ 2 := Nat.mul_le_mul_right _ hle
    have hpow3 : m ^ 3 = m * m ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlhs : 6 * ((m + 3) * (4 * m ^ 2)) = 24 * ((m + 3) * m ^ 2) := by
      calc 6 * ((m + 3) * (4 * m ^ 2))
          = 6 * (4 * ((m + 3) * m ^ 2)) := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (m + 3) 4, Nat.mul_assoc]
        _ = 24 * ((m + 3) * m ^ 2) := by rw [← Nat.mul_assoc]
    have hrhs : 48 * m ^ 3 = 24 * ((2 * m) * m ^ 2) := by
      rw [hpow3]
      calc 48 * (m * m ^ 2) = (24 * 2) * (m * m ^ 2) := rfl
        _ = 24 * (2 * (m * m ^ 2)) := Nat.mul_assoc 24 2 (m * m ^ 2)
        _ = 24 * ((2 * m) * m ^ 2) := by rw [Nat.mul_assoc 2 m (m ^ 2)]
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_left 24 hmul
  have h2 : 48 * m ^ 3 < 2 ^ (6 + 3 * m) := by
    have hm3 : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left hm_le 3
    have hpow : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have h64 : 2 ^ (6 + 3 * m) = 64 * 2 ^ (3 * m) := by
      rw [Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (3 * m) := two_pow_pos (3 * m)
    rw [h64]
    rw [hpow] at hm3
    omega
  have h3 : m ^ (m + 1) ≤ 2 ^ (m * (m + 1)) := by
    calc m ^ (m + 1) ≤ (2 ^ m) ^ (m + 1) := Nat.pow_le_pow_left hm_le (m + 1)
      _ = 2 ^ (m * (m + 1)) := (Nat.pow_mul 2 m (m + 1)).symm
  have hprod : 6 * ((m + 3) * (4 * m ^ 2)) * m ^ (m + 1) < 2 ^ (6 + 3 * m + m * (m + 1)) := by
    have hpos : 0 < 2 ^ (m * (m + 1)) := two_pow_pos _
    have hlt1 : 6 * ((m + 3) * (4 * m ^ 2)) < 2 ^ (6 + 3 * m) := Nat.lt_of_le_of_lt h1 h2
    calc 6 * ((m + 3) * (4 * m ^ 2)) * m ^ (m + 1)
        ≤ 6 * ((m + 3) * (4 * m ^ 2)) * 2 ^ (m * (m + 1)) := Nat.mul_le_mul_left _ h3
      _ < 2 ^ (6 + 3 * m) * 2 ^ (m * (m + 1)) := Nat.mul_lt_mul_of_pos_right hlt1 hpos
      _ = 2 ^ (6 + 3 * m + m * (m + 1)) := (Nat.pow_add 2 _ _).symm
  have hexp : 6 + 3 * m + m * (m + 1) ≤ 4 * m ^ 2 := by
    have hsq : m ^ 2 = m * m := Nat.pow_two m
    have hmul : m * (m + 1) = m * m + m := Nat.mul_succ m m
    have h8m : 8 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  exact Nat.lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by omega) hexp)

theorem size_bound_one {L : Nat} (hL : 4 ≤ L) :
    6 * DParam L * (mParam L) ^ (mParam L + 1) < 2 ^ hParam L := by
  unfold DParam hParam
  exact size_bound_one_of_m (mParam_ge_eight hL)

/-! ## 2. Self-Contained `Fin` List Helper and Alphabet `Letter L` -/

/-- Explicit duplicate-free enumeration of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finList, ih]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ k ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : x.val < k
    · left
      refine ⟨⟨x.val, h⟩, ih ⟨x.val, h⟩, ?_⟩
      apply Fin.ext; rfl
    · right
      apply Fin.ext
      simp only [Fin.val_last]
      omega

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ k ih =>
    simp only [finList]
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact nodup_map_inj (fun a b hab => Fin.ext (by
        have := congrArg Fin.val hab; exact this)) ih
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hx
      rw [List.mem_singleton] at hy
      rcases hx with ⟨a, _, rfl⟩
      have hval := congrArg Fin.val hy
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      omega

/-- A letter in class `cls : Fin L` with index `idx : Fin (2 ^ cls.val)`. -/
structure Letter (L : Nat) where
  cls : Fin L
  idx : Fin (2 ^ cls.val)
  deriving DecidableEq

/-- Cleared-denominator duration: `durNum a = 2^(L - 1 - cls(a))`, representing `2^(-cls(a))`. -/
def durNum {L : Nat} (a : Letter L) : Nat :=
  2 ^ (L - 1 - a.cls.val)

theorem durNum_pos {L : Nat} (a : Letter L) : 1 ≤ durNum a :=
  two_pow_pos _

/-- Exact cleared-denominator equivalence: `durNum a * 2^(a.cls) = 2^(L - 1)`. -/
theorem durNum_mul_pow {L : Nat} (a : Letter L) :
    durNum a * 2 ^ a.cls.val = BParam L := by
  unfold durNum BParam
  rw [← Nat.pow_add]
  have h : L - 1 - a.cls.val + a.cls.val = L - 1 := by
    have := a.cls.isLt; omega
  rw [h]

/-- Enumeration of all letters in `Letter L`. -/
def allLetters (L : Nat) : List (Letter L) :=
  (finList L).flatMap (fun c => (finList (2 ^ c.val)).map (fun i => Letter.mk c i))

theorem mem_allLetters {L : Nat} (a : Letter L) : a ∈ allLetters L := by
  unfold allLetters
  rw [List.mem_flatMap]
  refine ⟨a.cls, mem_finList a.cls, ?_⟩
  rw [List.mem_map]
  exact ⟨a.idx, mem_finList a.idx, rfl⟩

theorem allLetters_nodup (L : Nat) : (allLetters L).Nodup := by
  unfold allLetters
  have aux : ∀ (cs : List (Fin L)), cs.Nodup →
      (cs.flatMap (fun c => (finList (2 ^ c.val)).map (fun i => Letter.mk c i))).Nodup := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c t ih =>
      rw [List.nodup_cons] at hcs
      rcases hcs with ⟨hc, ht⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih ht, ?_⟩
      · exact nodup_map_inj (fun x y hxy => by
          cases hxy; rfl) (finList_nodup (2 ^ c.val))
      · intro x hx y hy hxy
        subst hxy
        rw [List.mem_map] at hx
        rw [List.mem_flatMap] at hy
        rcases hx with ⟨i₁, _, rfl⟩
        rcases hy with ⟨c₂, hc₂, hmem⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨i₂, _, hmk⟩
        have hceq : c₂ = c := congrArg Letter.cls hmk
        exact hc (hceq ▸ hc₂)
  exact aux (finList L) (finList_nodup L)

theorem sum_two_pow_finList : ∀ n, BipartiteBalance.total (finList n) (fun c => 2 ^ c.val) = 2 ^ n - 1
  | 0 => rfl
  | k + 1 => by
    simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero]
    have h1 : BipartiteBalance.total (finList k) (fun x => 2 ^ (Fin.castSucc x).val) =
              BipartiteBalance.total (finList k) (fun x => 2 ^ x.val) := rfl
    rw [h1, sum_two_pow_finList k]
    simp only [Fin.val_last]
    have hp := two_pow_pos k
    rw [Nat.pow_succ]
    omega

theorem allLetters_length (L : Nat) : (allLetters L).length = mParam L := by
  rw [← total_const_one]
  unfold allLetters
  rw [total_flatMap]
  have hcongr : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i)) (fun _ => 1)) =
      BipartiteBalance.total (finList L) (fun c => 2 ^ c.val) := by
    apply total_congr
    intro c _
    rw [total_const_one, List.length_map, finList_length]
  rw [hcongr, sum_two_pow_finList L]
  rfl

/-- Number of letters with `cls.val ≤ k` is strictly less than `2^(k + 1)`. -/
theorem count_letters_cls_le {L : Nat} (k : Nat) :
    BipartiteBalance.total (allLetters L) (fun a => if a.cls.val ≤ k then 1 else 0) < 2 ^ (k + 1) := by
  unfold allLetters
  rw [total_flatMap]
  have hstep : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i))
        (fun a => if a.cls.val ≤ k then 1 else 0)) =
      BipartiteBalance.total (finList L) (fun c => if c.val ≤ k then 2 ^ c.val else 0) := by
    apply total_congr
    intro c _
    rw [total_map]
    by_cases hc : c.val ≤ k
    · simp only [hc, ite_true]
      rw [total_const_one, finList_length]
    · simp only [hc, ite_false]
      exact total_zero _
  rw [hstep]
  -- Prove for all n, total (finList n) (fun c => if c.val ≤ k then 2^c.val else 0) < 2^(k+1)
  have aux : ∀ n, BipartiteBalance.total (finList n) (fun c => if c.val ≤ k then 2 ^ c.val else 0) ≤ 2 ^ (min n (k + 1)) - 1 := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ r ih =>
      simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero]
      have h1 : BipartiteBalance.total (finList r) (fun x => if (Fin.castSucc x).val ≤ k then 2 ^ (Fin.castSucc x).val else 0) =
                BipartiteBalance.total (finList r) (fun x => if x.val ≤ k then 2 ^ x.val else 0) := rfl
      rw [h1]
      simp only [Fin.val_last]
      by_cases hr : r ≤ k
      · simp only [hr, ite_true]
        have hmin1 : min r (k + 1) = r := by omega
        have hmin2 : min (r + 1) (k + 1) = r + 1 := by omega
        rw [hmin1] at ih
        rw [hmin2, Nat.pow_succ]
        have hp := two_pow_pos r
        omega
      · simp only [hr, ite_false, Nat.add_zero]
        have hmin1 : min r (k + 1) = k + 1 := by omega
        have hmin2 : min (r + 1) (k + 1) = k + 1 := by omega
        rw [hmin1] at ih
        rw [hmin2]
        exact ih
  have hle := aux L
  have hpow : 2 ^ (min L (k + 1)) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp := two_pow_pos (min L (k + 1))
  omega

/-! ## 3. Complementary Pairs and Per-Word Incidence Bound -/

/-- Two letters are complementary iff their class indices sum to `L - 1`. -/
def Comp (L : Nat) (a b : Letter L) : Prop :=
  a.cls.val + b.cls.val = L - 1

instance (L : Nat) (a b : Letter L) : Decidable (Comp L a b) :=
  inferInstanceAs (Decidable (a.cls.val + b.cls.val = L - 1))

theorem Comp.symm {L : Nat} {a b : Letter L} (h : Comp L a b) : Comp L b a := by
  unfold Comp at *; omega

/-- Every letter `a` has exactly `durNum a = 2^(L - 1 - a.cls)` complementary partners. -/
theorem comp_partners_count {L : Nat} (a : Letter L) :
    BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0) = durNum a := by
  unfold allLetters
  rw [total_flatMap]
  let target : Fin L := ⟨L - 1 - a.cls.val, by have := a.cls.isLt; omega⟩
  have hcongr : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i))
        (fun b => if Comp L a b then 1 else 0)) =
      BipartiteBalance.total (finList L) (fun c => if c = target then durNum a else 0) := by
    apply total_congr
    intro c _
    rw [total_map]
    by_cases hct : c = target
    · subst hct
      simp only [ite_true]
      have hall : BipartiteBalance.total (finList (2 ^ target.val))
          (fun i => if Comp L a (Letter.mk target i) then 1 else 0) =
          BipartiteBalance.total (finList (2 ^ target.val)) (fun _ => 1) := by
        apply total_congr
        intro i _
        have hc : Comp L a (Letter.mk target i) := by
          unfold Comp; simp only [target]; have := a.cls.isLt; omega
        simp only [hc, ite_true]
      rw [hall, total_const_one, finList_length]
      rfl
    · simp only [hct, ite_false]
      apply total_eq_zero_of_all_zero
      intro i _
      have hnc : ¬ Comp L a (Letter.mk c i) := by
        intro hc
        apply hct
        apply Fin.ext
        unfold Comp at hc
        dsimp only at hc
        change c.val = L - 1 - a.cls.val
        have := a.cls.isLt
        omega
      simp only [hnc, ite_false]
  rw [hcongr]
  exact total_ite_eq (finList_nodup L) (mem_finList target) (durNum a)

/-- Total number of ordered complementary pairs `(a, b)` is `L * B = L * 2^(L - 1)`. -/
theorem total_comp_pairs (L : Nat) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) =
    L * BParam L := by
  have h1 : BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) =
      BipartiteBalance.total (allLetters L) durNum :=
    total_congr _ _ _ (fun a _ => comp_partners_count a)
  rw [h1]
  unfold allLetters
  rw [total_flatMap]
  have h2 : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i)) durNum) =
      BipartiteBalance.total (finList L) (fun _ => BParam L) := by
    apply total_congr
    intro c _
    rw [total_map]
    have hconst : BipartiteBalance.total (finList (2 ^ c.val)) (fun i => durNum (Letter.mk c i)) =
        BipartiteBalance.total (finList (2 ^ c.val)) (fun _ => 1 * 2 ^ (L - 1 - c.val)) := by
      apply total_congr
      intro i _; simp [durNum]
    rw [hconst, total_scale_right, total_const_one, finList_length]
    have heq := durNum_mul_pow (Letter.mk c ⟨0, two_pow_pos c.val⟩)
    unfold durNum at heq
    rw [Nat.mul_comm] at heq
    exact heq
  rw [h2]
  have hconst2 : BipartiteBalance.total (finList L) (fun _ => BParam L) =
      BipartiteBalance.total (finList L) (fun _ => 1 * BParam L) := by
    apply total_congr; intro _ _; simp
  rw [hconst2, total_scale_right, total_const_one, finList_length]

/-! ## 4. Valid Words, Per-Word Incidence Cap, Symbolic Enumeration, and Selection Lemma -/

def wordDurNum {L : Nat} (xs : List (Letter L)) : Nat :=
  BipartiteBalance.total xs durNum

/-- A valid word: nonempty, duplicate-free list of letters with total duration `≤ 1` (`wordDurNum ≤ B`). -/
structure Word (L : Nat) where
  letters : List (Letter L)
  ne_nil : letters ≠ []
  nodup : letters.Nodup
  dur_le : wordDurNum letters ≤ BParam L

instance (L : Nat) : DecidableEq (Word L) := fun w₁ w₂ =>
  if h : w₁.letters = w₂.letters then
    isTrue (by cases w₁; cases w₂; cases h; rfl)
  else
    isFalse (fun heq => h (congrArg Word.letters heq))

theorem Word.ext {L : Nat} {w₁ w₂ : Word L} (h : w₁.letters = w₂.letters) : w₁ = w₂ := by
  cases w₁; cases w₂; cases h; rfl

theorem Word.length_le_B {L : Nat} (w : Word L) : w.letters.length ≤ BParam L := by
  have h1 : w.letters.length ≤ wordDurNum w.letters := by
    rw [← total_const_one]
    exact total_le_total w.letters (fun _ => 1) durNum (fun a _ => durNum_pos a)
  exact Nat.le_trans h1 w.dur_le

theorem two_pow_pred_double {L : Nat} (hL : 1 ≤ L) : 2 ^ L = 2 * 2 ^ (L - 1) := by
  cases L with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem Word.length_le_m {L : Nat} (hL : 1 ≤ L) (w : Word L) : w.letters.length ≤ mParam L := by
  have hB := w.length_le_B
  unfold BParam mParam at *
  have h2 := two_pow_pred_double hL
  have hp := two_pow_pos (L - 1)
  omega

/-- Per-word complementary-pair bound: any fixed word `w` covers at most `B` complementary pairs
    in the first coordinate (and by symmetry in the second coordinate). -/
theorem word_comp_first_le {L : Nat} (w : Word L) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ a ∈ w.letters then 1 else 0)) ≤
    BParam L := by
  have h1 : BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ a ∈ w.letters then 1 else 0)) =
      BipartiteBalance.total (allLetters L) (fun a => if a ∈ w.letters then durNum a else 0) := by
    apply total_congr
    intro a _
    by_cases ha : a ∈ w.letters
    · simp only [ha, and_true, ite_true]
      exact comp_partners_count a
    · simp only [ha, and_false, ite_false]
      exact total_zero _
  rw [h1]
  -- Sum over `a ∈ allLetters L` with `a ∈ w.letters` equals `wordDurNum w.letters`
  have hsum_subset : ∀ (xs ys : List (Letter L)), xs.Nodup → ys.Nodup → (∀ a ∈ ys, a ∈ xs) →
      BipartiteBalance.total xs (fun a => if a ∈ ys then durNum a else 0) = BipartiteBalance.total ys durNum := by
    intro xs ys hxs hys hsub
    induction ys generalizing xs with
    | nil =>
      apply total_eq_zero_of_all_zero
      intro a _; simp
    | cons y t ih =>
      rw [List.nodup_cons] at hys
      rcases hys with ⟨hy_not, ht_nodup⟩
      have hsplit : BipartiteBalance.total xs (fun a => if a ∈ y :: t then durNum a else 0) =
          BipartiteBalance.total xs (fun a => if a = y then durNum y else 0) +
          BipartiteBalance.total xs (fun a => if a ∈ t then durNum a else 0) := by
        rw [← total_add_fn]
        apply total_congr
        intro a _
        by_cases hay : a = y
        · subst hay
          simp only [List.mem_cons, true_or, ite_true, hy_not, ite_false, Nat.add_zero]
        · simp only [List.mem_cons, hay, false_or, ite_false, Nat.zero_add]
      rw [hsplit, total_ite_eq hxs (hsub y (List.Mem.head t)) (durNum y),
          ih xs hxs ht_nodup (fun a ha => hsub a (List.Mem.tail y ha)), total_cons]
  rw [hsum_subset (allLetters L) w.letters (allLetters_nodup L) w.nodup (fun a _ => mem_allLetters a)]
  exact w.dur_le

theorem word_comp_second_le {L : Nat} (w : Word L) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ b ∈ w.letters then 1 else 0)) ≤
    BParam L := by
  rw [BipartiteBalance.exchange]
  have hcongr : BipartiteBalance.total (allLetters L) (fun b =>
      BipartiteBalance.total (allLetters L) (fun a => if Comp L a b ∧ b ∈ w.letters then 1 else 0)) =
      BipartiteBalance.total (allLetters L) (fun b =>
      BipartiteBalance.total (allLetters L) (fun a => if Comp L b a ∧ b ∈ w.letters then 1 else 0)) := by
    apply total_congr
    intro b _
    apply total_congr
    intro a _
    by_cases h : Comp L a b
    · have h' := h.symm; simp [h, h']
    · have h' : ¬ Comp L b a := fun hc => h hc.symm
      simp [h, h']
  rw [hcongr]
  exact word_comp_first_le w

/-- All lists of exact length `k` drawn from `A`. -/
def listsOfLen {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => A.flatMap (fun a => (listsOfLen A k).map (fun xs => a :: xs))

theorem listsOfLen_length {α : Type} (A : List α) (k : Nat) :
    (listsOfLen A k).length = A.length ^ k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [listsOfLen]
    rw [← total_const_one, total_flatMap]
    have hc : BipartiteBalance.total A (fun a => BipartiteBalance.total ((listsOfLen A r).map (fun xs => a :: xs)) (fun _ => 1)) =
        BipartiteBalance.total A (fun _ => 1 * (A.length ^ r)) := by
      apply total_congr
      intro a _
      rw [total_const_one, List.length_map, ih, Nat.one_mul]
    rw [hc, total_scale_right, total_const_one, Nat.pow_succ, Nat.mul_comm]

theorem listsOfLen_nodup {α : Type} {A : List α} (hA : A.Nodup) (k : Nat) :
    (listsOfLen A k).Nodup := by
  induction k with
  | zero => simp [listsOfLen]
  | succ r ih =>
    simp only [listsOfLen]
    have aux : ∀ (l : List α), l.Nodup →
        (l.flatMap (fun a => (listsOfLen A r).map (fun xs => a :: xs))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.nodup_cons] at hl
        rcases hl with ⟨ha, ht⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, iht ht, ?_⟩
        · exact nodup_map_inj (fun x y hxy => (List.cons.inj hxy).2) ih
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx
          rw [List.mem_flatMap] at hy
          rcases hx with ⟨xs, _, rfl⟩
          rcases hy with ⟨b, hb, hmem⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨ys, _, hcons⟩
          have hba : b = a := (List.cons.inj hcons).1
          exact ha (hba ▸ hb)
    exact aux A hA

theorem mem_listsOfLen {α : Type} {A : List α} {xs : List α}
    (hmem : ∀ x ∈ xs, x ∈ A) : xs ∈ listsOfLen A xs.length := by
  induction xs with
  | nil => simp [listsOfLen]
  | cons a t ih =>
    simp only [List.length_cons, listsOfLen, List.mem_flatMap, List.mem_map]
    exact ⟨a, hmem a (List.Mem.head t), t, ih (fun x hx => hmem x (List.Mem.tail a hx)), rfl⟩

theorem length_of_mem_listsOfLen {α : Type} {A : List α} {k : Nat} {xs : List α}
    (h : xs ∈ listsOfLen A k) : xs.length = k := by
  induction k generalizing xs with
  | zero =>
    simp only [listsOfLen, List.mem_singleton] at h
    subst h; rfl
  | succ r ih =>
    simp only [listsOfLen, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨a, _, ys, hys, rfl⟩
    simp [ih hys]

/-- Convert a list of candidate letter-lists into valid `Word L` values. -/
def toWords {L : Nat} : List (List (Letter L)) → List (Word L)
  | [] => []
  | xs :: rest =>
    if h1 : xs ≠ [] then
      if h2 : xs.Nodup then
        if h3 : wordDurNum xs ≤ BParam L then
          Word.mk xs h1 h2 h3 :: toWords rest
        else toWords rest
      else toWords rest
    else toWords rest

theorem toWords_length_le {L : Nat} (ls : List (List (Letter L))) :
    (toWords ls).length ≤ ls.length := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons xs rest ih =>
    simp only [toWords, List.length_cons]
    split
    · split
      · split
        · simp only [List.length_cons]; omega
        · omega
      · omega
    · omega

theorem mem_toWords_iff {L : Nat} (ls : List (List (Letter L))) (w : Word L) :
    w ∈ toWords ls ↔ w.letters ∈ ls := by
  induction ls with
  | nil => simp [toWords]
  | cons xs rest ih =>
    simp only [toWords, List.mem_cons]
    split
    · split
      · split
        · simp only [List.mem_cons, ih]
          constructor
          · rintro (rfl | h)
            · left; rfl
            · right; exact h
          · rintro (h | h)
            · left; exact Word.ext h
            · right; exact h
        · rw [ih]
          constructor
          · intro h; right; exact h
          · rintro (h | h)
            · exact absurd (h ▸ w.dur_le) ‹_›
            · exact h
      · rw [ih]
        constructor
        · intro h; right; exact h
        · rintro (h | h)
          · exact absurd (h ▸ w.nodup) ‹_›
          · exact h
    · rw [ih]
      constructor
      · intro h; right; exact h
      · rintro (h | h)
        · exact absurd (h ▸ w.ne_nil) ‹_›
        · exact h

theorem toWords_nodup {L : Nat} {ls : List (List (Letter L))} (h : ls.Nodup) :
    (toWords ls).Nodup := by
  induction ls with
  | nil => simp [toWords]
  | cons xs rest ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨hxs, hrest⟩
    simp only [toWords]
    split
    · split
      · split
        · rw [List.nodup_cons]
          refine ⟨?_, ih hrest⟩
          intro hmem
          rw [mem_toWords_iff] at hmem
          exact hxs hmem
        · exact ih hrest
      · exact ih hrest
    · exact ih hrest

/-- All candidate lists of lengths `1 .. k`. -/
def allListsUpTo {α : Type} (A : List α) : Nat → List (List α)
  | 0 => []
  | k + 1 => allListsUpTo A k ++ listsOfLen A (k + 1)

theorem allListsUpTo_length {α : Type} (A : List α) (k : Nat) :
    (allListsUpTo A k).length = (List.range k).foldl (fun acc i => acc + A.length ^ (i + 1)) 0 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [allListsUpTo, List.length_append, ih, listsOfLen_length,
               List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_le_of_mem_allListsUpTo {α : Type} {A : List α} {k : Nat} {xs : List α}
    (h : xs ∈ allListsUpTo A k) : xs.length ≤ k := by
  induction k with
  | zero => simp [allListsUpTo] at h
  | succ r ih =>
    simp only [allListsUpTo, List.mem_append] at h
    rcases h with h1 | h2
    · have := ih h1; omega
    · have := length_of_mem_listsOfLen h2; omega

theorem allListsUpTo_nodup {α : Type} {A : List α} (hA : A.Nodup) (k : Nat) :
    (allListsUpTo A k).Nodup := by
  induction k with
  | zero => simp [allListsUpTo]
  | succ r ih =>
    simp only [allListsUpTo]
    rw [List.nodup_append]
    refine ⟨ih, listsOfLen_nodup hA (r + 1), ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h1 := length_le_of_mem_allListsUpTo hx
    have h2 := length_of_mem_listsOfLen hy
    omega

theorem mem_allListsUpTo {α : Type} {A : List α} {k : Nat} {xs : List α}
    (hne : xs ≠ []) (hlen : xs.length ≤ k) (hmem : ∀ x ∈ xs, x ∈ A) :
    xs ∈ allListsUpTo A k := by
  induction k with
  | zero =>
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ r ih =>
    simp only [allListsUpTo, List.mem_append]
    by_cases heq : xs.length = r + 1
    · right
      rw [← heq]
      exact mem_listsOfLen hmem
    · left
      exact ih (by omega)

/-- Symbolic `Nodup` enumeration of all valid words in `Word L`. -/
def allWords (L : Nat) : List (Word L) :=
  toWords (allListsUpTo (allLetters L) (mParam L))

theorem allWords_nodup (L : Nat) : (allWords L).Nodup :=
  toWords_nodup (allListsUpTo_nodup (allLetters_nodup L) (mParam L))

theorem mem_allWords {L : Nat} (hL : 1 ≤ L) (w : Word L) : w ∈ allWords L := by
  unfold allWords
  rw [mem_toWords_iff]
  exact mem_allListsUpTo w.ne_nil (w.length_le_m hL) (fun a _ => mem_allLetters a)

/-- Word cardinality upper bound: `|allWords L| ≤ m^(m + 1)`. -/
theorem allWords_length_le {L : Nat} (hL : 4 ≤ L) :
    (allWords L).length ≤ (mParam L) ^ (mParam L + 1) := by
  unfold allWords
  have h1 := toWords_length_le (allListsUpTo (allLetters L) (mParam L))
  rw [allListsUpTo_length, allLetters_length] at h1
  have hm := mParam_ge_eight hL
  exact Nat.le_trans h1 (geom_pow_sum_le (mParam L) (by omega) (mParam L))

/-! ## 5. Duration Selection Lemma -/

/-- Simple insertion sort of letters by ascending `cls.val` (decreasing duration). -/
def insertByCls {L : Nat} (a : Letter L) : List (Letter L) → List (Letter L)
  | [] => [a]
  | b :: rest => if a.cls.val ≤ b.cls.val then a :: b :: rest else b :: insertByCls a rest

def sortByCls {L : Nat} : List (Letter L) → List (Letter L)
  | [] => []
  | a :: rest => insertByCls a (sortByCls rest)

def ClsSorted {L : Nat} : List (Letter L) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.cls.val ≤ b.cls.val ∧ ClsSorted (b :: rest)

theorem insertByCls_length {L : Nat} (a : Letter L) (xs : List (Letter L)) :
    (insertByCls a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val <;> simp [h, ih]

theorem mem_insertByCls {L : Nat} (a x : Letter L) (xs : List (Letter L)) :
    x ∈ insertByCls a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertByCls]
  | cons b rest ih =>
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val
    · simp [h]
    · simp only [h, ite_false, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hr)
      · rintro (rfl | rfl | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hr)

theorem insertByCls_nodup {L : Nat} {a : Letter L} {xs : List (Letter L)}
    (ha : a ∉ xs) (hxs : xs.Nodup) : (insertByCls a xs).Nodup := by
  induction xs with
  | nil => simp [insertByCls]
  | cons b rest ih =>
    rw [List.nodup_cons] at hxs
    rcases hxs with ⟨hb, hrest⟩
    have ha_ne : a ≠ b := fun h => ha (h ▸ List.Mem.head rest)
    have ha_rest : a ∉ rest := fun h => ha (List.Mem.tail b h)
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val
    · simp only [h, ite_true, List.nodup_cons]
      exact ⟨ha, hb, hrest⟩
    · simp only [h, ite_false, List.nodup_cons]
      refine ⟨?_, ih ha_rest hrest⟩
      rw [mem_insertByCls]
      rintro (rfl | hmem)
      · exact ha_ne rfl
      · exact hb hmem

theorem insertByCls_sorted {L : Nat} (a : Letter L) {xs : List (Letter L)}
    (hs : ClsSorted xs) : ClsSorted (insertByCls a xs) := by
  induction xs with
  | nil => trivial
  | cons b rest ih =>
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val
    · simp only [h, ite_true]
      exact ⟨h, hs⟩
    · simp only [h, ite_false]
      cases rest with
      | nil =>
        simp only [insertByCls]
        exact ⟨by omega, trivial⟩
      | cons c rest' =>
        rcases hs with ⟨hbc, hcr⟩
        have hih := ih hcr
        simp only [insertByCls] at hih ⊢
        by_cases hac : a.cls.val ≤ c.cls.val
        · simp only [hac, ite_true] at hih ⊢
          exact ⟨by omega, hih⟩
        · simp only [hac, ite_false] at hih ⊢
          exact ⟨hbc, hih⟩

theorem sortByCls_length {L : Nat} (xs : List (Letter L)) : (sortByCls xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [sortByCls, insertByCls_length, ih]

theorem mem_sortByCls {L : Nat} (x : Letter L) (xs : List (Letter L)) :
    x ∈ sortByCls xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortByCls]
  | cons a rest ih => simp [sortByCls, mem_insertByCls, ih]

theorem sortByCls_nodup {L : Nat} {xs : List (Letter L)} (h : xs.Nodup) : (sortByCls xs).Nodup := by
  induction xs with
  | nil => simp [sortByCls]
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, hrest⟩
    exact insertByCls_nodup (by rw [mem_sortByCls]; exact ha) (ih hrest)

theorem sortByCls_sorted {L : Nat} (xs : List (Letter L)) : ClsSorted (sortByCls xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih => exact insertByCls_sorted a ih

/-- In a `ClsSorted` list, every element in the prefix `take (p+1)` has `cls ≤` the element at `p`. -/
theorem clsSorted_le_of_take {L : Nat} {xs : List (Letter L)} (hs : ClsSorted xs) :
    ∀ {a : Letter L} {pre suf : List (Letter L)}, xs = pre ++ a :: suf →
      ∀ x ∈ pre, x.cls.val ≤ a.cls.val := by
  induction xs with
  | nil =>
    intro a pre suf heq
    cases pre <;> cases heq
  | cons h t ih =>
    intro a pre suf heq x hx
    cases pre with
    | nil => cases hx
    | cons p pre' =>
      have hp : h = p := (List.cons.inj heq).1
      have ht : t = pre' ++ a :: suf := (List.cons.inj heq).2
      subst hp
      cases t with
      | nil => cases pre' <;> cases ht
      | cons b t' =>
        rcases hs with ⟨hpb, hbt⟩
        cases pre' with
        | nil =>
          have hba : b = a := (List.cons.inj ht).1
          subst hba
          cases hx with
          | head => exact hpb
          | tail _ hm => cases hm
        | cons q pre'' =>
          have hba : b.cls.val ≤ a.cls.val := ih hbt ht b (by
            have hbq : b = q := (List.cons.inj ht).1
            rw [hbq]; exact List.Mem.head _)
          cases hx with
          | head => exact Nat.le_trans hpb hba
          | tail _ hm => exact ih hbt ht x hm

theorem nodup_filter_list {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, ht⟩
    rw [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ite_false]
      exact ih ht
    · simp only [ite_true]
      rw [List.nodup_cons]
      refine ⟨fun hmem => ha (List.mem_filter.mp hmem).1, ih ht⟩

/-- If a `Nodup` list `zs` satisfies `∀ x ∈ zs, x.cls.val ≤ k`, then `zs.length < 2^(k + 1)`. -/
theorem nodup_cls_le_length_lt {L : Nat} {zs : List (Letter L)} (hnodup : zs.Nodup) {k : Nat}
    (hcls : ∀ x ∈ zs, x.cls.val ≤ k) : zs.length < 2 ^ (k + 1) := by
  have h1 : zs.length ≤ BipartiteBalance.total (allLetters L) (fun a => if a.cls.val ≤ k then 1 else 0) := by
    have haux : ∀ (xs ys : List (Letter L)), xs.Nodup → ys.Nodup → (∀ y ∈ ys, y ∈ xs) →
        (∀ y ∈ ys, y.cls.val ≤ k) →
        ys.length ≤ BipartiteBalance.total xs (fun a => if a.cls.val ≤ k then 1 else 0) := by
      intro xs ys hxs hys hsub hck
      induction ys generalizing xs with
      | nil => exact Nat.zero_le _
      | cons y t ih =>
        rw [List.nodup_cons] at hys
        rcases hys with ⟨hy_not, ht_nodup⟩
        have hsplit : BipartiteBalance.total xs (fun a => if a.cls.val ≤ k then 1 else 0) ≥
            BipartiteBalance.total xs (fun a => if a = y then 1 else 0) +
            BipartiteBalance.total xs (fun a => if a ≠ y ∧ a.cls.val ≤ k then 1 else 0) := by
          rw [← total_add_fn]
          apply total_le_total
          intro a _
          by_cases hay : a = y
          · subst hay
            have hyk := hck a (List.Mem.head t)
            simp [hyk]
          · by_cases hak : a.cls.val ≤ k <;> simp [hay, hak]
        have hrec : t.length ≤ BipartiteBalance.total xs (fun a => if a ≠ y ∧ a.cls.val ≤ k then 1 else 0) := by
          have hle_t : t.length ≤ BipartiteBalance.total (xs.filter (fun a => decide (a ≠ y)))
              (fun a => if a.cls.val ≤ k then 1 else 0) := by
            have hfnodup : (xs.filter (fun a => decide (a ≠ y))).Nodup :=
              nodup_filter_list _ hxs
            have hfsub : ∀ z ∈ t, z ∈ xs.filter (fun a => decide (a ≠ y)) := by
              intro z hz
              rw [List.mem_filter]
              exact ⟨hsub z (List.Mem.tail y hz), decide_eq_true (fun hzy => hy_not (hzy ▸ hz))⟩
            exact ih (xs.filter (fun a => decide (a ≠ y))) hfnodup ht_nodup hfsub
              (fun z hz => hck z (List.Mem.tail y hz))
          have hfilt : BipartiteBalance.total (xs.filter (fun a => decide (a ≠ y)))
              (fun a => if a.cls.val ≤ k then 1 else 0) =
              BipartiteBalance.total xs (fun a => if a ≠ y ∧ a.cls.val ≤ k then 1 else 0) := by
            clear hle_t hsplit ih hxs hsub
            induction xs with
            | nil => rfl
            | cons x xr ihx =>
              rw [List.filter_cons, total_cons]
              by_cases hxy : x ≠ y
              · have hd : decide (x ≠ y) = true := decide_eq_true hxy
                rw [hd]
                simp only [ite_true, total_cons, ihx]
                by_cases hxk : x.cls.val ≤ k <;> simp [hxy, hxk]
              · have hd : decide (x ≠ y) = false := decide_eq_false hxy
                rw [hd]
                simp only [Bool.false_eq_true, ite_false, ihx]
                have hf : ¬ (x ≠ y ∧ x.cls.val ≤ k) := fun h => hxy h.1
                simp only [hf, ite_false, Nat.zero_add]
          rw [← hfilt]
          exact hle_t
        have hy1 : BipartiteBalance.total xs (fun a => if a = y then 1 else 0) = 1 :=
          total_ite_eq hxs (hsub y (List.Mem.head t)) 1
        rw [List.length_cons]
        omega
    exact haux (allLetters L) zs (allLetters_nodup L) hnodup (fun a _ => mem_allLetters a) hcls
  exact Nat.lt_of_le_of_lt h1 (count_letters_cls_le k)

/-- Duration Selection Lemma: from any nonempty duplicate-free list `A` of letters,
    there exists a valid word `w` using only letters from `A` with `A.length ≤ 4 * w.letters.length`. -/
theorem selection_lemma {L : Nat} (A : List (Letter L)) (hne : A ≠ []) (hnodup : A.Nodup) :
    ∃ w : Word L, (∀ a ∈ w.letters, a ∈ A) ∧ A.length ≤ 4 * w.letters.length := by
  let S := sortByCls A
  have hS_len : S.length = A.length := sortByCls_length A
  have hS_nodup : S.Nodup := sortByCls_nodup hnodup
  have hS_sorted : ClsSorted S := sortByCls_sorted A
  have hS_mem : ∀ a ∈ S, a ∈ A := fun a ha => (mem_sortByCls a A).mp ha
  by_cases hsmall : A.length ≤ 4
  · cases hS : S with
    | nil =>
      have : A.length = 0 := by rw [← hS_len, hS]; rfl
      cases A with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at this
    | cons a rest =>
      have hdur : wordDurNum [a] ≤ BParam L := by
        simp only [wordDurNum, total_cons, total_nil, Nat.add_zero, durNum, BParam]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨Word.mk [a] (by simp) (by simp) hdur, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact hS_mem x (hS ▸ List.Mem.head rest)
      · simp only [List.length_singleton]; omega
  · -- A.length ≥ 5: take the suffix of length k = (A.length + 3) / 4 (i.e. drop r = A.length - k)
    let k := (A.length + 3) / 4
    let r := A.length - k
    let W := S.drop r
    have hk_pos : 1 ≤ k := by omega
    have hr_le : r ≤ S.length := by omega
    have hW_len : W.length = k := by
      simp only [W, List.length_drop, hS_len]; omega
    have hW_ne : W ≠ [] := by
      intro h; have : W.length = 0 := by rw [h]; rfl
      omega
    have htake_drop : S.take r ++ W = S := List.take_append_drop r S
    have hW_nodup : W.Nodup := by
      have hn := hS_nodup
      rw [← htake_drop, List.nodup_append] at hn
      exact hn.2.1
    -- For every element `a ∈ W`, at least `r + 1` distinct letters in `S` have `cls ≤ a.cls`,
    -- so `r + 1 < 2^(a.cls + 1)`, hence `(r + 1) * durNum a ≤ 2 * BParam L`.
    have hbound_each : ∀ a ∈ W, (r + 1) * durNum a ≤ 2 * BParam L := by
      intro a ha
      rcases List.append_of_mem ha with ⟨w1, w2, hW_eq⟩
      have hS_eq : S = (S.take r ++ w1) ++ a :: w2 := by
        calc S = S.take r ++ W := htake_drop.symm
          _ = S.take r ++ (w1 ++ a :: w2) := by rw [hW_eq]
          _ = (S.take r ++ w1) ++ a :: w2 := (List.append_assoc _ _ _).symm
      let pref := (S.take r ++ w1) ++ [a]
      have hpref_nodup : pref.Nodup := by
        have hS_eq2 : S = pref ++ w2 := by
          calc S = (S.take r ++ w1) ++ (a :: w2) := hS_eq
            _ = (S.take r ++ w1) ++ ([a] ++ w2) := rfl
            _ = ((S.take r ++ w1) ++ [a]) ++ w2 := (List.append_assoc _ _ _).symm
        have hn := hS_nodup
        rw [hS_eq2, List.nodup_append] at hn
        exact hn.1
      have hpref_cls : ∀ x ∈ pref, x.cls.val ≤ a.cls.val := by
        intro x hx
        have hx' : x ∈ S.take r ++ w1 ∨ x = a := by
          simp only [pref, List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | h2) | h3
          · exact Or.inl (List.mem_append.mpr (Or.inl h1))
          · exact Or.inl (List.mem_append.mpr (Or.inr h2))
          · exact Or.inr h3
        rcases hx' with hx1 | rfl
        · exact clsSorted_le_of_take hS_sorted hS_eq x hx1
        · exact Nat.le_refl _
      have hlt := nodup_cls_le_length_lt hpref_nodup hpref_cls
      have hpref_len : r + 1 ≤ pref.length := by
        simp only [pref, List.length_append, List.length_take, List.length_singleton]
        omega
      have hr1_lt : r + 1 < 2 ^ (a.cls.val + 1) := Nat.lt_of_le_of_lt hpref_len hlt
      have hr1_le : r + 1 ≤ 2 ^ (a.cls.val + 1) := Nat.le_of_lt hr1_lt
      calc (r + 1) * durNum a
          ≤ 2 ^ (a.cls.val + 1) * durNum a := Nat.mul_le_mul_right _ hr1_le
        _ = 2 * (durNum a * 2 ^ a.cls.val) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ a.cls.val) 2, Nat.mul_assoc,
                Nat.mul_comm (2 ^ a.cls.val) (durNum a)]
        _ = 2 * BParam L := by rw [durNum_mul_pow a]
    -- Sum `(r + 1) * durNum a ≤ 2 * BParam L` over `a ∈ W`
    have hsum_mul : (r + 1) * wordDurNum W ≤ k * (2 * BParam L) := by
      unfold wordDurNum
      rw [← total_scale_left]
      have hle : BipartiteBalance.total W (fun a => (r + 1) * durNum a) ≤
                 BipartiteBalance.total W (fun _ => 1 * (2 * BParam L)) := by
        apply total_le_total
        intro a ha
        rw [Nat.one_mul]
        exact hbound_each a ha
      rw [total_scale_right, total_const_one, hW_len] at hle
      exact hle
    -- Since A.length ≥ 5, `2 * k ≤ r + 1` (i.e. `3 * k ≤ A.length + 1`)!
    have h2k_le : 2 * k ≤ r + 1 := by omega
    have hmul_le : (r + 1) * wordDurNum W ≤ (r + 1) * BParam L := by
      calc (r + 1) * wordDurNum W
          ≤ k * (2 * BParam L) := hsum_mul
        _ = (2 * k) * BParam L := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
        _ ≤ (r + 1) * BParam L := Nat.mul_le_mul_right _ h2k_le
    have hdur : wordDurNum W ≤ BParam L := Nat.le_of_mul_le_mul_left hmul_le (by omega)
    refine ⟨Word.mk W hW_ne hW_nodup hdur, ?_, ?_⟩
    · intro a ha
      apply hS_mem
      rw [← htake_drop, List.mem_append]
      right; exact ha
    · simp only [hW_len]; omega

/-! ## 6. The Word-Insertion Graph `J(L)` -/

/-- Vertices of `J(L)`: spine vertices `p_0 .. p_D` and word vertices `[j, w]` for `7 ≤ j ≤ D - 1`. -/
inductive JVert (L : Nat) where
  | spine (j : Nat) (hj : j ≤ DParam L)
  | word (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (w : Word L)
      (hlen : w.letters.length ≤ max 1 (j / hParam L))

instance (L : Nat) : DecidableEq (JVert L) := fun u v =>
  match u, v with
  | .spine j₁ _, .spine j₂ _ =>
    if h : j₁ = j₂ then isTrue (by subst h; rfl)
    else isFalse (fun heq => h (by cases heq; rfl))
  | .word j₁ _ _ w₁ _, .word j₂ _ _ w₂ _ =>
    if h : j₁ = j₂ ∧ w₁ = w₂ then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl⟩))
  | .spine _ _, .word _ _ _ _ _ => isFalse (fun h => by cases h)
  | .word _ _ _ _ _, .spine _ _ => isFalse (fun h => by cases h)

def JVert.rank {L : Nat} : JVert L → Nat
  | .spine j _ => j
  | .word j _ _ _ _ => j

/-- Single-letter insertion `w1 ↦ w2`. -/
def IsInsert {α : Type} (xs ys : List α) : Prop :=
  ∃ pre post a, xs = pre ++ post ∧ ys = pre ++ a :: post

theorem IsInsert.mem_subset {α : Type} {xs ys : List α} (h : IsInsert xs ys) :
    ∀ x ∈ xs, x ∈ ys := by
  rcases h with ⟨pre, post, a, rfl, rfl⟩
  intro x hx
  rw [List.mem_append] at hx ⊢
  rcases hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.Mem.tail a h2)

theorem IsInsert.length_eq {α : Type} {xs ys : List α} (h : IsInsert xs ys) :
    ys.length = xs.length + 1 := by
  rcases h with ⟨pre, post, a, rfl, rfl⟩
  simp [List.length_append]
  omega

/-- Strictly rank-increasing edges of `J(L)`. -/
inductive JUp (L : Nat) : JVert L → JVert L → Prop where
  | spine_step (j : Nat) (hj : j + 1 ≤ DParam L) :
      JUp L (.spine j (by omega)) (.spine (j + 1) hj)
  | spine_to_word (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (hj8 : j ≠ 8)
      (w : Word L) (hlen : w.letters.length ≤ max 1 (j / hParam L)) :
      JUp L (.spine (j - 1) (by omega)) (.word j hj7 hjD w hlen)
  | word_to_top (hj7 : 7 ≤ DParam L - 1) (hjD : DParam L - 1 ≤ DParam L - 1)
      (w : Word L) (hlen : w.letters.length ≤ max 1 ((DParam L - 1) / hParam L)) :
      JUp L (.word (DParam L - 1) hj7 hjD w hlen) (.spine (DParam L) (Nat.le_refl _))
  | word_repeat (j : Nat) (hj7 : 7 ≤ j) (hjD : j + 1 ≤ DParam L - 1)
      (w : Word L) (hlen₁ : w.letters.length ≤ max 1 (j / hParam L))
      (hlen₂ : w.letters.length ≤ max 1 ((j + 1) / hParam L)) :
      JUp L (.word j hj7 (by omega) w hlen₁) (.word (j + 1) (by omega) hjD w hlen₂)
  | word_insert (j : Nat) (hj7 : 7 ≤ j) (hjD : j + 1 ≤ DParam L - 1)
      (w₁ w₂ : Word L) (hlen₁ : w₁.letters.length ≤ max 1 (j / hParam L))
      (hlen₂ : w₂.letters.length ≤ max 1 ((j + 1) / hParam L))
      (hins : IsInsert w₁.letters w₂.letters) :
      JUp L (.word j hj7 (by omega) w₁ hlen₁) (.word (j + 1) (by omega) hjD w₂ hlen₂)

theorem JUp.rank_succ {L : Nat} {hL : 4 ≤ L} {u v : JVert L} (h : JUp L u v) :
    v.rank = u.rank + 1 := by
  cases h with
  | spine_step _ _ => rfl
  | spine_to_word j hj7 _ _ _ _ => simp only [JVert.rank]; omega
  | word_to_top _ _ _ _ =>
    simp only [JVert.rank]
    have hD := DParam_ge hL
    have hh := hParam_ge hL
    omega
  | word_repeat _ _ _ _ _ _ => rfl
  | word_insert _ _ _ _ _ _ _ _ => rfl

/-- Undirected adjacency of `J(L)`. -/
def JAdj (L : Nat) (u v : JVert L) : Prop :=
  JUp L u v ∨ JUp L v u

/-- Helper: valid word vertices at a fixed rank `j` (`7 ≤ j ≤ D - 1`). -/
def wordsAtRank {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) :
    List (Word L) → List (JVert L)
  | [] => []
  | w :: rest =>
    if hlen : w.letters.length ≤ max 1 (j / hParam L) then
      JVert.word j hj7 hjD w hlen :: wordsAtRank j hj7 hjD rest
    else
      wordsAtRank j hj7 hjD rest

theorem wordsAtRank_length_le {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1)
    (ws : List (Word L)) : (wordsAtRank j hj7 hjD ws).length ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w rest ih =>
    simp only [wordsAtRank, List.length_cons]
    split
    · simp only [List.length_cons]; omega
    · omega

theorem mem_wordsAtRank_iff {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1)
    (ws : List (Word L)) (v : JVert L) :
    v ∈ wordsAtRank j hj7 hjD ws ↔
      ∃ (w : Word L) (hlen : w.letters.length ≤ max 1 (j / hParam L)),
        w ∈ ws ∧ v = JVert.word j hj7 hjD w hlen := by
  induction ws with
  | nil => simp [wordsAtRank]
  | cons w rest ih =>
    simp only [wordsAtRank]
    split
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨w', hlen', hw', rfl⟩)
        · exact ⟨w, ‹_›, Or.inl rfl, rfl⟩
        · exact ⟨w', hlen', Or.inr hw', rfl⟩
      · rintro ⟨w', hlen', rfl | hw', rfl⟩
        · left; rfl
        · right; exact ⟨w', hlen', hw', rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨w', hlen', hw', rfl⟩
        exact ⟨w', hlen', List.Mem.tail w hw', rfl⟩
      · rintro ⟨w', hlen', hw', rfl⟩
        cases hw' with
        | head => exact absurd hlen' ‹_›
        | tail _ hmem => exact ⟨w', hlen', hmem, rfl⟩

theorem wordsAtRank_nodup {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1)
    {ws : List (Word L)} (h : ws.Nodup) : (wordsAtRank j hj7 hjD ws).Nodup := by
  induction ws with
  | nil => simp [wordsAtRank]
  | cons w rest ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨hw, hrest⟩
    simp only [wordsAtRank]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hmem
      rw [mem_wordsAtRank_iff] at hmem
      rcases hmem with ⟨w', _, hw', heq⟩
      cases heq
      exact hw hw'
    · exact ih hrest

/-- All spine vertices `p_0 .. p_D`. -/
def allSpineVerts (L : Nat) : List (JVert L) :=
  (finList (DParam L + 1)).map (fun j => JVert.spine j.val (by omega))

/-- All word vertices across ranks `7 .. D - 1`. -/
def allWordVerts (L : Nat) : List (JVert L) :=
  (finList (DParam L)).flatMap (fun j =>
    if hj7 : 7 ≤ j.val then
      wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)
    else [])

/-- Complete duplicate-free vertex enumeration of `J(L)`. -/
def allJVerts (L : Nat) : List (JVert L) :=
  allSpineVerts L ++ allWordVerts L

theorem allSpineVerts_nodup (L : Nat) : (allSpineVerts L).Nodup := by
  unfold allSpineVerts
  exact nodup_map_inj (f := fun j : Fin (DParam L + 1) => JVert.spine j.val (by omega))
    (fun a b hab => Fin.ext (congrArg JVert.rank hab)) (finList_nodup _)

theorem allWordVerts_nodup (L : Nat) : (allWordVerts L).Nodup := by
  unfold allWordVerts
  have aux : ∀ (js : List (Fin (DParam L))), js.Nodup →
      (js.flatMap (fun j =>
        if hj7 : 7 ≤ j.val then
          wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)
        else [])).Nodup := by
    intro js hjs
    induction js with
    | nil => simp
    | cons j t ih =>
      rw [List.nodup_cons] at hjs
      rcases hjs with ⟨hj, ht⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih ht, ?_⟩
      · split
        · exact wordsAtRank_nodup _ _ _ (allWords_nodup L)
        · simp
      · intro x hx y hy hxy
        subst hxy
        split at hx
        · rw [mem_wordsAtRank_iff] at hx
          rcases hx with ⟨w₁, _, _, rfl⟩
          rw [List.mem_flatMap] at hy
          rcases hy with ⟨j₂, hj₂, hmem⟩
          split at hmem
          · rw [mem_wordsAtRank_iff] at hmem
            rcases hmem with ⟨w₂, _, _, heq⟩
            have hjeq : j₂ = j := Fin.ext (congrArg JVert.rank heq).symm
            exact hj (hjeq ▸ hj₂)
          · cases hmem
        · cases hx
  exact aux (finList (DParam L)) (finList_nodup _)

theorem allJVerts_nodup (L : Nat) : (allJVerts L).Nodup := by
  unfold allJVerts
  rw [List.nodup_append]
  refine ⟨allSpineVerts_nodup L, allWordVerts_nodup L, ?_⟩
  intro x hx y hy hxy
  subst hxy
  unfold allSpineVerts at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨j, _, rfl⟩
  unfold allWordVerts at hy
  rw [List.mem_flatMap] at hy
  rcases hy with ⟨k, _, hmem⟩
  split at hmem
  · rw [mem_wordsAtRank_iff] at hmem
    rcases hmem with ⟨_, _, _, heq⟩
    cases heq
  · cases hmem

theorem mem_allJVerts {L : Nat} (hL : 4 ≤ L) (v : JVert L) : v ∈ allJVerts L := by
  unfold allJVerts
  rw [List.mem_append]
  cases v with
  | spine j hj =>
    left
    unfold allSpineVerts
    rw [List.mem_map]
    exact ⟨⟨j, by omega⟩, mem_finList _, rfl⟩
  | word j hj7 hjD w hlen =>
    right
    unfold allWordVerts
    rw [List.mem_flatMap]
    have hD := DParam_ge hL
    have hh := hParam_ge hL
    have hjlt : j < DParam L := by omega
    refine ⟨⟨j, hjlt⟩, mem_finList _, ?_⟩
    simp only [hj7, dite_true]
    rw [mem_wordsAtRank_iff]
    exact ⟨w, hlen, mem_allWords (by omega) w, rfl⟩

/-- Bound on total number of word vertices: `(allWordVerts L).length ≤ D * m^(m + 1)`. -/
theorem allWordVerts_length_le {L : Nat} (hL : 4 ≤ L) :
    (allWordVerts L).length ≤ DParam L * (mParam L) ^ (mParam L + 1) := by
  unfold allWordVerts
  rw [← total_const_one, total_flatMap]
  have hle : BipartiteBalance.total (finList (DParam L)) (fun j =>
      BipartiteBalance.total (if hj7 : 7 ≤ j.val then wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L) else [])
        (fun _ => 1)) ≤
      BipartiteBalance.total (finList (DParam L)) (fun _ => 1 * (mParam L) ^ (mParam L + 1)) := by
    apply total_le_total
    intro j _
    rw [Nat.one_mul]
    split
    · rw [total_const_one]
      exact Nat.le_trans (wordsAtRank_length_le _ _ _ _) (allWords_length_le hL)
    · rw [total_nil]; exact Nat.zero_le _
  rw [total_scale_right, total_const_one, finList_length] at hle
  exact hle

/-- The finite simple undirected word-insertion graph `J(L)`. -/
def JGraph (L : Nat) (hL : 4 ≤ L) : Graph (JVert L) where
  verts := allJVerts L
  nodup := allJVerts_nodup L
  complete := mem_allJVerts hL
  adj := JAdj L
  irrefl := by
    intro v h
    rcases h with hup | hup <;> { have hr := JUp.rank_succ (hL := hL) hup; omega }
  symm := fun h => h.symm

theorem JGraph_rank_valid {L : Nat} (hL : 4 ≤ L) :
    ValidRank (JGraph L hL) JVert.rank := by
  intro u v h
  rcases h with hup | hdn
  · exact Or.inl (JUp.rank_succ (hL := hL) hup)
  · exact Or.inr (JUp.rank_succ (hL := hL) hdn)

theorem JGraph_bipartite {L : Nat} (hL : 4 ≤ L) : Bipartite (JGraph L hL) := by
  refine ⟨fun v => decide (v.rank % 2 = 0), ?_⟩
  intro u v h
  rcases JGraph_rank_valid hL u v h with hup | hdn
  · intro heq
    by_cases hu : u.rank % 2 = 0
    · have hv : ¬ (v.rank % 2 = 0) := by omega
      simp [hu, hv] at heq
    · have hv : v.rank % 2 = 0 := by omega
      simp [hu, hv] at heq
  · intro heq
    by_cases hv : v.rank % 2 = 0
    · have hu : ¬ (u.rank % 2 = 0) := by omega
      simp [hu, hv] at heq
    · have hu : u.rank % 2 = 0 := by omega
      simp [hu, hv] at heq

/-! ## 7. Connectivity, Single-Letter Ranks 7–9, Degree-2 Centers, Letter Persistence, and Insertion Paths -/

/-- Helper constructors for spine and single-letter word vertices. -/
def spineV {L : Nat} (j : Nat) (hj : j ≤ DParam L) : JVert L := JVert.spine j hj
def p0 (L : Nat) : JVert L := JVert.spine 0 (Nat.zero_le _)
def pD (L : Nat) : JVert L := JVert.spine (DParam L) (Nat.le_refl _)

def singleWord {L : Nat} (a : Letter L) : Word L where
  letters := [a]
  ne_nil := by simp
  nodup := by simp
  dur_le := by
    simp only [wordDurNum, total_cons, total_nil, Nat.add_zero, durNum, BParam]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem JVert.word_eq_cast {L : Nat} {j₁ j₂ : Nat}
    {hj7₁ : 7 ≤ j₁} {hjD₁ : j₁ ≤ DParam L - 1} {w₁ : Word L} {hlen₁ : w₁.letters.length ≤ max 1 (j₁ / hParam L)}
    {hj7₂ : 7 ≤ j₂} {hjD₂ : j₂ ≤ DParam L - 1} {w₂ : Word L} {hlen₂ : w₂.letters.length ≤ max 1 (j₂ / hParam L)}
    (hj : j₁ = j₂) (hw : w₁ = w₂) :
    JVert.word j₁ hj7₁ hjD₁ w₁ hlen₁ = JVert.word j₂ hj7₂ hjD₂ w₂ hlen₂ := by
  subst hj; subst hw; rfl

theorem singleWord_len_le {L : Nat} (a : Letter L) (k : Nat) :
    (singleWord a).letters.length ≤ max 1 k :=
  Nat.le_max_left 1 k

def word7 {L : Nat} (hL : 4 ≤ L) (a : Letter L) : JVert L :=
  JVert.word 7 (Nat.le_refl 7)
    (by have := DParam_ge hL; have := hParam_ge hL; omega)
    (singleWord a) (singleWord_len_le a _)

def word8 {L : Nat} (hL : 4 ≤ L) (a : Letter L) : JVert L :=
  JVert.word 8 (by omega)
    (by have := DParam_ge hL; have := hParam_ge hL; omega)
    (singleWord a) (singleWord_len_le a _)

def word9 {L : Nat} (hL : 4 ≤ L) (a : Letter L) : JVert L :=
  JVert.word 9 (by omega)
    (by have := DParam_ge hL; have := hParam_ge hL; omega)
    (singleWord a) (singleWord_len_le a _)

/-- For `j < 2 * h`, `max 1 (j / h) = 1`, so any word vertex at rank `j < 2 * h` has length 1. -/
theorem word_len_one_of_lt_2h {L : Nat} {j : Nat} (hL : 4 ≤ L) (hj : j < 2 * hParam L)
    (w : Word L) (hlen : w.letters.length ≤ max 1 (j / hParam L)) :
    w.letters.length = 1 := by
  have hh := hParam_ge hL
  have hdiv_lt : j / hParam L < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hdiv : j / hParam L ≤ 1 := by omega
  have hmax : max 1 (j / hParam L) = 1 := by omega
  have hpos : 1 ≤ w.letters.length := by
    cases h : w.letters with
    | nil => exact absurd h w.ne_nil
    | cons _ _ => simp
  omega

/-- Exact neighborhood of `[8, a]`: ONLY `[7, a]` and `[9, a]`! -/
theorem rank8_adj_iff {L : Nat} (hL : 4 ≤ L) (a : Letter L) (v : JVert L) :
    JAdj L (word8 hL a) v ↔ v = word7 hL a ∨ v = word9 hL a := by
  have hh := hParam_ge hL
  have hD := DParam_ge hL
  constructor
  · intro hadj
    rcases hadj with hup | hdn
    · generalize hu : word8 hL a = u at hup
      cases hup with
      | spine_step _ _ => cases hu
      | spine_to_word _ _ _ _ _ _ => cases hu
      | word_to_top hj7 hjD w hlen =>
        have hr := congrArg JVert.rank hu
        simp only [word8, JVert.rank] at hr
        omega
      | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
        cases hu
        right; rfl
      | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
        cases hu
        have hlen2 := word_len_one_of_lt_2h hL (by omega) w₂ hlen₂
        have hinslen := hins.length_eq
        simp [singleWord] at hinslen
        omega
    · generalize hu : word8 hL a = u at hdn
      cases hdn with
      | spine_step _ _ => cases hu
      | spine_to_word j hj7 hjD hj8 w hlen =>
        have hr := congrArg JVert.rank hu
        simp only [word8, JVert.rank] at hr
        exact absurd hr.symm hj8
      | word_to_top _ _ _ _ => cases hu
      | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
        have hj : j = 7 := by
          have hr := congrArg JVert.rank hu
          simp only [word8, JVert.rank] at hr
          omega
        subst hj
        cases hu
        left; rfl
      | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
        have hw2 : w₂ = singleWord a := by
          cases hu; rfl
        have hpos : 1 ≤ w₁.letters.length := by
          cases h : w₁.letters with
          | nil => exact absurd h w₁.ne_nil
          | cons _ _ => simp
        have hinslen := hins.length_eq
        rw [hw2] at hinslen
        simp only [singleWord, List.length_singleton] at hinslen
        omega
  · rintro (rfl | rfl)
    · right
      exact JUp.word_repeat 7 (Nat.le_refl 7)
        (by omega) (singleWord a)
        (singleWord_len_le a _) (singleWord_len_le a _)
    · left
      exact JUp.word_repeat 8 (by omega)
        (by omega) (singleWord a)
        (singleWord_len_le a _) (singleWord_len_le a _)

/-- Walk along the spine between any two spine ranks `j₁ ≤ j₂`. -/
theorem spine_walk_le {L : Nat} (hL : 4 ≤ L) {j₁ j₂ : Nat} (hle : j₁ ≤ j₂) (hj₂ : j₂ ≤ DParam L) :
    Walk (JGraph L hL) (JVert.spine j₁ (Nat.le_trans hle hj₂)) (JVert.spine j₂ hj₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact Walk.refl _
  | succ r ih =>
    have hstep : Walk (JGraph L hL)
        (JVert.spine (j₁ + r) (by omega)) (JVert.spine (j₁ + r + 1) hj₂) :=
      Walk.step (Or.inl (JUp.spine_step (j₁ + r) hj₂)) (Walk.refl _)
    exact (ih (by omega) (by omega)).trans hstep

/-- Every vertex of `J(L)` has a walk from `p_0`, hence `J(L)` is connected! -/
theorem JGraph_connected {L : Nat} (hL : 4 ≤ L) : Connected (JGraph L hL) := by
  have hfrom0 : ∀ v : JVert L, Walk (JGraph L hL) (p0 L) v := by
    intro v
    cases v with
    | spine j hj => exact spine_walk_le hL (Nat.zero_le j) hj
    | word j hj7 hjD w hlen =>
      by_cases hj8 : j = 8
      · subst hj8
        have hlen1 := word_len_one_of_lt_2h hL (by have := hParam_ge hL; omega) w hlen
        cases hwl : w.letters with
        | nil => exact absurd hwl w.ne_nil
        | cons a t =>
          cases t with
          | cons _ _ => simp [hwl] at hlen1
          | nil =>
            have hweq : w = singleWord a := Word.ext hwl
            subst hweq
            have h1 := spine_walk_le hL (j₁ := 0) (j₂ := 6) (by omega)
              (by have := DParam_ge hL; have := hParam_ge hL; omega)
            have h2 : Walk (JGraph L hL) (JVert.spine 6 (by have := DParam_ge hL; have := hParam_ge hL; omega))
                (word7 hL a) :=
              Walk.step (Or.inl (JUp.spine_to_word 7 (Nat.le_refl 7)
                (by have := DParam_ge hL; have := hParam_ge hL; omega) (by omega)
                (singleWord a) (singleWord_len_le a _))) (Walk.refl _)
            have h3 : Walk (JGraph L hL) (word7 hL a) (JVert.word 8 hj7 hjD (singleWord a) hlen) :=
              Walk.step (Or.inl (JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a)
                (singleWord_len_le a _) hlen)) (Walk.refl _)
            exact (h1.trans h2).trans h3
      · have h1 := spine_walk_le hL (j₁ := 0) (j₂ := j - 1) (by omega) (by omega)
        have h2 : Walk (JGraph L hL) (JVert.spine (j - 1) (by omega)) (JVert.word j hj7 hjD w hlen) :=
          Walk.step (Or.inl (JUp.spine_to_word j hj7 hjD hj8 w hlen)) (Walk.refl _)
        exact h1.trans h2
  intro u v
  exact (hfrom0 u).symm.trans (hfrom0 v)

/-- Strictly increasing path in `J(L)` (0 or more `JUp` steps). -/
inductive JUpPath (L : Nat) : JVert L → JVert L → Prop where
  | refl (v : JVert L) : JUpPath L v v
  | step {u v w : JVert L} : JUp L u v → JUpPath L v w → JUpPath L u w

theorem JUpPath.trans {L : Nat} {u v w : JVert L}
    (h1 : JUpPath L u v) (h2 : JUpPath L v w) : JUpPath L u w := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact JUpPath.step hs (ih h2)

theorem JUpPath.rank_le {L : Nat} (hL : 4 ≤ L) {u v : JVert L} (h : JUpPath L u v) :
    u.rank ≤ v.rank := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih =>
    have hr := JUp.rank_succ (hL := hL) hs
    omega

/-- Letter persistence along increasing paths staying strictly below rank `D`:
    starting at any word vertex `[j₀, w₀]`, any vertex `v` reachable by `JUpPath`
    with `v.rank < D` is a word vertex `[j, w]` carrying every letter of `w₀`! -/
theorem letter_persistence {L : Nat} (hL : 4 ≤ L) {u v : JVert L} (hp : JUpPath L u v) :
    ∀ {j₀ hj7₀ hjD₀ w₀ hlen₀}, u = JVert.word j₀ hj7₀ hjD₀ w₀ hlen₀ →
    v.rank < DParam L →
    ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen ∧
      ∀ a ∈ w₀.letters, a ∈ w.letters := by
  induction hp with
  | refl x =>
    intro j₀ hj7₀ hjD₀ w₀ hlen₀ heq _
    exact ⟨j₀, hj7₀, hjD₀, w₀, hlen₀, heq, fun a ha => ha⟩
  | @step x y z hxy hyz ih =>
    intro j₀ hj7₀ hjD₀ w₀ hlen₀ hxeq hzlt
    subst hxeq
    cases hxy with
    | word_to_top _ _ _ _ =>
      have hle := JUpPath.rank_le hL hyz
      have htop : (JVert.spine (DParam L) (Nat.le_refl _)).rank = DParam L := rfl
      rw [htop] at hle
      omega
    | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
      exact ih rfl hzlt
    | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
      rcases ih rfl hzlt with ⟨jf, hj7f, hjDf, wf, hlenf, hz_eq, hsub⟩
      exact ⟨jf, hj7f, hjDf, wf, hlenf, hz_eq, fun a ha => hsub a (hins.mem_subset a ha)⟩

/-- Repeating a word upward along `JUpPath` from rank `j₁` to `j₂` (`j₁ ≤ j₂ ≤ D - 1`). -/
theorem word_repeat_path {L : Nat} {j₁ j₂ : Nat}
    (hj7 : 7 ≤ j₁) (hle : j₁ ≤ j₂) (hjD : j₂ ≤ DParam L - 1)
    (w : Word L) (hlen₁ : w.letters.length ≤ max 1 (j₁ / hParam L)) :
    ∃ hlen₂, JUpPath L (JVert.word j₁ hj7 (by omega) w hlen₁)
                       (JVert.word j₂ (by omega) hjD w hlen₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact ⟨hlen₁, JUpPath.refl _⟩
  | succ r ih =>
    rcases ih (by omega) (by omega) with ⟨hlen_r, hp⟩
    have hdiv : (j₁ + r) / hParam L ≤ (j₁ + r + 1) / hParam L :=
      Nat.div_le_div_right (by omega)
    have hlen_next : w.letters.length ≤ max 1 ((j₁ + r + 1) / hParam L) := by omega
    exact ⟨hlen_next, hp.trans (JUpPath.step
      (JUp.word_repeat (j₁ + r) (by omega) hjD w hlen_r hlen_next) (JUpPath.refl _))⟩

/-- Inserting the remaining letters of a valid word `w` one per step starting from `[m*h, [a]]`
    (for any `a ∈ w.letters`) yields a `JUpPath` to `[m*h + |w| - 1, w]`! -/
theorem word_insert_from_single {L : Nat} (hL : 4 ≤ L) (w : Word L) {a : Letter L}
    (ha : a ∈ w.letters) :
    let j0 := mParam L * hParam L
    let jf := j0 + (w.letters.length - 1)
    ∃ (hj7₀ : 7 ≤ j0) (hjD₀ : j0 ≤ DParam L - 1)
      (hlen₀ : (singleWord a).letters.length ≤ max 1 (j0 / hParam L))
      (hj7f : 7 ≤ jf) (hjDf : jf ≤ DParam L - 1)
      (hlenf : w.letters.length ≤ max 1 (jf / hParam L)),
      JUpPath L (JVert.word j0 hj7₀ hjD₀ (singleWord a) hlen₀)
                (JVert.word jf hj7f hjDf w hlenf) := by
  have hm := mParam_ge_eight hL
  have hh := hParam_ge hL
  have hD := DParam_ge hL
  have hwlen : w.letters.length ≤ mParam L := w.length_le_m (by omega)
  have hj0_ge : 7 ≤ mParam L * hParam L := by
    have : 8 * 256 ≤ mParam L * hParam L := Nat.mul_le_mul hm hh
    omega
  have hjf_le : mParam L * hParam L + (w.letters.length - 1) ≤ DParam L - 1 := by
    have hD_eq : DParam L = mParam L * hParam L + 3 * hParam L := by
      unfold DParam; exact Nat.add_mul (mParam L) 3 (hParam L)
    have hwm_lt : w.letters.length ≤ hParam L := by
      have hsq : mParam L ≤ mParam L * mParam L := Nat.le_mul_self (mParam L)
      unfold hParam; rw [Nat.pow_two]; omega
    omega
  -- Prove by induction on `n = pre.length + post.length` for `pre ++ a :: post = w.letters`:
  -- we build a `JUpPath` from `[m*h, [a]]` to `[m*h + cur.length - 1, cur]` for any sublist `cur` of `w` containing `a`.
  -- Specifically, insert `pre` in reverse at the front, then `post` at the back!
  rcases List.append_of_mem ha with ⟨pre, post, hw_eq⟩
  -- Helper: any sublist of `w.letters` that is nonempty and `Nodup` has `wordDurNum ≤ BParam L`.
  have sub_dur : ∀ (xs : List (Letter L)), xs.Nodup → (∀ x ∈ xs, x ∈ w.letters) →
      wordDurNum xs ≤ BParam L := by
    intro xs hxn hsub
    have hle : wordDurNum xs ≤ wordDurNum w.letters := by
      -- sum over xs ≤ sum over w.letters since both Nodup and xs ⊆ w.letters
      have aux : ∀ (us vs : List (Letter L)), us.Nodup → vs.Nodup → (∀ u ∈ us, u ∈ vs) →
          BipartiteBalance.total us durNum ≤ BipartiteBalance.total vs durNum := by
        intro us vs hus hvs hsub'
        induction us generalizing vs with
        | nil => exact Nat.zero_le _
        | cons u ur ih =>
          rw [List.nodup_cons] at hus
          rcases hus with ⟨hu_not, hur_nodup⟩
          have hu_in : u ∈ vs := hsub' u (List.Mem.head ur)
          rcases List.append_of_mem hu_in with ⟨v1, v2, rfl⟩
          have hvs' : (v1 ++ v2).Nodup := by
            rw [List.nodup_append] at hvs ⊢
            rcases hvs with ⟨hv1, hv2u, hdisj⟩
            rw [List.nodup_cons] at hv2u
            refine ⟨hv1, hv2u.2, fun x hx y hy => hdisj x hx y (List.Mem.tail u hy)⟩
          have hur_sub : ∀ x ∈ ur, x ∈ v1 ++ v2 := by
            intro x hx
            have hxin := hsub' x (List.Mem.tail u hx)
            rw [List.mem_append, List.mem_cons] at hxin
            rw [List.mem_append]
            rcases hxin with h1 | rfl | h2
            · exact Or.inl h1
            · exact absurd hx hu_not
            · exact Or.inr h2
          have hrec := ih (v1 ++ v2) hur_nodup hvs' hur_sub
          rw [total_cons, total_append, total_cons]
          rw [total_append] at hrec
          omega
      exact aux xs w.letters hxn w.nodup hsub
    exact Nat.le_trans hle w.dur_le
  -- Helper: any nonempty sublist `cur` of `w.letters` has valid `hlen` at rank `m*h + k`.
  have div_ge_m : ∀ k, mParam L ≤ (mParam L * hParam L + k) / hParam L := by
    intro k
    have hhpos : 0 < hParam L := by omega
    have h1 : mParam L * hParam L ≤ mParam L * hParam L + k := Nat.le_add_right _ _
    have h2 : (mParam L * hParam L) / hParam L = mParam L := Nat.mul_div_cancel (mParam L) hhpos
    have h3 : (mParam L * hParam L) / hParam L ≤ (mParam L * hParam L + k) / hParam L :=
      Nat.div_le_div_right h1
    omega
  -- Helper: any nonempty duplicate-free list `xs` contained in `w.letters` forms a valid `Word L`
  -- of length `≤ mParam L`, hence valid at any rank `j ≥ mParam L * hParam L`.
  have mkSubWord : ∀ (xs : List (Letter L)), xs ≠ [] → xs.Nodup → (∀ x ∈ xs, x ∈ w.letters) →
      ∃ w' : Word L, w'.letters = xs := by
    intro xs hne hnd hsub
    exact ⟨Word.mk xs hne hnd (sub_dur xs hnd hsub), rfl⟩
  have sub_len_le_m : ∀ (xs : List (Letter L)), xs.Nodup → (∀ x ∈ xs, x ∈ w.letters) →
      xs.length ≤ mParam L := by
    intro xs hnd hsub
    have hdur := sub_dur xs hnd hsub
    have h1 : xs.length ≤ wordDurNum xs := by
      rw [← total_const_one]
      exact total_le_total xs (fun _ => 1) durNum (fun x _ => durNum_pos x)
    have h2 : xs.length ≤ BParam L := Nat.le_trans h1 hdur
    unfold BParam mParam at *
    have hpow := two_pow_pred_double (show 1 ≤ L by omega)
    have hp := two_pow_pos (L - 1)
    omega
  -- Lemma A: Prepend elements of `p` onto `cur` (starting at `[m*h, cur]`)
  have hprepend : ∀ (p cur : List (Letter L)) (w_cur : Word L),
      w_cur.letters = cur →
      (p ++ cur).Nodup →
      (∀ x ∈ p ++ cur, x ∈ w.letters) →
      ∀ (j : Nat) (hj0 : mParam L * hParam L ≤ j) (hjD : j + p.length ≤ DParam L - 1)
        (hlen_cur : w_cur.letters.length ≤ max 1 (j / hParam L)),
      ∃ (w_res : Word L) (hlen_res : w_res.letters.length ≤ max 1 ((j + p.length) / hParam L)),
        w_res.letters = p ++ cur ∧
        JUpPath L (JVert.word j (by omega) (by omega) w_cur hlen_cur)
                  (JVert.word (j + p.length) (by omega) hjD w_res hlen_res) := by
    intro p
    induction p with
    | nil =>
      intro cur w_cur hcur _ _ j hj0 hjD hlen_cur
      exact ⟨w_cur, hlen_cur, hcur, JUpPath.refl _⟩
    | cons x rest ih =>
      intro cur w_cur hcur hnd hsub j hj0 hjD hlen_cur
      rw [List.cons_append, List.nodup_cons] at hnd
      have hsub_rest : ∀ y ∈ rest ++ cur, y ∈ w.letters :=
        fun y hy => hsub y (List.Mem.tail x hy)
      rcases ih cur w_cur hcur hnd.2 hsub_rest j hj0 (by simp at hjD; omega) hlen_cur with
        ⟨w_mid, hlen_mid, hmid_eq, hpath_mid⟩
      have hne_res : x :: (rest ++ cur) ≠ [] := by simp
      have hnd_res : (x :: (rest ++ cur)).Nodup := List.nodup_cons.mpr hnd
      rcases mkSubWord (x :: (rest ++ cur)) hne_res hnd_res hsub with ⟨w_res, hres_eq⟩
      have hres_len : w_res.letters.length ≤ mParam L := by
        rw [hres_eq]; exact sub_len_le_m _ hnd_res hsub
      have hdiv_ge : mParam L ≤ (j + (x :: rest).length) / hParam L := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj0
        have := div_ge_m (k + (x :: rest).length)
        have heq : mParam L * hParam L + k + (x :: rest).length = mParam L * hParam L + (k + (x :: rest).length) := by omega
        rw [heq]; exact this
      have hlen_res : w_res.letters.length ≤ max 1 ((j + (x :: rest).length) / hParam L) := by omega
      have hins : IsInsert w_mid.letters w_res.letters := by
        refine ⟨[], rest ++ cur, x, ?_, ?_⟩
        · simpa using hmid_eq
        · simpa using hres_eq
      have hidx : (j + rest.length) + 1 = j + (x :: rest).length := by simp; omega
      have hstep : JUp L
          (JVert.word (j + rest.length) (by omega) (by simp at hjD; omega) w_mid hlen_mid)
          (JVert.word (j + (x :: rest).length) (by omega) hjD w_res hlen_res) := by
        have hstep0 : JUp L
            (JVert.word (j + rest.length) (by omega) (by simp at hjD; omega) w_mid hlen_mid)
            (JVert.word ((j + rest.length) + 1) (by omega) (by omega) w_res (by rw [hidx]; exact hlen_res)) :=
          JUp.word_insert (j + rest.length) (by omega) (by omega)
            w_mid w_res hlen_mid (by rw [hidx]; exact hlen_res) hins
        have heqV := JVert.word_eq_cast (L := L)
          (hj7₁ := by omega) (hjD₁ := by omega) (hlen₁ := by rw [hidx]; exact hlen_res)
          (hj7₂ := by omega) (hjD₂ := hjD) (hlen₂ := hlen_res) hidx rfl
        rw [← heqV]
        exact hstep0
      exact ⟨w_res, hlen_res, hres_eq, hpath_mid.trans (JUpPath.step hstep (JUpPath.refl _))⟩
  -- Lemma B: Append elements of `q` onto `cur` (starting at rank `j ≥ m*h`)
  have happend : ∀ (q cur : List (Letter L)) (w_cur : Word L),
      w_cur.letters = cur →
      (cur ++ q).Nodup →
      (∀ x ∈ cur ++ q, x ∈ w.letters) →
      ∀ (j : Nat) (hj0 : mParam L * hParam L ≤ j) (hjD : j + q.length ≤ DParam L - 1)
        (hlen_cur : w_cur.letters.length ≤ max 1 (j / hParam L)),
      ∃ (w_res : Word L) (hlen_res : w_res.letters.length ≤ max 1 ((j + q.length) / hParam L)),
        w_res.letters = cur ++ q ∧
        JUpPath L (JVert.word j (by omega) (by omega) w_cur hlen_cur)
                  (JVert.word (j + q.length) (by omega) hjD w_res hlen_res) := by
    intro q
    induction q with
    | nil =>
      intro cur w_cur hcur _ _ j hj0 hjD hlen_cur
      simp only [List.append_nil, List.length_nil, Nat.add_zero]
      exact ⟨w_cur, hlen_cur, hcur, JUpPath.refl _⟩
    | cons x rest ih =>
      intro cur w_cur hcur hnd hsub j hj0 hjD hlen_cur
      have hcurx_eq : (cur ++ [x]) ++ rest = cur ++ x :: rest := by simp [List.append_assoc]
      have hnd_cx : (cur ++ [x]).Nodup := by
        have h := hnd; rw [← hcurx_eq, List.nodup_append] at h; exact h.1
      have hsub_cx : ∀ y ∈ cur ++ [x], y ∈ w.letters := by
        intro y hy; apply hsub; rw [← hcurx_eq, List.mem_append]; exact Or.inl hy
      have hne_cx : cur ++ [x] ≠ [] := by simp
      rcases mkSubWord (cur ++ [x]) hne_cx hnd_cx hsub_cx with ⟨w_next, hnext_eq⟩
      have hnext_len : w_next.letters.length ≤ mParam L := by
        rw [hnext_eq]; exact sub_len_le_m _ hnd_cx hsub_cx
      have hdiv_ge : mParam L ≤ (j + 1) / hParam L := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj0
        have := div_ge_m (k + 1)
        have heq : mParam L * hParam L + k + 1 = mParam L * hParam L + (k + 1) := by omega
        rw [heq]; exact this
      have hlen_next : w_next.letters.length ≤ max 1 ((j + 1) / hParam L) := by omega
      have hins : IsInsert w_cur.letters w_next.letters := by
        refine ⟨cur, [], x, ?_, ?_⟩
        · simpa using hcur
        · simpa using hnext_eq
      have hstep : JUp L
          (JVert.word j (by omega) (by simp at hjD; omega) w_cur hlen_cur)
          (JVert.word (j + 1) (by omega) (by simp at hjD; omega) w_next hlen_next) :=
        JUp.word_insert j (by omega) (by simp at hjD; omega) w_cur w_next hlen_cur hlen_next hins
      have hidx : (j + 1) + rest.length = j + (x :: rest).length := by simp; omega
      rcases ih (cur ++ [x]) w_next hnext_eq (hcurx_eq ▸ hnd) (fun y hy => hsub y (hcurx_eq ▸ hy))
          (j + 1) (by omega) (by omega) hlen_next with
        ⟨w_res, hlen_res, hres_eq, hpath_rest⟩
      refine ⟨w_res, by rw [← hidx]; exact hlen_res, by rw [hres_eq, hcurx_eq], ?_⟩
      have heqV := JVert.word_eq_cast (L := L)
        (hj7₁ := by omega) (hjD₁ := by omega) (hlen₁ := hlen_res)
        (hj7₂ := by omega) (hjD₂ := hjD) (hlen₂ := by rw [← hidx]; exact hlen_res) hidx rfl
      rw [← heqV]
      exact JUpPath.step hstep hpath_rest
  -- Combine Lemma A (prepend `pre` to `[a]`) and Lemma B (append `post` to `pre ++ [a]`)!
  have hpre_nd : (pre ++ [a]).Nodup := by
    have h : (pre ++ [a]) ++ post = w.letters := by simp [hw_eq, List.append_assoc]
    have hnd := w.nodup; rw [← h, List.nodup_append] at hnd; exact hnd.1
  have hpre_sub : ∀ x ∈ pre ++ [a], x ∈ w.letters := by
    intro x hx
    rw [hw_eq, List.mem_append, List.mem_cons]
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inl rfl)
  have hlen_tot : w.letters.length - 1 = pre.length + post.length := by
    rw [hw_eq, List.length_append, List.length_cons]; omega
  rcases hprepend pre [a] (singleWord a) rfl hpre_nd hpre_sub
      (mParam L * hParam L) (Nat.le_refl _) (by omega) (singleWord_len_le a _) with
    ⟨w_mid, hlen_mid, hmid_eq, hpath1⟩
  have hfull_eq : (pre ++ [a]) ++ post = w.letters := by simp [hw_eq, List.append_assoc]
  rcases happend post (pre ++ [a]) w_mid hmid_eq (hfull_eq ▸ w.nodup) (fun x hx => hfull_eq ▸ hx)
      (mParam L * hParam L + pre.length) (by omega) (by omega) hlen_mid with
    ⟨w_res, hlen_res, hres_eq, hpath2⟩
  have hw_res_eq : w_res = w := Word.ext (by rw [hres_eq, hfull_eq])
  have hrank_eq : mParam L * hParam L + pre.length + post.length =
                  mParam L * hParam L + (w.letters.length - 1) := by omega
  have hlen_final : w.letters.length ≤ max 1 ((mParam L * hParam L + (w.letters.length - 1)) / hParam L) := by
    rw [← hrank_eq, ← hw_res_eq]; exact hlen_res
  refine ⟨hj0_ge, by omega, singleWord_len_le a _, by omega, hjf_le, hlen_final, ?_⟩
  have heqV := JVert.word_eq_cast (L := L)
    (hj7₁ := by omega) (hjD₁ := by omega) (hlen₁ := hlen_res)
    (hj7₂ := by omega) (hjD₂ := hjf_le) (hlen₂ := hlen_final) hrank_eq hw_res_eq
  rw [← heqV]
  exact hpath1.trans hpath2

end BipartiteSquare
