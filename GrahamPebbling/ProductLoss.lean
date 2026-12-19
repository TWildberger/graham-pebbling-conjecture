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
# Product Unreachability on `J(L) □ J(L)` (`ProductLoss.lean`)
Core Lean 4.34.1 formalization.

Directly instantiates `BipartiteBalance.crossing_count`, `BipartiteBalance.arc_rate`,
`BipartiteBalance.balance_certificate`, and `BipartiteBalance.square_contradiction` from an arbitrary
hypothetical winning play on `Cart (JGraph L hL) (JGraph L hL)` for EVERY `L ≥ 2^21`.
-/

noncomputable section

abbrev PVert (L : Nat) := JVert L × JVert L

def prodRank {L : Nat} (p : PVert L) : Nat := p.1.rank + p.2.rank

theorem prodRank_valid {L : Nat} (hL : 4 ≤ L) :
    ValidRank (Cart (JGraph L hL) (JGraph L hL)) prodRank := by
  intro p q h
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · rcases JGraph_rank_valid hL p.2 q.2 h2 with hu | hd
    · left; unfold prodRank; rw [h1, hu]; omega
    · right; unfold prodRank; rw [h1, hd]; omega
  · rcases JGraph_rank_valid hL p.1 q.1 h1 with hu | hd
    · left; unfold prodRank; rw [h2, hu]; omega
    · right; unfold prodRank; rw [h2, hd]; omega

/-! ## 1. Complementary Centers, Board `X0`, Mass, and Initial Weight Bound -/

/-- A vertex `p = (u, v)` is a complementary center iff `u = [8, a]`, `v = [8, b]`, `Comp L a b`. -/
def isCenter {L : Nat} (hL : 4 ≤ L) (p : PVert L) : Prop :=
  ∃ a b : Letter L, Comp L a b ∧ p = (word8 hL a, word8 hL b)

def centerVert {L : Nat} (hL : 4 ≤ L) (a b : Letter L) : PVert L :=
  (word8 hL a, word8 hL b)

theorem word8_inj {L : Nat} {hL : 4 ≤ L} {a₁ a₂ : Letter L}
    (h : word8 hL a₁ = word8 hL a₂) : a₁ = a₂ := by
  unfold word8 at h
  cases h
  rfl

theorem centerVert_inj {L : Nat} {hL : 4 ≤ L} {a₁ b₁ a₂ b₂ : Letter L}
    (h : centerVert hL a₁ b₁ = centerVert hL a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold centerVert at h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  exact ⟨word8_inj h1, word8_inj h2⟩

theorem centerVert_rank {L : Nat} (hL : 4 ≤ L) (a b : Letter L) :
    prodRank (centerVert hL a b) = 16 := rfl

def P0Param (L : Nat) : Nat :=
  2 ^ (2 * DParam L) - 24 * UParam * BParam L - 1

/-- Key numerical inequalities for `L ≥ 2^21`:
    `24 * U * B ≤ 3 * L * B * U < 2^(2D - 3)` and `2 < P0`. -/
theorem L_ge_2pow21_bounds {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    4 ≤ L ∧
    24 * UParam < 3 * L ∧
    24 * UParam * BParam L ≤ 3 * (L * BParam L) * UParam ∧
    3 * (L * BParam L) * UParam < 2 ^ (2 * DParam L - 3) ∧
    24 * UParam * BParam L + 3 < 2 ^ (2 * DParam L) := by
  have h21 : 2 ^ 21 = 2097152 := rfl
  have hL4 : 4 ≤ L := by omega
  have hU : UParam = 65536 := rfl
  have h24U : 24 * UParam < 3 * L := by omega
  have h24_le : 24 * UParam * BParam L ≤ 3 * (L * BParam L) * UParam := by
    have h1 : 24 * UParam ≤ 3 * L * UParam := by
      have : 24 ≤ 3 * L := by omega
      exact Nat.mul_le_mul_right UParam this
    have h2 : 24 * UParam * BParam L ≤ (3 * L * UParam) * BParam L :=
      Nat.mul_le_mul_right (BParam L) h1
    have h3 : (3 * L * UParam) * BParam L = 3 * (L * BParam L) * UParam := by
      calc (3 * L * UParam) * BParam L
          = 3 * L * (UParam * BParam L) := Nat.mul_assoc _ _ _
        _ = 3 * L * (BParam L * UParam) := by rw [Nat.mul_comm UParam (BParam L)]
        _ = (3 * L * BParam L) * UParam := (Nat.mul_assoc _ _ _).symm
        _ = 3 * (L * BParam L) * UParam := by rw [Nat.mul_assoc 3 L (BParam L)]
    omega
  -- Show `3 * (L * B) * U < 2^(2D - 3)`:
  -- Note `L < 2^L`, `B = 2^(L-1) < 2^L`, `3 * U = 196608 < 2^18`,
  -- so `3 * L * B * U < 2^(18 + 2L)`. Meanwhile `2D - 3 ≥ 2 * (8 * 256) - 3` and `2L < 2^L - 1 = m < h < 2D - 3`.
  have hLB : L * BParam L < 2 ^ (2 * L) := by
    have hLlt : L < 2 ^ L := lt_two_pow L
    have hBle : BParam L ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < 2 ^ L := two_pow_pos L
    calc L * BParam L ≤ L * 2 ^ L := Nat.mul_le_mul_left L hBle
      _ < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_right hLlt hpos
      _ = 2 ^ (L + L) := (Nat.pow_add 2 L L).symm
      _ = 2 ^ (2 * L) := by congr 1; omega
  have h3U : 3 * UParam < 2 ^ 18 := by rw [hU]; decide
  have hprod_lt : 3 * (L * BParam L) * UParam < 2 ^ (18 + 2 * L) := by
    have hrew : 3 * (L * BParam L) * UParam = (3 * UParam) * (L * BParam L) := by
      rw [Nat.mul_comm (3 * (L * BParam L)) UParam, ← Nat.mul_assoc, Nat.mul_comm UParam 3, Nat.mul_assoc]
    rw [hrew, Nat.pow_add]
    have hpos : 0 < 2 ^ (2 * L) := two_pow_pos _
    calc (3 * UParam) * (L * BParam L)
        ≤ (3 * UParam) * 2 ^ (2 * L) := Nat.mul_le_mul_left _ (Nat.le_of_lt hLB)
      _ < 2 ^ 18 * 2 ^ (2 * L) := Nat.mul_lt_mul_of_pos_right h3U hpos
  have hexp : 18 + 2 * L ≤ 2 * DParam L - 3 := by
    have hLlt : L < 2 ^ L := lt_two_pow L
    have hm : L ≤ mParam L := by unfold mParam; omega
    have hh : mParam L ≤ hParam L := by
      have hsq : mParam L ≤ mParam L * mParam L := Nat.le_mul_self _
      unfold hParam; rw [Nat.pow_two]; omega
    have hD := DParam_ge hL4
    have hh256 := hParam_ge hL4
    omega
  have h3MU_lt : 3 * (L * BParam L) * UParam < 2 ^ (2 * DParam L - 3) :=
    Nat.lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right (by omega) hexp)
  have h2d_split : 2 ^ (2 * DParam L) = 8 * 2 ^ (2 * DParam L - 3) := by
    have hD := DParam_ge hL4
    have hh := hParam_ge hL4
    have heq : 2 * DParam L = (2 * DParam L - 3) + 3 := by omega
    rw [heq, Nat.pow_add, Nat.mul_comm]; rfl
  have hpos3 : 1 ≤ 2 ^ (2 * DParam L - 3) := two_pow_pos _
  exact ⟨hL4, h24U, h24_le, h3MU_lt, by omega⟩

/-- The explicit losing board `X0` on `J(L) □ J(L)`:
    `P0` pebbles at `(p0, p0)`, `3` pebbles at every complementary center `([8, a], [8, b])`, `0` elsewhere. -/
def X0 {L : Nat} (hL : 4 ≤ L) : Board (PVert L) := fun p =>
  if p = (p0 L, p0 L) then P0Param L
  else if @decide (isCenter hL p) (Classical.propDecidable _) then 3
  else 0

theorem p0_not_center {L : Nat} (hL : 4 ≤ L) : ¬ isCenter hL (p0 L, p0 L) := by
  rintro ⟨a, b, _, heq⟩
  have h1 := (Prod.mk.inj heq).1
  cases h1

theorem centerVert_ne_origin {L : Nat} (hL : 4 ≤ L) (a b : Letter L) :
    centerVert hL a b ≠ (p0 L, p0 L) := by
  intro heq
  have h1 := (Prod.mk.inj heq).1
  cases h1

theorem X0_at_origin {L : Nat} (hL : 4 ≤ L) : X0 hL (p0 L, p0 L) = P0Param L := by
  simp [X0]

theorem X0_at_center {L : Nat} (hL : 4 ≤ L) {a b : Letter L} (hcomp : Comp L a b) :
    X0 hL (centerVert hL a b) = 3 := by
  have hne : centerVert hL a b ≠ (p0 L, p0 L) := by
    intro h; have h1 := (Prod.mk.inj h).1; cases h1
  have hc : isCenter hL (centerVert hL a b) := ⟨a, b, hcomp, rfl⟩
  simp [X0, hne, hc]

theorem X0_zero_of_other {L : Nat} (hL : 4 ≤ L) {p : PVert L}
    (h1 : p ≠ (p0 L, p0 L)) (h2 : ¬ isCenter hL p) : X0 hL p = 0 := by
  simp [X0, h1, h2]

/-- Support property: every occupied vertex of `X0` holds `3` or `P0 > 2` pebbles (no 1 or 2). -/
theorem X0_support_no_one_two {L : Nat} (hL21 : 2 ^ 21 ≤ L) (p : PVert L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    X0 hL p = 0 ∨ X0 hL p = 3 ∨ 3 ≤ X0 hL p := by
  have hb := L_ge_2pow21_bounds hL21
  have hP0 : 3 ≤ P0Param L := by unfold P0Param; omega
  dsimp only
  unfold X0
  split
  · right; right; exact hP0
  · split
    · right; left; rfl
    · left; rfl

/-- Helper: summing a function supported only on complementary centers over `(Cart J J).verts`
    equals the double sum over `(allLetters L) × (allLetters L)`! -/
theorem total_over_centers {L : Nat} (hL : 4 ≤ L) (f : PVert L → Nat)
    (hzero : ∀ p, ¬ isCenter hL p → f p = 0) :
    BipartiteBalance.total (Cart (JGraph L hL) (JGraph L hL)).verts f =
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b then f (centerVert hL a b) else 0)) := by
  let G := Cart (JGraph L hL) (JGraph L hL)
  let pairs := (allLetters L).flatMap (fun a => (allLetters L).map (fun b => (a, b)))
  have hpairs_nodup : pairs.Nodup := by
    have aux : ∀ (l₁ l₂ : List (Letter L)), l₁.Nodup → l₂.Nodup →
        (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).Nodup := by
      intro l₁ l₂ h₁ h₂
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at h₁
        rcases h₁ with ⟨ha, ht⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj (fun x y hxy => (Prod.mk.inj hxy).2) h₂, ih ht, ?_⟩
        intro x hx y hy hxy; subst hxy
        rw [List.mem_map] at hx; rw [List.mem_flatMap] at hy
        rcases hx with ⟨b₁, _, rfl⟩
        rcases hy with ⟨a₂, ha₂, hm⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨b₂, _, hp⟩
        exact ha ((Prod.mk.inj hp).1 ▸ ha₂)
    exact aux (allLetters L) (allLetters L) (allLetters_nodup L) (allLetters_nodup L)
  let compPairs := pairs.filter (fun ab => decide (Comp L ab.1 ab.2))
  let centerList := compPairs.map (fun ab => centerVert hL ab.1 ab.2)
  have hcl_nodup : centerList.Nodup :=
    nodup_map_inj (fun p₁ p₂ hp => by
      have ⟨h1, h2⟩ := centerVert_inj hp
      exact Prod.ext h1 h2) (nodup_filter_list _ hpairs_nodup)
  -- Every center is in `centerList`, and every element of `centerList` is a center
  have hmem_cl : ∀ p, p ∈ centerList ↔ isCenter hL p := by
    intro p
    constructor
    · intro hp
      rw [List.mem_map] at hp
      rcases hp with ⟨⟨a, b⟩, hab, rfl⟩
      rw [List.mem_filter] at hab
      exact ⟨a, b, of_decide_eq_true hab.2, rfl⟩
    · rintro ⟨a, b, hcomp, rfl⟩
      rw [List.mem_map]
      refine ⟨(a, b), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, decide_eq_true hcomp⟩
      rw [List.mem_flatMap]
      exact ⟨a, mem_allLetters a, List.mem_map.mpr ⟨b, mem_allLetters b, rfl⟩⟩
  -- General permutation/subset sum equality: if `l₁, l₂` are Nodup, `l₂ ⊆ l₁`, and `f` vanishes off `l₂`,
  -- then `total l₁ f = total l₂ f`.
  have hsub_sum : ∀ (l₁ l₂ : List (PVert L)), l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₂, x ∈ l₁) → (∀ x ∈ l₁, x ∉ l₂ → f x = 0) →
      BipartiteBalance.total l₁ f = BipartiteBalance.total l₂ f := by
    intro l₁ l₂ h₁ h₂ hsub hz
    induction l₂ generalizing l₁ with
    | nil =>
      exact total_eq_zero_of_all_zero l₁ f (fun x hx => hz x hx (by simp))
    | cons c cs ih =>
      rw [List.nodup_cons] at h₂
      rcases h₂ with ⟨hc_not, hcs_nodup⟩
      have hsplit : BipartiteBalance.total l₁ f =
          BipartiteBalance.total l₁ (fun x => if x = c then f c else 0) +
          BipartiteBalance.total l₁ (fun x => if x = c then 0 else f x) := by
        rw [← total_add_fn]
        apply total_congr
        intro x _
        by_cases hxc : x = c
        · subst hxc; simp
        · simp [hxc]
      rw [hsplit, total_ite_eq h₁ (hsub c (List.Mem.head cs)) (f c), total_cons]
      -- Now match the rest on `l₁.filter (· ≠ c)`
      let l₁' := l₁.filter (fun x => decide (x ≠ c))
      have hfilt : BipartiteBalance.total l₁ (fun x => if x = c then 0 else f x) = BipartiteBalance.total l₁' f := by
        clear ih hsub hz h₁ hsplit
        induction l₁ with
        | nil => rfl
        | cons x xr ihx =>
          simp only [l₁', List.filter_cons, total_cons]
          by_cases hxc : x = c
          · have hne : ¬ (x ≠ c) := fun h => h hxc
            have hd' : decide (x ≠ c) = false := decide_eq_false hne
            rw [hd']
            simp only [Bool.false_eq_true, ite_false, hxc, ite_true, Nat.zero_add]
            exact ihx
          · have hd' : decide (x ≠ c) = true := decide_eq_true hxc
            rw [hd']
            simp only [ite_true, total_cons, hxc, ite_false]
            rw [ihx]
      rw [hfilt]
      congr 1
      apply ih l₁' (nodup_filter_list _ h₁) hcs_nodup
      · intro x hx
        rw [List.mem_filter]
        exact ⟨hsub x (List.Mem.tail c hx), decide_eq_true (fun hxc => hc_not (hxc ▸ hx))⟩
      · intro x hx hxnot
        rw [List.mem_filter] at hx
        have hxc : x ≠ c := of_decide_eq_true hx.2
        exact hz x hx.1 (fun hm => by cases hm with | head => exact hxc rfl | tail _ hm' => exact hxnot hm')
  have hG_eq : BipartiteBalance.total G.verts f = BipartiteBalance.total centerList f :=
    hsub_sum G.verts centerList G.nodup hcl_nodup
      (fun x _ => G.complete x)
      (fun x _ hx => hzero x (fun hc => hx ((hmem_cl x).mpr hc)))
  rw [hG_eq]
  simp only [centerList, total_map, compPairs]
  -- Convert filtered sum over `pairs` to conditional sum over `pairs`
  have hfilt_pairs : ∀ (ls : List (Letter L × Letter L)),
      BipartiteBalance.total (ls.filter (fun ab => decide (Comp L ab.1 ab.2))) (fun ab => f (centerVert hL ab.1 ab.2)) =
      BipartiteBalance.total ls (fun ab => if Comp L ab.1 ab.2 then f (centerVert hL ab.1 ab.2) else 0) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons ab rest ih =>
      rw [List.filter_cons, total_cons]
      by_cases hc : Comp L ab.1 ab.2
      · rw [decide_eq_true hc]
        simp only [ite_true, total_cons, hc, ih]
      · rw [decide_eq_false hc]
        simp only [Bool.false_eq_true, ite_false, hc, Nat.zero_add, ih]
  rw [hfilt_pairs pairs]
  simp only [pairs, total_flatMap, total_map]

/-- Exact mass of `X0`: `P0 + 3 * L * B = F^2 + (3 * L - 24 * U) * B - 1`. -/
theorem X0_mass {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) =
      P0Param L + 3 * (L * BParam L) ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) =
      FParam L * FParam L + (3 * L - 24 * UParam) * BParam L - 1 := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  let origFn : PVert L → Nat := fun p => if p = (p0 L, p0 L) then P0Param L else 0
  let centFn : PVert L → Nat := fun p => if @decide (isCenter hL p) (Classical.propDecidable _) then 3 else 0
  have hsplit : ∀ p, X0 hL p = origFn p + centFn p := by
    intro p
    simp only [X0, origFn, centFn]
    by_cases ho : p = (p0 L, p0 L)
    · subst ho
      have hnc := p0_not_center hL
      simp [hnc]
    · simp [ho]
  have hmass1 : mass G (X0 hL) = P0Param L + 3 * (L * BParam L) := by
    unfold mass
    rw [total_congr G.verts (X0 hL) (fun p => origFn p + centFn p) (fun p _ => hsplit p)]
    rw [total_add_fn]
    have ho_sum : BipartiteBalance.total G.verts origFn = P0Param L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (P0Param L)
    have hc_sum : BipartiteBalance.total G.verts centFn = 3 * (L * BParam L) := by
      rw [total_over_centers hL centFn (fun p hnc => by simp [centFn, hnc])]
      have h3 : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centFn (centerVert hL a b) else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => 3 * (if Comp L a b then 1 else 0))) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centFn, hc, hisc]
        · simp [hc]
      rw [h3]
      have hscale : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => 3 * (if Comp L a b then 1 else 0))) =
          3 * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        exact total_scale_left _ 3 _
      rw [hscale, total_comp_pairs L]
    rw [ho_sum, hc_sum]
  refine ⟨hmass1, ?_⟩
  rw [hmass1]
  unfold P0Param FParam
  have hFsq : 2 ^ DParam L * 2 ^ DParam L = 2 ^ (2 * DParam L) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hmul : (3 * L - 24 * UParam) * BParam L = 3 * (L * BParam L) - 24 * UParam * BParam L := by
    rw [Nat.sub_mul, Nat.mul_assoc 3 L (BParam L)]
  have h24_lt : 24 * UParam * BParam L + 3 < 2 ^ (2 * DParam L) := hb.2.2.2.2
  have h24_le_3L : 24 * UParam * BParam L ≤ 3 * (L * BParam L) := by
    have : 24 * UParam ≤ 3 * L := Nat.le_of_lt hb.2.1
    calc 24 * UParam * BParam L ≤ (3 * L) * BParam L := Nat.mul_le_mul_right _ this
      _ = 3 * (L * BParam L) := Nat.mul_assoc 3 L (BParam L)
  rw [hFsq, hmul]
  omega

/-- Initial rank weight of `X0` satisfies `Φ(X0) < 2^(2D) + 2^(2D - 3)`. -/
theorem X0_rankWeight_lt {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    rankWeight (Cart (JGraph L hL) (JGraph L hL)) prodRank (X0 hL) <
      2 ^ (2 * DParam L) + 2 ^ (2 * DParam L - 3) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  let origW : PVert L → Nat := fun p => if p = (p0 L, p0 L) then P0Param L else 0
  let centW : PVert L → Nat := fun p =>
    if @decide (isCenter hL p) (Classical.propDecidable _) then 3 * UParam else 0
  have hsplit : ∀ p, X0 hL p * 2 ^ prodRank p = origW p + centW p := by
    intro p
    simp only [X0, origW, centW]
    by_cases ho : p = (p0 L, p0 L)
    · subst ho
      have hnc := p0_not_center hL
      have hr0 : prodRank (p0 L, p0 L) = 0 := rfl
      simp [hnc, hr0]
    · simp only [ho, ite_false, Nat.zero_add]
      by_cases hc : isCenter hL p
      · rcases hc with ⟨a, b, hcomp, rfl⟩
        have hr16 : 2 ^ prodRank (word8 hL a, word8 hL b) = UParam := by
          have h16 : prodRank (word8 hL a, word8 hL b) = 16 := rfl
          rw [h16]; rfl
        have hisc : isCenter hL (word8 hL a, word8 hL b) := ⟨a, b, hcomp, rfl⟩
        simp [hisc, hr16]
      · simp [hc]
  have hPhi : rankWeight G prodRank (X0 hL) = P0Param L + 3 * (L * BParam L) * UParam := by
    unfold rankWeight
    rw [total_congr G.verts _ (fun p => origW p + centW p) (fun p _ => hsplit p), total_add_fn]
    have ho_sum : BipartiteBalance.total G.verts origW = P0Param L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (P0Param L)
    have hc_sum : BipartiteBalance.total G.verts centW = 3 * (L * BParam L) * UParam := by
      rw [total_over_centers hL centW (fun p hnc => by simp [centW, hnc])]
      have h3u : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centW (centerVert hL a b) else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => (3 * UParam) * (if Comp L a b then 1 else 0))) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centW, hc, hisc]
        · simp [hc]
      rw [h3u]
      have hscale : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => (3 * UParam) * (if Comp L a b then 1 else 0))) =
          (3 * UParam) * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        exact total_scale_left _ (3 * UParam) _
      rw [hscale, total_comp_pairs L]
      calc (3 * UParam) * (L * BParam L)
          = 3 * (UParam * (L * BParam L)) := Nat.mul_assoc _ _ _
        _ = 3 * ((L * BParam L) * UParam) := by rw [Nat.mul_comm UParam _]
        _ = 3 * (L * BParam L) * UParam := (Nat.mul_assoc _ _ _).symm
    rw [ho_sum, hc_sum]
  dsimp only
  rw [hPhi]
  unfold P0Param
  have h1 := hb.2.2.1
  have h2 := hb.2.2.2.1
  have h3 := hb.2.2.2.2
  omega

/-! ## 2. Closed Neighborhoods `N[c]`, Disjointness, Crossing Retention, and Separation -/

/-- Closed neighborhood membership in `J(L) □ J(L)`: `p ∈ N[c]` iff `p = c` or `Cart.adj c p`. -/
def inClosedNbhd {L : Nat} (hL : 4 ≤ L) (c p : PVert L) : Prop :=
  p = c ∨ (Cart (JGraph L hL) (JGraph L hL)).adj c p

/-- Exact letter tag of any vertex in `N[centerVert hL a b]`:
    both coordinates are single-letter word vertices at ranks `7, 8, 9` carrying `a` and `b`! -/
theorem inClosedNbhd_center_coords {L : Nat} (hL : 4 ≤ L) {a b : Letter L} {p : PVert L}
    (hp : inClosedNbhd hL (centerVert hL a b) p) :
    (p.1 = word7 hL a ∨ p.1 = word8 hL a ∨ p.1 = word9 hL a) ∧
    (p.2 = word7 hL b ∨ p.2 = word8 hL b ∨ p.2 = word9 hL b) := by
  rcases hp with rfl | hadj
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  · rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · change JAdj L (word8 hL b) p.2 at h2
      rw [rank8_adj_iff hL b p.2] at h2
      rcases h2 with h7 | h9
      · exact ⟨Or.inr (Or.inl h1.symm), Or.inl h7⟩
      · exact ⟨Or.inr (Or.inl h1.symm), Or.inr (Or.inr h9)⟩
    · change JAdj L (word8 hL a) p.1 at h1
      rw [rank8_adj_iff hL a p.1] at h1
      rcases h1 with h7 | h9
      · exact ⟨Or.inl h7, Or.inr (Or.inl h2.symm)⟩
      · exact ⟨Or.inr (Or.inr h9), Or.inr (Or.inl h2.symm)⟩

theorem single789_letter_inj {L : Nat} (hL : 4 ≤ L) {a₁ a₂ : Letter L} {v : JVert L}
    (h1 : v = word7 hL a₁ ∨ v = word8 hL a₁ ∨ v = word9 hL a₁)
    (h2 : v = word7 hL a₂ ∨ v = word8 hL a₂ ∨ v = word9 hL a₂) : a₁ = a₂ := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with heq | heq | heq <;>
    (simp only [word7, word8, word9] at heq; cases heq; try rfl)

/-- Closed-neighborhood disjointness: distinct centers have disjoint `N[c]`. -/
theorem closedNbhd_disjoint {L : Nat} (hL : 4 ≤ L) {a₁ b₁ a₂ b₂ : Letter L} {p : PVert L}
    (h1 : inClosedNbhd hL (centerVert hL a₁ b₁) p)
    (h2 : inClosedNbhd hL (centerVert hL a₂ b₂) p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ⟨c11, c12⟩ := inClosedNbhd_center_coords hL h1
  have ⟨c21, c22⟩ := inClosedNbhd_center_coords hL h2
  exact ⟨single789_letter_inj hL c11 c21, single789_letter_inj hL c12 c22⟩

/-- No two centers are adjacent (both have rank 16, bipartite!). -/
theorem center_not_adj_center {L : Nat} (hL : 4 ≤ L) {a₁ b₁ a₂ b₂ : Letter L} :
    ¬ (Cart (JGraph L hL) (JGraph L hL)).adj (centerVert hL a₁ b₁) (centerVert hL a₂ b₂) := by
  intro hadj
  rcases prodRank_valid hL _ _ hadj with hu | hd
  · simp only [centerVert_rank] at hu; omega
  · simp only [centerVert_rank] at hd; omega

/-- Any vertex `p ∈ N[c]` has `prodRank p ∈ {15, 16, 17}`, so is neither `(p0, p0)` nor `(pD, pD)`. -/
theorem inClosedNbhd_rank_bounds {L : Nat} (hL : 4 ≤ L) {a b : Letter L} {p : PVert L}
    (hp : inClosedNbhd hL (centerVert hL a b) p) :
    15 ≤ prodRank p ∧ prodRank p ≤ 17 := by
  rcases hp with rfl | hadj
  · simp [centerVert_rank]
  · rcases prodRank_valid hL _ _ hadj with hu | hd
    · simp only [centerVert_rank] at hu; omega
    · simp only [centerVert_rank] at hd; omega

/-- Strictly increasing path in `Cart (JGraph L hL) (JGraph L hL)`. -/
inductive ProdUpPath {L : Nat} (hL : 4 ≤ L) : PVert L → PVert L → Prop where
  | refl (p : PVert L) : ProdUpPath hL p p
  | step {p q r : PVert L} :
      (Cart (JGraph L hL) (JGraph L hL)).adj p q →
      prodRank q = prodRank p + 1 →
      ProdUpPath hL q r →
      ProdUpPath hL p r

theorem ProdUpPath.proj {L : Nat} (hL : 4 ≤ L) {p q : PVert L} (h : ProdUpPath hL p q) :
    JUpPath L p.1 q.1 ∧ JUpPath L p.2 q.2 := by
  induction h with
  | refl x => exact ⟨JUpPath.refl x.1, JUpPath.refl x.2⟩
  | @step u v w hadj hinc _ ih =>
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rcases h2 with hup | hdn
      · exact ⟨h1 ▸ ih.1, JUpPath.step hup ih.2⟩
      · have hr := JUp.rank_succ (hL := hL) hdn
        unfold prodRank at hinc; rw [h1] at hinc; omega
    · rcases h1 with hup | hdn
      · exact ⟨JUpPath.step hup ih.1, h2 ▸ ih.2⟩
      · have hr := JUp.rank_succ (hL := hL) hdn
        unfold prodRank at hinc; rw [h2] at hinc; omega

/-- Crossing retention predicate for a single crossing source `s = (u₁, u₂)` with `prodRank s = 2D - 4`:
    pick coordinate 1 if `u₁.rank ≤ D - 2`, else coordinate 2 (which then has `u₂.rank ≤ D - 2`). -/
def matchesCrossing {L : Nat} (s : PVert L) (a b : Letter L) : Prop :=
  if s.1.rank ≤ DParam L - 2 then
    match s.1 with
    | .spine _ _ => False
    | .word _ _ _ w _ => a ∈ w.letters
  else
    match s.2 with
    | .spine _ _ => False
    | .word _ _ _ w _ => b ∈ w.letters

/-- Each crossing source matches at most `B` complementary pairs `(a, b)`. -/
theorem matchesCrossing_count_le {L : Nat} (s : PVert L) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) ≤
    BParam L := by
  by_cases h1 : s.1.rank ≤ DParam L - 2
  · cases hs1 : s.1 with
    | spine j hj =>
      have hz : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
        apply total_eq_zero_of_all_zero; intro a _
        apply total_eq_zero_of_all_zero; intro b _
        have hnm : ¬ matchesCrossing s a b := by
          unfold matchesCrossing; simp only [h1, ite_true]; rw [hs1]; exact id
        simp [hnm]
      rw [hz]; exact Nat.zero_le _
    | word j hj7 hjD w hlen =>
      have heq : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ a ∈ w.letters then 1 else 0)) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        have hiff : matchesCrossing s a b ↔ a ∈ w.letters := by
          unfold matchesCrossing; simp only [h1, ite_true]; rw [hs1]
        by_cases hc : Comp L a b <;> by_cases ha : a ∈ w.letters <;> simp [hc, ha, hiff]
      rw [heq]; exact word_comp_first_le w
  · cases hs2 : s.2 with
    | spine j hj =>
      have hz : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
        apply total_eq_zero_of_all_zero; intro a _
        apply total_eq_zero_of_all_zero; intro b _
        have hnm : ¬ matchesCrossing s a b := by
          unfold matchesCrossing; simp only [h1, ite_false]; rw [hs2]; exact id
        simp [hnm]
      rw [hz]; exact Nat.zero_le _
    | word j hj7 hjD w hlen =>
      have heq : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ b ∈ w.letters then 1 else 0)) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        have hiff : matchesCrossing s a b ↔ b ∈ w.letters := by
          unfold matchesCrossing; simp only [h1, ite_false]; rw [hs2]
        by_cases hc : Comp L a b <;> by_cases hb : b ∈ w.letters <;> simp [hc, hb, hiff]
      rw [heq]; exact word_comp_second_le w

/-- Union bound: any list `cs` of crossing sources retains at most `cs.length * B` centers. -/
theorem retained_count_le {L : Nat} (cs : List (PVert L)) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b ∧ @decide (∃ s ∈ cs, matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) ≤
    cs.length * BParam L := by
  induction cs with
  | nil =>
    have hz : BipartiteBalance.total (allLetters L) (fun a =>
        BipartiteBalance.total (allLetters L) (fun b =>
          if Comp L a b ∧ @decide (∃ s ∈ ([] : List (PVert L)), matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
      apply total_eq_zero_of_all_zero; intro a _
      apply total_eq_zero_of_all_zero; intro b _; simp
    rw [hz]; exact Nat.zero_le _
  | cons s rest ih =>
    have hle : BipartiteBalance.total (allLetters L) (fun a =>
        BipartiteBalance.total (allLetters L) (fun b =>
          if Comp L a b ∧ @decide (∃ x ∈ s :: rest, matchesCrossing x a b) (Classical.propDecidable _) then 1 else 0)) ≤
        BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) +
        BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (∃ x ∈ rest, matchesCrossing x a b) (Classical.propDecidable _) then 1 else 0)) := by
      rw [← total_add_fn]
      apply total_le_total; intro a _
      rw [← total_add_fn]
      apply total_le_total; intro b _
      by_cases hc : Comp L a b
      · by_cases hms : matchesCrossing s a b
        · simp [hc, hms]
        · by_cases hmr : ∃ x ∈ rest, matchesCrossing x a b
          · simp [hc, hms, hmr]
          · simp [hc, hms, hmr]
      · simp [hc]
    have h1 := matchesCrossing_count_le s
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Separation: if `p ∈ N[centerVert a b]` and there is an increasing path `ProdUpPath p s`
    to a crossing source `s` of rank `2D - 4`, then `matchesCrossing s a b` holds! -/
theorem separation_of_prodUpPath {L : Nat} (hL : 4 ≤ L) {a b : Letter L} {p s : PVert L}
    (hp : inClosedNbhd hL (centerVert hL a b) p)
    (hs : prodRank s = 2 * DParam L - 4)
    (hpath : ProdUpPath hL p s) :
    matchesCrossing s a b := by
  have ⟨hc1, hc2⟩ := inClosedNbhd_center_coords hL hp
  have ⟨hp1, hp2⟩ := hpath.proj hL
  have hs1_le : s.1.rank ≤ DParam L := by
    cases s.1 with
    | spine j hj => exact hj
    | word j _ hjD _ _ => simp only [JVert.rank]; omega
  have hs2_le : s.2.rank ≤ DParam L := by
    cases s.2 with
    | spine j hj => exact hj
    | word j _ hjD _ _ => simp only [JVert.rank]; omega
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  unfold matchesCrossing
  by_cases h1 : s.1.rank ≤ DParam L - 2
  · simp only [h1, ite_true]
    have hpersist : ∃ j hj7 hjD w hlen, s.1 = JVert.word j hj7 hjD w hlen ∧ a ∈ w.letters := by
      rcases hc1 with heq | heq | heq
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
    rcases hpersist with ⟨j, hj7, hjD, w, hlen, hs1, hamem⟩
    rw [hs1]; exact hamem
  · simp only [h1, ite_false]
    have h2 : s.2.rank ≤ DParam L - 2 := by
      unfold prodRank at hs; omega
    have hpersist : ∃ j hj7 hjD w hlen, s.2 = JVert.word j hj7 hjD w hlen ∧ b ∈ w.letters := by
      rcases hc2 with heq | heq | heq
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
    rcases hpersist with ⟨j, hj7, hjD, w, hlen, hs2, hbmem⟩
    rw [hs2]; exact hbmem

/-! ## 3. Nonempty Positive Remaining Increasing Paths & Main Product Unreachability Theorem -/

/-- Nonempty strictly rank-increasing path of positive non-dormant arcs. -/
inductive IncPosPath {V : Type} (G : Graph V) (rank : V → Nat)
    (y : V → V → Nat) (k : V → BipartiteBalance.Kind) : V → V → Prop where
  | single {u v : V} : k u ≠ .dormant → 0 < y u v → rank v = rank u + 1 →
      IncPosPath G rank y k u v
  | step {u v w : V} : k u ≠ .dormant → 0 < y u v → rank v = rank u + 1 →
      IncPosPath G rank y k v w → IncPosPath G rank y k u w

theorem IncPosPath.rank_lt {V : Type} {G : Graph V} {rank : V → Nat}
    {y : V → V → Nat} {k : V → BipartiteBalance.Kind} {u v : V}
    (h : IncPosPath G rank y k u v) : rank u < rank v := by
  induction h with
  | single _ _ hr => omega
  | step _ _ hr _ ih => omega

theorem IncPosPath.append_single {V : Type} {G : Graph V} {rank : V → Nat}
    {y : V → V → Nat} {k : V → BipartiteBalance.Kind} {u v w : V}
    (h1 : IncPosPath G rank y k u v) (hk : k v ≠ .dormant) (hy : 0 < y v w) (hr : rank w = rank v + 1) :
    IncPosPath G rank y k u w := by
  induction h1 with
  | single hku hyu hru => exact IncPosPath.step hku hyu hru (IncPosPath.single hk hy hr)
  | step hku hyu hru _ ih => exact IncPosPath.step hku hyu hru (ih hk hy hr)

theorem IncPosPath.toProdUpPath {L : Nat} (hL : 4 ≤ L) {y : PVert L → PVert L → Nat}
    (hsupp : ∀ u v, 0 < y u v → (Cart (JGraph L hL) (JGraph L hL)).adj u v)
    {k : PVert L → BipartiteBalance.Kind} {u v : PVert L}
    (h : IncPosPath (Cart (JGraph L hL) (JGraph L hL)) prodRank y k u v) :
    ProdUpPath hL u v := by
  induction h with
  | single _ hy hr => exact ProdUpPath.step (hsupp _ _ hy) hr (ProdUpPath.refl _)
  | step _ hy hr _ ih => exact ProdUpPath.step (hsupp _ _ hy) hr ih

/-- Any `IncPosPath` crossing from `rank u ≤ r` to `r + 1 ≤ rank w` uses a crossing arc `s -> s'`
    with `rank s = r`, `rank s' = r + 1`, `0 < y s s'`, and `ProdUpPath u s`. -/
theorem IncPosPath.crossing_cut {L : Nat} (hL : 4 ≤ L) {y : PVert L → PVert L → Nat}
    (hsupp : ∀ u v, 0 < y u v → (Cart (JGraph L hL) (JGraph L hL)).adj u v)
    {k : PVert L → BipartiteBalance.Kind} {u w : PVert L} {r : Nat}
    (h : IncPosPath (Cart (JGraph L hL) (JGraph L hL)) prodRank y k u w)
    (hu : prodRank u ≤ r) (hw : r + 1 ≤ prodRank w) :
    ∃ s s', prodRank s = r ∧ prodRank s' = r + 1 ∧ 0 < y s s' ∧ ProdUpPath hL u s := by
  induction h with
  | @single a b _ hy hr =>
    have ha : prodRank a = r := by omega
    have hb : prodRank b = r + 1 := by omega
    exact ⟨a, b, ha, hb, hy, ProdUpPath.refl a⟩
  | @step a b c _ hy hr _ ih =>
    by_cases hbr : prodRank b ≤ r
    · rcases ih hbr hw with ⟨s, s', hs, hs', hys, hps⟩
      exact ⟨s, s', hs, hs', hys, ProdUpPath.step (hsupp a b hy) hr hps⟩
    · have ha : prodRank a = r := by omega
      have hb : prodRank b = r + 1 := by omega
      exact ⟨a, b, ha, hb, hy, ProdUpPath.refl a⟩

/-- Main Product Unreachability Theorem:
    For EVERY `L ≥ 2^21`, the explicit board `X0` on `J(L) □ J(L)` fails to solve `(pD, pD)`. -/
theorem X0_not_solves {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) (pD L, pD L) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  let G := Cart (JGraph L hL) (JGraph L hL)
  let t : PVert L := (pD L, pD L)
  let d : Nat := 2 * DParam L
  let g : PVert L → Nat := fun i => if i = t then 1 else 0
  dsimp only
  rintro ⟨X_end, hreach, ht⟩
  -- 1. Extract exact edge-supported arc counts `y` and `hbalance`
  rcases hbalance_of_reach hreach ht with ⟨y, hsupp, hcons, hbal⟩
  -- 2. Weight bounds & crossing count ≤ 8 via `BipartiteBalance.crossing_count`
  have hPhiX : rankWeight G prodRank (X0 hL) < 2 ^ d + 2 ^ (d - 3) := X0_rankWeight_lt hL21
  have ht_rank : prodRank t = d := by
    change DParam L + DParam L = 2 * DParam L; omega
  have hEnd : 2 ^ d ≤ rankWeight G prodRank X_end := by
    have h1 : X_end t * 2 ^ prodRank t ≤ rankWeight G prodRank X_end :=
      single_le_total (G.complete t) (fun v => X_end v * 2 ^ prodRank v)
    rw [ht_rank] at h1
    have h2 : 1 * 2 ^ d ≤ X_end t * 2 ^ d := Nat.mul_le_mul_right _ ht
    omega
  have hXhigh : ∀ v, d - 3 ≤ prodRank v → X0 hL v = 0 := by
    intro v hrv
    apply X0_zero_of_other hL
    · intro ho; subst ho; simp [prodRank, p0, JVert.rank] at hrv; omega
    · rintro ⟨a, b, _, rfl⟩; simp [prodRank, word8, JVert.rank] at hrv; omega
  have hcross8 : crossTotal G prodRank d y ≤ 8 :=
    crossTotal_le_eight (prodRank_valid hL) (by omega) hsupp hcons hPhiX hEnd hXhigh
  let cs := crossingSources G prodRank d y
  have hcs_len : cs.length ≤ 8 :=
    Nat.le_trans (crossingSources_length_le_crossTotal G prodRank d y) hcross8
  -- 3. Retained vs unretained complementary centers
  let isRetained : Letter L → Letter L → Prop := fun a b => ∃ s ∈ cs, matchesCrossing s a b
  let isUnretCenter : PVert L → Prop := fun c =>
    ∃ a b, Comp L a b ∧ ¬ isRetained a b ∧ c = centerVert hL a b
  let isDormant : PVert L → Prop := fun c => isUnretCenter c ∧ BipartiteBalance.arrivals G.verts y c = 0
  let isActive : PVert L → Prop := fun c => isUnretCenter c ∧ 1 ≤ BipartiteBalance.arrivals G.verts y c
  let isReceiver : PVert L → Prop := fun v => ∃ c, isDormant c ∧ 0 < y c v
  -- Dormant center has out-degree ≤ 1 (by integrality `2 * out ≤ 3`), hence at most one outgoing arc of value 1!
  have hdorm_out_le : ∀ c, isDormant c → BipartiteBalance.total G.verts (y c) ≤ 1 := by
    intro c ⟨⟨a, b, hcomp, _, hc_eq⟩, harr0⟩
    subst hc_eq
    have hb_c := hbal (centerVert hL a b)
    have hXc : X0 hL (centerVert hL a b) = 3 := X0_at_center hL hcomp
    have hne_t : centerVert hL a b ≠ (pD L, pD L) := by
      intro heq; have hr := congrArg prodRank heq
      rw [centerVert_rank, ht_rank] at hr; omega
    change 2 * BipartiteBalance.total G.verts (y (centerVert hL a b)) +
           (if centerVert hL a b = (pD L, pD L) then 1 else 0) ≤
           X0 hL (centerVert hL a b) + BipartiteBalance.arrivals G.verts y (centerVert hL a b) at hb_c
    rw [hXc, harr0] at hb_c
    simp only [hne_t, ite_false] at hb_c
    omega
  have hdorm_arc_eq_one : ∀ c v, isDormant c → 0 < y c v → y c v = 1 := by
    intro c v hd hy
    have hle := single_le_total (G.complete v) (y c)
    have hout := hdorm_out_le c hd
    omega
  -- Unique dormant source for any receiver (by `N[c]`-disjointness!)
  have hdorm_unique : ∀ c₁ c₂ v, isDormant c₁ → isDormant c₂ → 0 < y c₁ v → 0 < y c₂ v → c₁ = c₂ := by
    intro c₁ c₂ v ⟨⟨a₁, b₁, _, _, hc1⟩, _⟩ ⟨⟨a₂, b₂, _, _, hc2⟩, _⟩ hy1 hy2
    subst hc1; subst hc2
    have hnb1 : inClosedNbhd hL (centerVert hL a₁ b₁) v := Or.inr (hsupp _ _ hy1)
    have hnb2 : inClosedNbhd hL (centerVert hL a₂ b₂) v := Or.inr (hsupp _ _ hy2)
    have ⟨ha, hb⟩ := closedNbhd_disjoint hL hnb1 hnb2
    subst ha; subst hb; rfl
  -- Receiver is never a center, never `(p0, p0)`, and never `t`!
  have hrec_props : ∀ v, isReceiver v → ¬ isCenter hL v ∧ v ≠ (p0 L, p0 L) ∧ v ≠ t := by
    intro v ⟨c, ⟨⟨a, b, _, _, hc_eq⟩, _⟩, hy⟩
    subst hc_eq
    have hadj := hsupp _ _ hy
    have hnb : inClosedNbhd hL (centerVert hL a b) v := Or.inr hadj
    have hr := inClosedNbhd_rank_bounds hL hnb
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a', b', _, rfl⟩
      exact center_not_adj_center hL hadj
    · intro ho; subst ho; simp [prodRank, p0, JVert.rank] at hr
    · intro hteq; subst hteq; rw [ht_rank] at hr; omega
  -- 4. Define `Kind` assignment `k : PVert L → BipartiteBalance.Kind`
  let k : PVert L → BipartiteBalance.Kind := fun v =>
    if @decide (isActive v) (Classical.propDecidable _) then .active
    else if @decide (isDormant v) (Classical.propDecidable _) then .dormant
    else if @decide (isReceiver v) (Classical.propDecidable _) then .receiver
    else .plain
  have hk_active : ∀ v, k v = .active ↔ isActive v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · simp [ha]
    · by_cases hd : isDormant v
      · simp [ha, hd]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  have hk_dormant : ∀ v, k v = .dormant ↔ isDormant v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · have hnd : ¬ isDormant v := fun hd => by have := ha.2; have := hd.2; omega
      simp [ha, hnd]
    · by_cases hd : isDormant v
      · simp [ha, hd]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  have hk_receiver : ∀ v, k v = .receiver ↔ isReceiver v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · have hnr : ¬ isReceiver v := fun hr =>
        (hrec_props v hr).1 (by rcases ha.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
      simp [ha, hnr]
    · by_cases hd : isDormant v
      · have hnr : ¬ isReceiver v := fun hr =>
          (hrec_props v hr).1 (by rcases hd.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
        simp [ha, hd, hnr]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  -- Every site in `E = {v : k v = .active ∨ k v = .receiver}` belongs to `N[c]` of a UNIQUE unretained center `c`,
  -- and at most ONE site per `N[c]` belongs to `E`!
  have hE_in_unret : ∀ v, (k v ≠ .plain ∧ k v ≠ .dormant) →
      ∃ a b, Comp L a b ∧ ¬ isRetained a b ∧ inClosedNbhd hL (centerVert hL a b) v := by
    intro v ⟨hnp, hnd⟩
    cases hkv : k v with
    | plain => exact absurd hkv hnp
    | dormant => exact absurd hkv hnd
    | active =>
      have ha := (hk_active v).mp hkv
      rcases ha.1 with ⟨a, b, hcomp, hnret, rfl⟩
      exact ⟨a, b, hcomp, hnret, Or.inl rfl⟩
    | receiver =>
      have hr := (hk_receiver v).mp hkv
      rcases hr with ⟨c, ⟨⟨a, b, hcomp, hnret, rfl⟩, _⟩, hy⟩
      exact ⟨a, b, hcomp, hnret, Or.inr (hsupp _ _ hy)⟩
  have hE_unique_in_nbhd : ∀ {a b : Letter L} {u v : PVert L},
      (k u ≠ .plain ∧ k u ≠ .dormant) → (k v ≠ .plain ∧ k v ≠ .dormant) →
      inClosedNbhd hL (centerVert hL a b) u → inClosedNbhd hL (centerVert hL a b) v →
      u = v := by
    intro a b u v ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
    cases hku : k u with
    | plain => exact absurd hku hup
    | dormant => exact absurd hku hud
    | active =>
      have hau := (hk_active u).mp hku
      rcases hau.1 with ⟨a₁, b₁, _, _, rfl⟩
      have ⟨ea, eb⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnu
      subst ea; subst eb
      cases hkv : k v with
      | plain => exact absurd hkv hvp
      | dormant => exact absurd hkv hvd
      | active =>
        have hav := (hk_active v).mp hkv
        rcases hav.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnv
        subst ea2; subst eb2; rfl
      | receiver =>
        have hrv := (hk_receiver v).mp hkv
        rcases hrv with ⟨c, hd_c, hy_c⟩
        rcases hd_c.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy_c)) hnv
        subst ea2; subst eb2
        have := hau.2; have := hd_c.2; omega
    | receiver =>
      have hru := (hk_receiver u).mp hku
      rcases hru with ⟨c₁, hd1, hy1⟩
      rcases hd1.1 with ⟨a₁, b₁, _, _, rfl⟩
      have ⟨ea1, eb1⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy1)) hnu
      subst ea1; subst eb1
      cases hkv : k v with
      | plain => exact absurd hkv hvp
      | dormant => exact absurd hkv hvd
      | active =>
        have hav := (hk_active v).mp hkv
        rcases hav.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnv
        subst ea2; subst eb2
        have := hav.2; have := hd1.2; omega
      | receiver =>
        have hrv := (hk_receiver v).mp hkv
        rcases hrv with ⟨c₂, hd2, hy2⟩
        rcases hd2.1 with ⟨a₂, b₂, _, _, hc2⟩
        subst hc2
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy2)) hnv
        rcases ea2 with rfl; rcases eb2 with rfl
        -- Both `u` and `v` have positive arcs from the SAME dormant center `centerVert a₂ b₂`!
        apply Classical.byContradiction
        intro huv
        have hsum : y (centerVert hL a₂ b₂) u + y (centerVert hL a₂ b₂) v ≤
            BipartiteBalance.total G.verts (y (centerVert hL a₂ b₂)) := by
          have h1 : BipartiteBalance.total G.verts (fun w => if w = u then y (centerVert hL a₂ b₂) u else 0) +
                    BipartiteBalance.total G.verts (fun w => if w = v then y (centerVert hL a₂ b₂) v else 0) ≤
                    BipartiteBalance.total G.verts (y (centerVert hL a₂ b₂)) := by
            rw [← total_add_fn]
            apply total_le_total; intro w _
            by_cases hwu : w = u
            · subst hwu; simp [huv]
            · by_cases hwv : w = v
              · subst hwv; simp [hwu]
              · simp [hwu, hwv]
          rw [total_ite_eq G.nodup (G.complete u), total_ite_eq G.nodup (G.complete v)] at h1
          exact h1
        have hout := hdorm_out_le _ hd1
        omega
  -- 5. Exact relation between `arrivals` and `usable`:
  --    `arrivals i = usable i + (if isReceiver i then 1 else 0)`!
  have harr_usable : ∀ i,
      BipartiteBalance.arrivals G.verts y i =
      BipartiteBalance.usable G.verts y k i + (if @decide (isReceiver i) (Classical.propDecidable _) then 1 else 0) := by
    intro i
    have hdiff : BipartiteBalance.arrivals G.verts y i =
        BipartiteBalance.usable G.verts y k i +
        BipartiteBalance.total G.verts (fun j => if k j = .dormant then y j i else 0) := by
      unfold BipartiteBalance.arrivals BipartiteBalance.usable
      rw [← total_add_fn]
      apply total_congr; intro j _
      cases hkj : k j <;> simp [BipartiteBalance.incoming]
    rw [hdiff]
    congr 1
    by_cases hri : isReceiver i
    · simp only [hri, decide_true, ite_true]
      rcases hri with ⟨c, hdc, hyci⟩
      have h1 : BipartiteBalance.total G.verts (fun j => if k j = .dormant then y j i else 0) =
                BipartiteBalance.total G.verts (fun j => if j = c then 1 else 0) := by
        apply total_congr; intro j _
        by_cases hjc : j = c
        · subst hjc
          have hkc : k j = .dormant := (hk_dormant j).mpr hdc
          simp [hkc, hdorm_arc_eq_one j i hdc hyci]
        · by_cases hkj : k j = .dormant
          · have hdj := (hk_dormant j).mp hkj
            have hy0 : y j i = 0 := by
              apply Classical.byContradiction; intro hne
              exact hjc (hdorm_unique j c i hdj hdc (by omega) hyci)
            simp [hjc, hkj, hy0]
          · simp [hjc, hkj]
      rw [h1, total_ite_eq G.nodup (G.complete c) 1]
    · simp only [hri, decide_false, Bool.false_eq_true, ite_false]
      apply total_eq_zero_of_all_zero; intro j _
      by_cases hkj : k j = .dormant
      · have hdj := (hk_dormant j).mp hkj
        have hy0 : y j i = 0 := by
          apply Classical.byContradiction; intro hne
          exact hri ⟨j, hdj, by omega⟩
        simp [hkj, hy0]
      · simp [hkj]
  -- 6. Prove `hclass : ∀ i, BipartiteBalance.Local (k i) (X0 i) (g i) (arrivals y i) (usable y k i)`!
  have hclass : ∀ i, BipartiteBalance.Local (k i) (X0 hL i) (g i)
      (BipartiteBalance.arrivals G.verts y i) (BipartiteBalance.usable G.verts y k i) := by
    intro i
    have hau := harr_usable i
    cases hki : k i with
    | plain =>
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      exact hau
    | active =>
      have hai := (hk_active i).mp hki
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      rcases hai.1 with ⟨a, b, hcomp, _, hi_eq⟩
      subst hi_eq
      have hne_t : centerVert hL a b ≠ t := by
        intro heq; have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
      exact ⟨X0_at_center hL hcomp, by simp [g, hne_t], hai.2, hau⟩
    | dormant =>
      have hdi := (hk_dormant i).mp hki
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      rcases hdi.1 with ⟨a, b, hcomp, _, hi_eq⟩
      subst hi_eq
      have hne_t : centerVert hL a b ≠ t := by
        intro heq; have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
      have ha0 : BipartiteBalance.arrivals G.verts y (centerVert hL a b) = 0 := hdi.2
      have hb0 : BipartiteBalance.usable G.verts y k (centerVert hL a b) = 0 := by rw [← hau, ha0]
      exact ⟨X0_at_center hL hcomp, by simp [g, hne_t], ha0, hb0⟩
    | receiver =>
      have hri := (hk_receiver i).mp hki
      simp only [hri, decide_true, ite_true] at hau
      have ⟨hnc, hno, hnt⟩ := hrec_props i hri
      exact ⟨X0_zero_of_other hL hno hnc, by simp [g, hnt], hau⟩
  -- 7. Discounted set `S`: reachable from `E` by nonempty positive non-dormant increasing path
  let S : PVert L → Prop := fun v =>
    ∃ u, k u ≠ .plain ∧ k u ≠ .dormant ∧ IncPosPath G prodRank y k u v
  -- `S ∩ E = ∅`: no increasing path between two sites in `E`!
  have hS_disj_E : ∀ v, k v ≠ .plain → k v ≠ .dormant → ¬ S v := by
    intro v hvp hvd ⟨u, hup, hud, hpath⟩
    rcases hE_in_unret u ⟨hup, hud⟩ with ⟨a₁, b₁, _, _, hnu⟩
    rcases hE_in_unret v ⟨hvp, hvd⟩ with ⟨a₂, b₂, _, _, hnv⟩
    have hlt := hpath.rank_lt
    have ⟨hp1, hp2⟩ := (hpath.toProdUpPath hL hsupp).proj hL
    have ⟨cu1, cu2⟩ := inClosedNbhd_center_coords hL hnu
    have ⟨cv1, cv2⟩ := inClosedNbhd_center_coords hL hnv
    -- By letter persistence in both coordinates (since ranks of v are ≤ 9 < D), a₁ = a₂ and b₁ = b₂!
    have hpers : ∀ {x y : JVert L} {l₁ l₂ : Letter L},
        JUpPath L x y →
        (x = word7 hL l₁ ∨ x = word8 hL l₁ ∨ x = word9 hL l₁) →
        (y = word7 hL l₂ ∨ y = word8 hL l₂ ∨ y = word9 hL l₂) → l₁ = l₂ := by
      intro x y l₁ l₂ hxy hx hy
      have hy_lt : y.rank < DParam L := by
        rcases hy with rfl | rfl | rfl <;> (simp only [word7, word8, word9, JVert.rank]; omega)
      have hsub : ∃ j hj7 hjD w hlen, y = JVert.word j hj7 hjD w hlen ∧ l₁ ∈ w.letters := by
        rcases hx with rfl | rfl | rfl <;>
        · rcases letter_persistence hL hxy rfl hy_lt with ⟨j, hj7, hjD, w, hlen, hyw, hs⟩
          exact ⟨j, hj7, hjD, w, hlen, hyw, hs l₁ (by simp [singleWord])⟩
      rcases hsub with ⟨j, hj7, hjD, w, hlen, hyw, hl1⟩
      rcases hy with rfl | rfl | rfl <;>
      · cases hyw; simp only [singleWord, List.mem_singleton] at hl1; exact hl1
    have ha : a₁ = a₂ := hpers hp1 cu1 cv1
    have hb : b₁ = b₂ := hpers hp2 cu2 cv2
    subst ha; subst hb
    have huv := hE_unique_in_nbhd ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
    subst huv
    exact Nat.lt_irrefl _ hlt
  -- `t ∉ S` (by crossing cut + separation!)
  have ht_not_S : ¬ S t := by
    rintro ⟨u, hup, hud, hpath⟩
    rcases hE_in_unret u ⟨hup, hud⟩ with ⟨a, b, _, hnret, hnu⟩
    have hru := inClosedNbhd_rank_bounds hL hnu
    have hru_le : prodRank u ≤ d - 4 := by omega
    have hrt_ge : (d - 4) + 1 ≤ prodRank t := by rw [ht_rank]; omega
    rcases hpath.crossing_cut hL hsupp hru_le hrt_ge with ⟨s, s', hs, hs', hys, hpus⟩
    have hs_mem : s ∈ cs :=
      mem_crossingSources_of_arc G prodRank d y hs (by omega) hys
    have hmatch : matchesCrossing s a b := separation_of_prodUpPath hL hnu hs hpus
    exact hnret ⟨s, hs_mem, hmatch⟩
  -- Define dual weights `z i = BipartiteBalance.scaled (2 ^ prodRank i) (decide (S i))`
  let disc : PVert L → Bool := fun i => @decide (S i) (Classical.propDecidable _)
  let z : PVert L → Nat := fun i => BipartiteBalance.scaled (2 ^ prodRank i) (disc i)
  -- 8. Prove `hedge` by directly instantiating `BipartiteBalance.arc_rate`!
  have hedge : ∀ i j, 0 < y i j → k i ≠ .dormant →
      2 * z j ≤ BipartiteBalance.rate (k i) (z i) := by
    intro i j hypos hki_nd
    have hplain_disc : k i ≠ .plain → disc i = false := by
      intro hnp
      have hns : ¬ S i := hS_disj_E i hnp hki_nd
      simp [disc, hns]
    have hstep : (2 ^ prodRank j = 2 * 2 ^ prodRank i ∧
                  ((disc i = true ∨ k i ≠ .plain) → disc j = true)) ∨
                 2 ^ prodRank i = 2 * 2 ^ prodRank j := by
      rcases prodRank_valid hL i j (hsupp i j hypos) with hup | hdn
      · left
        refine ⟨by rw [hup, Nat.pow_succ, Nat.mul_comm], ?_⟩
        intro hcond
        have hSj : S j := by
          rcases hcond with hdi | hnp
          · have hSi : S i := @of_decide_eq_true (S i) (Classical.propDecidable _) hdi
            rcases hSi with ⟨u, hup', hud', hpu⟩
            exact ⟨u, hup', hud', hpu.append_single hki_nd hypos hup⟩
          · exact ⟨i, hnp, hki_nd, IncPosPath.single hki_nd hypos hup⟩
        simp [disc, hSj]
      · right
        rw [hdn, Nat.pow_succ, Nat.mul_comm]
    exact BipartiteBalance.arc_rate (k i) (2 ^ prodRank i) (2 ^ prodRank j) (disc i) (disc j)
      hki_nd hplain_disc hstep
  -- 9. Invoke `BipartiteBalance.balance_certificate`!
  have hcert : BipartiteBalance.total G.verts (fun i => z i * g i) ≤
               BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (X0 hL i)) :=
    BipartiteBalance.balance_certificate G.verts y k (X0 hL) g z hbal hclass hedge
  -- 10. Evaluate LHS = 4 * 2^d
  have hkt_plain : k t = .plain := by
    have h1 : ¬ isActive t := by
      rintro ⟨⟨a, b, _, _, heq⟩, _⟩
      have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
    have h2 : ¬ isDormant t := by
      rintro ⟨⟨a, b, _, _, heq⟩, _⟩
      have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
    have h3 : ¬ isReceiver t := fun hr => (hrec_props t hr).2.2 rfl
    simp [k, h1, h2, h3]
  have hzt : z t = 4 * 2 ^ d := by
    have hd : disc t = false := by simp [disc, ht_not_S]
    simp only [z, hd, BipartiteBalance.scaled, ht_rank, Bool.false_eq_true, ite_false]
  have hlhs : BipartiteBalance.total G.verts (fun i => z i * g i) = 4 * 2 ^ d := by
    have hcon : BipartiteBalance.total G.verts (fun i => z i * g i) =
                BipartiteBalance.total G.verts (fun i => if i = t then 4 * 2 ^ d else 0) := by
      apply total_congr; intro i _
      by_cases hit : i = t
      · subst hit; simp [g, hzt]
      · simp [g, hit]
    rw [hcon, total_ite_eq G.nodup (G.complete t)]
  -- 11. Bound RHS ≤ 4 * (P0 + 3 * U * (8 * B))
  have hrhs : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (X0 hL i)) ≤
              4 * (P0Param L + 3 * UParam * (8 * BParam L)) := by
    have hz_le4 : ∀ i, z i ≤ 4 * 2 ^ prodRank i := by
      intro i; simp only [z]; cases disc i <;> simp [BipartiteBalance.scaled] <;> omega
    let origTerm : PVert L → Nat := fun i => if i = (p0 L, p0 L) then 4 * P0Param L else 0
    let retTerm : PVert L → Nat := fun i =>
      if @decide (∃ a b, Comp L a b ∧ isRetained a b ∧ i = centerVert hL a b) (Classical.propDecidable _)
      then 4 * (3 * UParam) else 0
    have hpoint : ∀ i, z i * BipartiteBalance.credit (k i) (X0 hL i) ≤ origTerm i + retTerm i := by
      intro i
      by_cases ho : i = (p0 L, p0 L)
      · subst ho
        have h1 : z (p0 L, p0 L) ≤ 4 := by
          have := hz_le4 (p0 L, p0 L); simp [prodRank, p0, JVert.rank] at this; exact this
        have h2 : BipartiteBalance.credit (k (p0 L, p0 L)) (X0 hL (p0 L, p0 L)) ≤ P0Param L := by
          rw [X0_at_origin]; cases k (p0 L, p0 L) <;> simp [BipartiteBalance.credit]
        have hmul : z (p0 L, p0 L) * BipartiteBalance.credit (k (p0 L, p0 L)) (X0 hL (p0 L, p0 L)) ≤ 4 * P0Param L :=
          Nat.mul_le_mul h1 h2
        simp only [origTerm, ite_true]; omega
      · by_cases hc : isCenter hL i
        · rcases hc with ⟨a, b, hcomp, hi_eq⟩
          have hi_cv : i = centerVert hL a b := hi_eq
          subst hi_cv
          by_cases hret : isRetained a b
          · have h1 : z (centerVert hL a b) ≤ 4 * UParam := by
              have hle := hz_le4 (centerVert hL a b)
              have h16 : 2 ^ prodRank (centerVert hL a b) = UParam := by
                rw [centerVert_rank]; rfl
              rw [h16] at hle; exact hle
            have h2 : BipartiteBalance.credit (k (centerVert hL a b)) (X0 hL (centerVert hL a b)) ≤ 3 := by
              rw [X0_at_center hL hcomp]; cases k (centerVert hL a b) <;> simp [BipartiteBalance.credit]
            have hmul : z (centerVert hL a b) * BipartiteBalance.credit (k (centerVert hL a b)) (X0 hL (centerVert hL a b)) ≤
                4 * (3 * UParam) := by
              calc _ ≤ (4 * UParam) * 3 := Nat.mul_le_mul h1 h2
                _ = 4 * (3 * UParam) := by rw [Nat.mul_assoc, Nat.mul_comm UParam 3]
            have hcond : ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' :=
              ⟨a, b, hcomp, hret, rfl⟩
            have hrt : retTerm (centerVert hL a b) = 4 * (3 * UParam) := by
              simp only [retTerm, hcond, decide_true, ite_true]
            rw [hrt]; omega
          · -- Unretained center: either `.active` or `.dormant`, so `credit = 0`!
            have hunret : isUnretCenter (centerVert hL a b) := ⟨a, b, hcomp, hret, rfl⟩
            have hcred0 : BipartiteBalance.credit (k (centerVert hL a b)) (X0 hL (centerVert hL a b)) = 0 := by
              by_cases ha : 1 ≤ BipartiteBalance.arrivals G.verts y (centerVert hL a b)
              · have hka : k (centerVert hL a b) = .active := (hk_active _).mpr ⟨hunret, ha⟩
                rw [hka]; rfl
              · have hkd : k (centerVert hL a b) = .dormant := (hk_dormant _).mpr ⟨hunret, by omega⟩
                rw [hkd]; rfl
            rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
        · have hx0 := X0_zero_of_other hL ho hc
          have hcred0 : BipartiteBalance.credit (k i) (X0 hL i) = 0 := by
            rw [hx0]; cases k i <;> rfl
          rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
    have hsum_le : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (X0 hL i)) ≤
        BipartiteBalance.total G.verts origTerm + BipartiteBalance.total G.verts retTerm := by
      rw [← total_add_fn]
      exact total_le_total G.verts _ _ (fun i _ => hpoint i)
    have ho_tot : BipartiteBalance.total G.verts origTerm = 4 * P0Param L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (4 * P0Param L)
    have hr_tot : BipartiteBalance.total G.verts retTerm ≤ 4 * (3 * UParam * (8 * BParam L)) := by
      rw [total_over_centers hL retTerm (fun p hnc => by
        have hno : ¬ ∃ a b, Comp L a b ∧ isRetained a b ∧ p = centerVert hL a b := by
          rintro ⟨a, b, hcomp, _, rfl⟩; exact hnc ⟨a, b, hcomp, rfl⟩
        simp [retTerm, hno])]
      have hrewrite : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then retTerm (centerVert hL a b) else 0)) =
          (4 * (3 * UParam)) * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b =>
              if Comp L a b ∧ @decide (isRetained a b) (Classical.propDecidable _) then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        rw [← total_scale_left]
        apply total_congr; intro b _
        by_cases hcomp : Comp L a b
        · by_cases hret : isRetained a b
          · have hcond : ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' :=
              ⟨a, b, hcomp, hret, rfl⟩
            simp [retTerm, hcomp, hret, hcond]
          · have hno : ¬ ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' := by
              rintro ⟨a', b', _, hret', heq⟩
              have ⟨ea, eb⟩ := centerVert_inj heq
              subst ea; subst eb; exact hret hret'
            simp [retTerm, hcomp, hret, hno]
        · simp [hcomp]
      rw [hrewrite]
      have hcnt := retained_count_le cs
      have hcnt8 : cs.length * BParam L ≤ 8 * BParam L := Nat.mul_le_mul_right _ hcs_len
      calc (4 * (3 * UParam)) * _
          ≤ (4 * (3 * UParam)) * (8 * BParam L) := Nat.mul_le_mul_left _ (Nat.le_trans hcnt hcnt8)
        _ = 4 * (3 * UParam * (8 * BParam L)) := Nat.mul_assoc 4 (3 * UParam) (8 * BParam L)
    rw [ho_tot] at hsum_le
    rw [Nat.mul_add]
    omega
  -- 12. Cancel factor 4 and invoke `BipartiteBalance.square_contradiction`!
  have hle_cancel : 2 ^ d ≤ P0Param L + 3 * UParam * (8 * BParam L) := by
    rw [hlhs] at hcert
    have h4 : 4 * 2 ^ d ≤ 4 * (P0Param L + 3 * UParam * (8 * BParam L)) := Nat.le_trans hcert hrhs
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  have heq_p0 : P0Param L + 24 * 65536 * BParam L + 1 = 2 ^ d := by
    unfold P0Param UParam d
    have hlt := hb.2.2.2.2
    unfold UParam at hlt
    omega
  exact BipartiteBalance.square_contradiction (P0Param L) (BParam L) (2 ^ d) heq_p0 hle_cancel

/-- Exact-budget losing witness of mass `F^2` on `J(L) □ J(L)` obtained by trimming excess from `(p0, p0)`. -/
def X0Exact {L : Nat} (hL : 4 ≤ L) : Board (PVert L) := fun p =>
  if p = (p0 L, p0 L) then 2 ^ (2 * DParam L) - 3 * (L * BParam L)
  else if @decide (isCenter hL p) (Classical.propDecidable _) then 3
  else 0

theorem X0Exact_mass_and_loss {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) = FParam L * FParam L ∧
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) (pD L, pD L) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  have h3LB_le : 3 * (L * BParam L) < 2 ^ (2 * DParam L) := by
    have h1 := hb.2.2.2.1
    have hU : 1 ≤ UParam := by unfold UParam; omega
    have h2 : 3 * (L * BParam L) ≤ 3 * (L * BParam L) * UParam := Nat.le_mul_of_pos_right _ hU
    have h3 : 2 ^ (2 * DParam L - 3) ≤ 2 ^ (2 * DParam L) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hle_board : boardLe (X0Exact hL) (X0 hL) := by
    intro p
    simp only [X0Exact, X0, P0Param]
    by_cases ho : p = (p0 L, p0 L)
    · simp only [ho, ite_true]
      have h24 : 24 * UParam * BParam L + 1 ≤ 3 * (L * BParam L) := by
        have h1 : 24 * UParam + 1 ≤ 3 * L := hb.2.1
        have hB : 1 ≤ BParam L := two_pow_pos _
        calc 24 * UParam * BParam L + 1
            ≤ 24 * UParam * BParam L + 1 * BParam L := by omega
          _ = (24 * UParam + 1) * BParam L := (Nat.add_mul _ _ _).symm
          _ ≤ (3 * L) * BParam L := Nat.mul_le_mul_right _ h1
          _ = 3 * (L * BParam L) := Nat.mul_assoc 3 L (BParam L)
      omega
    · simp only [ho, ite_false]; exact Nat.le_refl _
  have hloss : ¬ Solves G (X0Exact hL) (pD L, pD L) :=
    fun hs => X0_not_solves hL21 (solves_mono hle_board hs)
  have hmass : mass G (X0Exact hL) = FParam L * FParam L := by
    let origFn : PVert L → Nat := fun p => if p = (p0 L, p0 L) then 2 ^ (2 * DParam L) - 3 * (L * BParam L) else 0
    let centFn : PVert L → Nat := fun p => if @decide (isCenter hL p) (Classical.propDecidable _) then 3 else 0
    have hsplit : ∀ p, X0Exact hL p = origFn p + centFn p := by
      intro p; simp only [X0Exact, origFn, centFn]
      by_cases ho : p = (p0 L, p0 L)
      · subst ho; simp [p0_not_center hL]
      · simp [ho]
    unfold mass
    rw [total_congr G.verts (X0Exact hL) (fun p => origFn p + centFn p) (fun p _ => hsplit p), total_add_fn]
    rw [total_ite_eq G.nodup (G.complete (p0 L, p0 L))]
    have hc_sum : BipartiteBalance.total G.verts centFn = 3 * (L * BParam L) := by
      rw [total_over_centers hL centFn (fun p hnc => by simp [centFn, hnc])]
      have h3 : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centFn (centerVert hL a b) else 0)) =
          3 * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        rw [← total_scale_left]
        apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centFn, hc, hisc]
        · simp [hc]
      rw [h3, total_comp_pairs L]
    rw [hc_sum]
    have hFsq : FParam L * FParam L = 2 ^ (2 * DParam L) := by
      unfold FParam; rw [← Nat.pow_add]; congr 1; omega
    rw [hFsq]; omega
  exact ⟨hmass, hloss⟩

end

end BipartiteSquare
