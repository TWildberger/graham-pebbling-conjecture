/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module
public import GrahamPebbling.Balance

@[expose] public section

namespace BipartiteSquare

/-!
# Ordinary Graph Pebbling Model (`Model.lean`)
Core Lean 4.34.1 formalization.

Defines finite simple undirected graphs, connectivity, bipartiteness,
ordinary pebbling moves preserving all other vertices, finite reachability
(including zero moves), target solvability, upward monotonicity, disjoint-stock
superposition, exact ordinary pebbling price, Cartesian products, and universal
Graham's pebbling conjecture.
-/

/-- Finite simple undirected graph with explicit duplicate-free vertex enumeration. -/
structure Graph (V : Type) where
  verts : List V
  nodup : verts.Nodup
  complete : ∀ v : V, v ∈ verts
  adj : V → V → Prop
  irrefl : ∀ v, ¬ adj v v
  symm : ∀ {u v}, adj u v → adj v u

/-- Walks in a graph (used for connectivity and simple paths). -/
inductive Walk {V : Type} (G : Graph V) : V → V → Prop where
  | refl (v : V) : Walk G v v
  | step {u v w : V} : G.adj u v → Walk G v w → Walk G u w

theorem Walk.trans {V : Type} {G : Graph V} {u v w : V}
    (h1 : Walk G u v) (h2 : Walk G v w) : Walk G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Walk.step hadj (ih h2)

theorem Walk.symm {V : Type} {G : Graph V} {u v : V}
    (h : Walk G u v) : Walk G v u := by
  induction h with
  | refl v => exact Walk.refl v
  | step hadj _ ih => exact ih.trans (Walk.step (G.symm hadj) (Walk.refl _))

/-- A graph is connected if every pair of vertices is joined by a walk. -/
def Connected {V : Type} (G : Graph V) : Prop :=
  ∀ u v : V, Walk G u v

/-- A graph is bipartite if it admits a proper 2-coloring. -/
def Bipartite {V : Type} (G : Graph V) : Prop :=
  ∃ col : V → Bool, ∀ u v, G.adj u v → col u ≠ col v

/-- A pebble configuration (board) assigns a natural number of pebbles to each vertex. -/
abbrev Board (V : Type) := V → Nat

/-- Total mass of a board, defined directly using `BipartiteBalance.total` over `G.verts`. -/
def mass {V : Type} (G : Graph V) (C : Board V) : Nat :=
  BipartiteBalance.total G.verts C

/-- Pointwise board addition, comparison, and indicator board. -/
def boardAdd {V : Type} (A B : Board V) : Board V := fun v => A v + B v
def boardLe {V : Type} (A B : Board V) : Prop := ∀ v, A v ≤ B v

/-- One ordinary legal pebbling move along an edge `u ~ v`, preserving all other counts. -/
inductive Step {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | move {C C' : Board V} (u v : V)
      (hadj : G.adj u v)
      (hge : 2 ≤ C u)
      (hu : C' u = C u - 2)
      (hv : C' v = C v + 1)
      (hother : ∀ w, w ≠ u → w ≠ v → C' w = C w) :
      Step G C C'

/-- Arbitrary finite legal pebbling sequence (including zero moves). -/
inductive Reach {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | refl (C : Board V) : Reach G C C
  | step {C₁ C₂ C₃ : Board V} : Step G C₁ C₂ → Reach G C₂ C₃ → Reach G C₁ C₃

theorem Reach.single {V : Type} {G : Graph V} {C₁ C₂ : Board V}
    (h : Step G C₁ C₂) : Reach G C₁ C₂ :=
  Reach.step h (Reach.refl _)

theorem Reach.trans {V : Type} {G : Graph V} {C₁ C₂ C₃ : Board V}
    (h1 : Reach G C₁ C₂) (h2 : Reach G C₂ C₃) : Reach G C₁ C₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Reach.step hs (ih h2)

/-- A board `C` solves target `t` if some reachable board places at least one pebble on `t`. -/
def Solves {V : Type} (G : Graph V) (C : Board V) (t : V) : Prop :=
  ∃ C', Reach G C C' ∧ 1 ≤ C' t

/-- Adding an untouched surplus board preserves single legal steps. -/
theorem Step.add_right {V : Type} {G : Graph V} {C₁ C₂ S : Board V}
    (h : Step G C₁ C₂) : Step G (boardAdd C₁ S) (boardAdd C₂ S) := by
  cases h with
  | move u v hadj hge hu hv hother =>
    refine Step.move u v hadj ?_ ?_ ?_ ?_
    · simp only [boardAdd]; omega
    · simp only [boardAdd]; omega
    · simp only [boardAdd]; omega
    · intro w hwu hwv
      simp only [boardAdd, hother w hwu hwv]

/-- Adding an untouched surplus board preserves arbitrary finite reachability. -/
theorem Reach.add_right {V : Type} {G : Graph V} {C₁ C₂ S : Board V}
    (h : Reach G C₁ C₂) : Reach G (boardAdd C₁ S) (boardAdd C₂ S) := by
  induction h with
  | refl _ => exact Reach.refl _
  | step hs _ ih => exact Reach.step (hs.add_right) ih

theorem Reach.add_left {V : Type} {G : Graph V} {C₁ C₂ S : Board V}
    (h : Reach G C₁ C₂) : Reach G (boardAdd S C₁) (boardAdd S C₂) := by
  have hcomm : ∀ A B : Board V, boardAdd A B = boardAdd B A := by
    intro A B; funext x; simp [boardAdd, Nat.add_comm]
  rw [hcomm S C₁, hcomm S C₂]
  exact h.add_right

/-- Superposition of two independent legal plays on disjoint sub-stocks. -/
theorem Reach.superpose {V : Type} {G : Graph V} {A₁ A₂ B₁ B₂ : Board V}
    (hA : Reach G A₁ A₂) (hB : Reach G B₁ B₂) :
    Reach G (boardAdd A₁ B₁) (boardAdd A₂ B₂) :=
  (hA.add_right).trans (hB.add_left)

/-- Upward monotonicity of reachability: a pointwise larger board can replicate any play. -/
theorem Reach.mono {V : Type} {G : Graph V} {C₁ C₂ C₁' : Board V}
    (hle : boardLe C₁ C₂) (hr : Reach G C₁ C₁') :
    ∃ C₂', Reach G C₂ C₂' ∧ boardLe C₁' C₂' := by
  let S : Board V := fun v => C₂ v - C₁ v
  have heq : boardAdd C₁ S = C₂ := by
    funext v
    have hv := hle v
    simp only [boardAdd, S]
    omega
  refine ⟨boardAdd C₁' S, ?_, ?_⟩
  · rw [← heq]
    exact hr.add_right
  · intro v
    simp only [boardAdd]
    omega

/-- Upward monotonicity of target solvability. -/
theorem solves_mono {V : Type} {G : Graph V} {C₁ C₂ : Board V} {t : V}
    (hle : boardLe C₁ C₂) (hs : Solves G C₁ t) : Solves G C₂ t := by
  rcases hs with ⟨C₁', hr, ht⟩
  rcases hr.mono hle with ⟨C₂', hr', hle'⟩
  exact ⟨C₂', hr', Nat.le_trans ht (hle' t)⟩

/-- Helper lemmas for `BipartiteBalance.total`. -/
theorem total_nil {V : Type} (f : V → Nat) :
    BipartiteBalance.total [] f = 0 := rfl

theorem total_cons {V : Type} (a : V) (t : List V) (f : V → Nat) :
    BipartiteBalance.total (a :: t) f = f a + BipartiteBalance.total t f := rfl

theorem total_zero {V : Type} (l : List V) :
    BipartiteBalance.total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [total_cons, ih]

theorem total_le_total {V : Type} (l : List V) (f g : V → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    BipartiteBalance.total l f ≤ BipartiteBalance.total l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [total_cons, total_cons]
    have ha := h a (List.Mem.head t)
    have ht := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem total_congr {V : Type} (l : List V) (f g : V → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    BipartiteBalance.total l f = BipartiteBalance.total l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [total_cons, total_cons, h a (List.Mem.head t),
      ih (fun x hx => h x (List.Mem.tail a hx))]

theorem total_append {V : Type} (l₁ l₂ : List V) (f : V → Nat) :
    BipartiteBalance.total (l₁ ++ l₂) f = BipartiteBalance.total l₁ f + BipartiteBalance.total l₂ f := by
  induction l₁ with
  | nil => rw [List.nil_append, total_nil, Nat.zero_add]
  | cons a t ih =>
    rw [List.cons_append, total_cons, total_cons, ih, Nat.add_assoc]

theorem total_map {V W : Type} (l : List V) (φ : V → W) (f : W → Nat) :
    BipartiteBalance.total (l.map φ) f = BipartiteBalance.total l (fun x => f (φ x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, total_cons, total_cons, ih]

theorem total_flatMap {V W : Type} (l : List V) (g : V → List W) (f : W → Nat) :
    BipartiteBalance.total (l.flatMap g) f = BipartiteBalance.total l (fun x => BipartiteBalance.total (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, total_append, total_cons, ih]

theorem total_eq_zero_of_all_zero {V : Type} (l : List V) (f : V → Nat)
    (h : ∀ x ∈ l, f x = 0) : BipartiteBalance.total l f = 0 := by
  rw [total_congr l f (fun _ => 0) h, total_zero]

theorem single_le_total {V : Type} {l : List V} {v : V} (hv : v ∈ l) (f : V → Nat) :
    f v ≤ BipartiteBalance.total l f := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    rw [total_cons]
    cases hv with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

/-- Exact value of `BipartiteBalance.total` on a duplicate-free list when `f` vanishes off `v`. -/
theorem total_ite_eq {V : Type} [DecidableEq V] {l : List V}
    (hnodup : l.Nodup) {v : V} (hv : v ∈ l) (c : Nat) :
    BipartiteBalance.total l (fun x => if x = v then c else 0) = c := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not_in, htnodup⟩
    rw [total_cons]
    cases hv with
    | head =>
      have hrest : BipartiteBalance.total t (fun x => if x = v then c else 0) = 0 := by
        apply total_eq_zero_of_all_zero
        intro x hx
        have hne : x ≠ v := fun h => ha_not_in (h ▸ hx)
        simp [hne]
      simp [hrest]
    | tail _ hmem =>
      have hne : a ≠ v := fun h => ha_not_in (h ▸ hmem)
      simp only [hne, ite_false, Nat.zero_add]
      exact ih htnodup hmem

/-- Counting elements satisfying a decidable predicate on a list equals `BipartiteBalance.total` of 0/1. -/
theorem total_const_one {V : Type} (l : List V) :
    BipartiteBalance.total l (fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [total_cons, ih, List.length_cons, Nat.add_comm]

theorem total_scale_right {V : Type} (l : List V) (f : V → Nat) (c : Nat) :
    BipartiteBalance.total l (fun x => f x * c) = BipartiteBalance.total l f * c := by
  induction l with
  | nil => rw [total_nil, total_nil, Nat.zero_mul]
  | cons a t ih => rw [total_cons, total_cons, ih, Nat.add_mul]

/-- Decreasing total mass by dropping excess pebbles (used to relate `≥ P` and `= P`). -/
theorem exists_subboard_of_le_mass {V : Type} [DecidableEq V]
    (l : List V) (hnodup : l.Nodup) (C : Board V) (M : Nat)
    (hM : M ≤ BipartiteBalance.total l C) :
    ∃ C' : Board V, boardLe C' C ∧
      (∀ v, v ∉ l → C' v = 0) ∧
      BipartiteBalance.total l C' = M := by
  induction l generalizing M with
  | nil =>
    rw [total_nil] at hM
    have hM0 : M = 0 := by omega
    subst hM0
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, rfl⟩
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not, htnodup⟩
    rw [total_cons] at hM
    let mA := min M (C a)
    let mT := M - mA
    have hmT : mT ≤ BipartiteBalance.total t C := by omega
    rcases ih htnodup mT hmT with ⟨C_t, hle_t, hzero_t, htot_t⟩
    refine ⟨fun v => if v = a then mA else C_t v, ?_, ?_, ?_⟩
    · intro v
      by_cases hva : v = a
      · subst hva; simp only [ite_true]; omega
      · simp only [hva, ite_false]; exact hle_t v
    · intro v hv
      have hva : v ≠ a := fun h => hv (h ▸ List.Mem.head t)
      have hvt : v ∉ t := fun h => hv (List.Mem.tail a h)
      simp only [hva, ite_false]
      exact hzero_t v hvt
    · rw [total_cons]
      simp only [ite_true]
      have hcongr : BipartiteBalance.total t (fun v => if v = a then mA else C_t v) = BipartiteBalance.total t C_t := by
        apply total_congr
        intro x hx
        have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
        simp [hxa]
      rw [hcongr, htot_t]
      omega

/-- `HasUpperPrice G P` means every board of mass at least `P` solves every target. -/
def HasUpperPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  ∀ (C : Board V) (t : V), P ≤ mass G C → Solves G C t

/-- Equivalent exact-mass characterization of `HasUpperPrice`. -/
theorem hasUpperPrice_of_exact {V : Type} [DecidableEq V] {G : Graph V} {P : Nat}
    (h : ∀ (C : Board V) (t : V), mass G C = P → Solves G C t) :
    HasUpperPrice G P := by
  intro C t hle
  rcases exists_subboard_of_le_mass G.verts G.nodup C P hle with ⟨C', hC'le, _, hmass⟩
  exact solves_mono hC'le (h C' t hmass)

/-- Exact ordinary pebbling number `π(G) = P`: every mass `≥ P` solves every target,
    and some board of mass `P - 1` fails to solve some target. -/
def HasExactPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  1 ≤ P ∧ HasUpperPrice G P ∧ ∃ (C : Board V) (t : V), mass G C + 1 = P ∧ ¬ Solves G C t

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, ht⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    exact ha (hinj x a hfx ▸ hx)

/-- Cartesian product `G □ H` of two finite simple graphs. -/
def Cart {V W : Type} (G : Graph V) (H : Graph W) : Graph (V × W) where
  verts := G.verts.flatMap (fun u => H.verts.map (fun v => (u, v)))
  nodup := by
    have aux : ∀ (l₁ : List V) (l₂ : List W), l₁.Nodup → l₂.Nodup →
        (l₁.flatMap (fun u => l₂.map (fun v => (u, v)))).Nodup := by
      intro l₁ l₂ h₁ h₂
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at h₁
        rcases h₁ with ⟨ha, ht⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih ht, ?_⟩
        · exact nodup_map_inj (fun x y hxy => (Prod.mk.inj hxy).2) h₂
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx
          rw [List.mem_flatMap] at hy
          rcases hx with ⟨v₁, _, rfl⟩
          rcases hy with ⟨u₂, hu₂, hmem⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨v₂, _, hpair⟩
          have hu : u₂ = a := (Prod.mk.inj hpair).1
          exact ha (hu ▸ hu₂)
    exact aux G.verts H.verts G.nodup H.nodup
  complete := by
    intro ⟨u, v⟩
    rw [List.mem_flatMap]
    refine ⟨u, G.complete u, ?_⟩
    rw [List.mem_map]
    exact ⟨v, H.complete v, rfl⟩
  adj := fun p q => (p.1 = q.1 ∧ H.adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.adj p.1 q.1)
  irrefl := by
    intro ⟨u, v⟩ h
    rcases h with ⟨_, hh⟩ | ⟨_, hg⟩
    · exact H.irrefl v hh
    · exact G.irrefl u hg
  symm := by
    intro p q h
    rcases h with ⟨h1, hh⟩ | ⟨h2, hg⟩
    · exact Or.inl ⟨h1.symm, H.symm hh⟩
    · exact Or.inr ⟨h2.symm, G.symm hg⟩

theorem Cart.walk_left {V W : Type} {G : Graph V} {H : Graph W}
    {u₁ u₂ : V} (v : W) (hw : Walk G u₁ u₂) : Walk (Cart G H) (u₁, v) (u₂, v) := by
  induction hw with
  | refl u => exact Walk.refl (u, v)
  | @step a b c hadj _ ih =>
    exact Walk.step (v := (b, v)) (Or.inr ⟨rfl, hadj⟩) ih

theorem Cart.walk_right {V W : Type} {G : Graph V} {H : Graph W}
    (u : V) {v₁ v₂ : W} (hw : Walk H v₁ v₂) : Walk (Cart G H) (u, v₁) (u, v₂) := by
  induction hw with
  | refl v => exact Walk.refl (u, v)
  | @step a b c hadj _ ih =>
    exact Walk.step (v := (u, b)) (Or.inl ⟨rfl, hadj⟩) ih

theorem Cart.connected {V W : Type} {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) : Connected (Cart G H) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  exact (Cart.walk_left v₁ (hG u₁ u₂)).trans (Cart.walk_right u₂ (hH v₁ v₂))

theorem Cart.bipartite {V W : Type} {G : Graph V} {H : Graph W}
    (hG : Bipartite G) (hH : Bipartite H) : Bipartite (Cart G H) := by
  rcases hG with ⟨cG, hcG⟩
  rcases hH with ⟨cH, hcH⟩
  refine ⟨fun p => xor (cG p.1) (cH p.2), ?_⟩
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hadj
  rcases hadj with ⟨h1, hHadj⟩ | ⟨h2, hGadj⟩
  · subst h1
    have hne := hcH v₁ v₂ hHadj
    cases cG u₁ <;> cases cH v₁ <;> cases cH v₂ <;> simp_all
  · subst h2
    have hne := hcG u₁ u₂ hGadj
    cases cG u₁ <;> cases cG u₂ <;> cases cH v₁ <;> simp_all

/-- Ordinary universal Graham's pebbling conjecture for all finite connected graphs. -/
def UniversalGraham : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (P Q : Nat),
    Connected G → Connected H →
    HasUpperPrice G P → HasUpperPrice H Q →
    HasUpperPrice (Cart G H) (P * Q)

/-- Specialization of Graham's conjecture to Cartesian squares of identical connected bipartite graphs. -/
def UniversalGrahamSquareBipartite : Prop :=
  ∀ (V : Type) (G : Graph V) (P : Nat),
    Connected G → Bipartite G → HasUpperPrice G P →
    HasUpperPrice (Cart G G) (P * P)

theorem universalGraham_implies_square_bipartite :
    UniversalGraham → UniversalGrahamSquareBipartite := by
  intro h V G P hconn _ hP
  exact h V V G G P P hconn hconn hP hP

/-- Refutation bridge: exhibiting one finite connected bipartite graph `G` with
    `HasUpperPrice G P` and a losing board of mass `≥ P * P` on `Cart G G`
    refutes both `UniversalGrahamSquareBipartite` and `UniversalGraham`. -/
theorem refute_graham_from_square_witness {V : Type} (G : Graph V) (P : Nat)
    (hconn : Connected G) (hbip : Bipartite G) (hprice : HasUpperPrice G P)
    (X : Board (V × V)) (t : V × V)
    (hmass : P * P ≤ mass (Cart G G) X)
    (hlose : ¬ Solves (Cart G G) X t) :
    ¬ UniversalGrahamSquareBipartite ∧ ¬ UniversalGraham := by
  have h1 : ¬ UniversalGrahamSquareBipartite := by
    intro hG
    exact hlose (hG V G P hconn hbip hprice X t hmass)
  exact ⟨h1, fun h => h1 (universalGraham_implies_square_bipartite h)⟩

end BipartiteSquare
