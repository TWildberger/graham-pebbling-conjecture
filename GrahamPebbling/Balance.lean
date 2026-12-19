/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/
module

@[expose] public section

/- Core Lean only. A conditional integer balance certificate.
   Flow is the original integral arc count. The column sum seen by the
   inequality omits arcs from dormant centers. No execution of the
   resulting vector as a legal history is assumed. -/
namespace BipartiteBalance

variable {V : Type}

def total (l : List V) (f : V → Nat) : Nat :=
  (l.map f).sum

@[simp] theorem total_nil (f : V → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (v : V) (l : List V) (f : V → Nat) :
    total (v :: l) f = f v + total l f := by simp [total]

theorem total_add (l : List V) (f g : V → Nat) :
    total l (fun v => f v + g v) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total_cons, ih]; omega

theorem total_mul (l : List V) (c : Nat) (f : V → Nat) :
    total l (fun v => c * f v) = c * total l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih, Nat.mul_add]

theorem total_mono (l : List V) (f g : V → Nat)
    (h : ∀ i, f i ≤ g i) : total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons v l ih => exact Nat.add_le_add (h v) ih

theorem exchange (l r : List V) (f : V → V → Nat) :
    total l (fun i => total r (f i)) =
    total r (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil =>
    simp only [total_nil]
    induction r with
    | nil => rfl
    | cons a r ih => simp only [total_cons]; omega
  | cons a l ih =>
    simp only [total_cons]
    rw [ih, total_add]

inductive Kind where
  | plain
  | active
  | dormant
  | receiver
  deriving DecidableEq

-- a is all arrivals, b is arrivals remaining after ignoring dormant sources.
-- g is required final stock. k distinguishes original, undeleted sites.
def Local (k : Kind) (x g a b : Nat) : Prop :=
  match k with
  | .plain => a = b
  | .active => x = 3 ∧ g = 0 ∧ 0 < a ∧ a = b
  | .dormant => x = 3 ∧ g = 0 ∧ a = 0 ∧ b = 0
  | .receiver => x = 0 ∧ g = 0 ∧ a = b + 1

def credit (k : Kind) (x : Nat) : Nat :=
  if k = .plain then x else 0

def rate (k : Kind) (z : Nat) : Nat :=
  match k with
  | .plain => 4*z
  | .active | .receiver => z
  | .dormant => 0

def incoming (k : Kind) (y : Nat) : Nat :=
  if k = .dormant then 0 else y

theorem local_balance (k : Kind) (x g a b m z : Nat)
    (hc : Local k x g a b) (h : 2*m + g ≤ x+a) :
    rate k z * m + 2*z*g ≤ 2*z*credit k x + 2*z*b := by
  cases k with
  | plain =>
    change a = b at hc
    subst b
    have hh := Nat.mul_le_mul_left (2*z) h
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm] at hh
    have he : 2*z*m*2 = 4*z*m := by rw [Nat.mul_comm _ 2, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [he] at hh
    simpa [rate,credit] using hh
  | active =>
    change x = 3 ∧ g = 0 ∧ 0 < a ∧ a = b at hc
    have hm : m ≤ 2*b := by omega
    have hmul := Nat.mul_le_mul_left z hm
    rw [← Nat.mul_assoc, Nat.mul_comm z 2] at hmul
    simp only [rate,credit,hc.2.1,Nat.mul_zero,Nat.add_zero]
    omega
  | dormant =>
    change x = 3 ∧ g = 0 ∧ a = 0 ∧ b = 0 at hc
    simp [rate,hc.2.1]
  | receiver =>
    change x = 0 ∧ g = 0 ∧ a = b+1 at hc
    have hm : m ≤ 2*b := by omega
    have hmul := Nat.mul_le_mul_left z hm
    rw [← Nat.mul_assoc, Nat.mul_comm z 2] at hmul
    simp only [rate,hc.2.1,Nat.mul_zero,Nat.add_zero]
    omega

def arrivals (l : List V) (y : V → V → Nat) (j : V) :=
  total l (fun i => y i j)

def usable (l : List V) (y : V → V → Nat) (k : V → Kind) (j : V) :=
  total l (fun i => incoming (k i) (y i j))

theorem balance_certificate (l : List V) (y : V → V → Nat)
    (k : V → Kind) (x g z : V → Nat)
    (hbalance : ∀ i, 2 * total l (y i) + g i ≤ x i + arrivals l y i)
    (hclass : ∀ i, Local (k i) (x i) (g i) (arrivals l y i) (usable l y k i))
    (hedge : ∀ i j, 0 < y i j → k i ≠ .dormant → 2 * z j ≤ rate (k i) (z i)) :
    total l (fun i => z i * g i) ≤ total l (fun i => z i * credit (k i) (x i)) := by
  have hc : total l (fun j => 2*z j * usable l y k j) ≤
            total l (fun i => rate (k i) (z i) * total l (y i)) := by
    unfold usable
    simp only [← total_mul]
    rw [exchange]
    apply total_mono
    intro i
    apply total_mono
    intro j
    by_cases hk : k i = .dormant
    · simp [incoming,hk]
    simp only [incoming, ite_eq_right hk]
    by_cases hy : 0 < y i j
    · exact Nat.mul_le_mul_right (y i j) (hedge i j hy hk)
    · have hz : y i j = 0 := by omega
      simp [hz]
  have hv := total_mono l _ _ (fun i => local_balance (k i) (x i) (g i) (arrivals l y i)
    (usable l y k i) (total l (y i)) (z i) (hclass i) (hbalance i))
  rw [total_add, total_add] at hv
  have ho : total l (fun i => 2*z i*g i) ≤
            total l (fun i => 2*z i*credit (k i) (x i)) := by omega
  simp only [Nat.mul_assoc, total_mul] at ho
  omega

-- Only an upward move out of an exceptional or discounted site
-- must land in the discounted set. Downward moves are arbitrary.
def scaled (w : Nat) (discount : Bool) := if discount then w else 4*w

theorem arc_rate (k : Kind) (w v : Nat) (d e : Bool)
    (hn : k ≠ .dormant)
    (hs : k ≠ .plain → d = false)
    (hstep : (v = 2*w ∧ ((d = true ∨ k ≠ .plain) → e = true)) ∨ w = 2*v) :
    2 * scaled v e ≤ rate k (scaled w d) := by
  cases k <;> cases d <;> cases e <;> simp [scaled,rate] at * <;> omega

theorem crossing_count (ordinary ceiling count : Nat)
    (h : ordinary = 8 * ceiling)
    (hb : count * ceiling < ordinary + ceiling) : count ≤ 8 := by
  apply Nat.le_of_not_gt
  intro hf
  have h9 : 9 ≤ count := by omega
  have hi := Nat.mul_le_mul_right ceiling h9
  omega

theorem square_contradiction (p₀ b f : Nat)
    (heq : p₀ + 24 * 65536 * b + 1 = f)
    (hwin : f ≤ p₀ + 3 * 65536 * (8 * b)) : False := by omega

theorem scalar_contradiction (p₀ b f extra : Nat)
    (hb : extra < b)
    (heq : p₀ + 3 * (2097152 * b) = f + extra)
    (hwin : f ≤ p₀ + 3 * 65536 * (8 * b)) : False := by omega

end BipartiteBalance

