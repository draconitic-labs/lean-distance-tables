module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# A two-pattern obstruction for grades based on distance

Higher grades are better. Credits are eight times the excess over
one half. A tie for first with four children has zero excess. A tie
with three is assigned at most 5/8, a tie with two at most 1.

The statement concerns a sufficient local test and does not give
an upper bound on opposition in general elections.
-/

@[expose] public section
namespace DistanceTable
open Finset

/-- Credit against (a,b,b,b) for a parent graded b. -/
def A (a b : ℤ) : ℤ := if a > b then -4 else if a = b then 0 else 1

/-- Credit against (a,b,b,c) for a parent graded b. -/
def B (a b c : ℤ) : ℤ :=
  if a > b ∨ c > b then -4
  else if a = b ∧ c = b then 0
  else if a = b ∨ c = b then 1
  else 4

/-- The gain of changing from a common grade a to b against four copies of a. -/
def shiftGain (a b : ℤ) : ℤ := if a < b then 4 else if a = b then 0 else -4

def drop (a b : ℤ) : ℤ := if b < a then 1 else 0

theorem step (a b c : ℤ) :
    3*A a b + B a b c ≤ shiftGain a b - shiftGain b c - 8*drop a b := by
  rcases lt_trichotomy a b with h|h|h <;>
    rcases lt_trichotomy b c with g|g|g <;>
      unfold A B shiftGain drop <;> split_ifs <;> omega

def falls (u : ℕ → ℤ) (m : ℕ) := ∑ i ∈ range m, drop (u i) (u (i+1))

def value (u : ℕ → ℤ) (i : ℕ) :=
  3*A (u i) (u (i+1)) + B (u i) (u (i+1)) (u (i+2))

theorem telescope (u : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ range m, value u i ≤
      shiftGain (u 0) (u 1) - shiftGain (u m) (u (m+1)) - 8*falls u m := by
  induction m with
  | zero => simp [falls]
  | succ n ih =>
    have h := step (u n) (u (n+1)) (u (n+2))
    rw [sum_range_succ]
    unfold falls at *
    rw [sum_range_succ]
    unfold value
    unfold value at ih
    rw [show n+1+1 = n+2 from rfl]
    omega

theorem boundary (u : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    shiftGain (u m) (u 0) + shiftGain (u 0) (u 1) ≤ 8*falls u m := by
  by_cases h : 0 < falls u m
  · unfold shiftGain
    split_ifs <;> omega
  have hh : ∀ k < m, u k ≤ u (k+1) := by
    intro k hk
    have e : drop (u k) (u (k+1)) ≤ falls u m :=
      single_le_sum (f := fun j ↦ drop (u j) (u (j+1)))
        (fun j _ ↦ by unfold drop; split <;> omega) (mem_range.mpr hk)
    unfold drop at e
    split at e <;> omega
  have mono : ∀ j ≤ m, 1 ≤ j → u 1 ≤ u j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj _
      by_cases h0 : j = 0
      · simp [h0]
      exact le_trans (ih (by omega) (by omega)) (hh j (by omega))
  have h0 := hh 0 hm
  have h1 := mono m le_rfl hm
  have h2 : 0 ≤ falls u m := sum_nonneg (fun i _ ↦ by unfold drop; split <;> omega)
  unfold shiftGain
  split_ifs <;> omega

/-- The last grade is the inactive grade and is extended constantly. -/
theorem obstruction (u : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) (tail : u (m+1) = u m) :
    shiftGain (u m) (u 0) + ∑ i ∈ range m, value u i ≤ 0 := by
  have h := telescope u m
  have h0 : shiftGain (u m) (u (m+1)) = 0 := by simp [tail, shiftGain]
  have := boundary u hm
  omega

/-- Any nonnegative integer mixture, including any rational mixture after
clearing denominators, fails to make the weighted test strictly positive. -/
theorem mixture {I : Type*} (s : Finset I) (weight : I → ℕ) (u : I → ℕ → ℤ)
    {m : ℕ} (hm : 1 ≤ m) (tail : ∀ i ∈ s, u i (m+1) = u i m) :
    ∑ i ∈ s, (weight i : ℤ) *
      (shiftGain (u i m) (u i 0) + ∑ j ∈ range m, value (u i) j) ≤ 0 := by
  apply sum_nonpos
  intro i hi
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (obstruction _ hm (tail i hi))

/-!
## An acyclic family with two shared subtrees

Multiply the excess over half by 104. A win earns 52, and a loss
earns −52. The upper credits for ties with two, three and four
children are 26, 12 and 0. Ties with one get full credit.
-/

namespace Fork

/-- Potential relative to the inactive grade t. -/
def potential (b t : ℤ) : ℤ := if b < t then -13 else if b = t then 0 else 26

/-- A return to the inactive grade. -/
def fee (a b t : ℤ) : ℤ := if b = t ∧ a ≠ t then 1 else 0

/-- Seed at the root, with all four children inactive. -/
def seed (a t : ℤ) : ℤ := if a < t then -52 else if a = t then 0 else 52

/-- Grade b against (a,t,t,t). -/
def upper (a b t : ℤ) : ℤ :=
  if a > b ∨ t > b then -52
  else if t = b then (if a = b then 0 else 12)
  else 52

/-- Grade b against (a,b,b,t). -/
def lower (a b t : ℤ) : ℤ :=
  if a > b ∨ t > b then -52
  else if t = b then (if a = b then 0 else 12)
  else if a = b then 12 else 26

/-- The sum for a single seed at the root or one of its four children. -/
def start (a b t : ℤ) : ℤ := seed a t + 2*upper a b t + 2*lower a b t

theorem branch_bound (a b t : ℤ) :
    lower a b t + fee a b t ≤ 2*potential b t - potential a t := by
  unfold lower fee potential
  split_ifs <;> omega

theorem start_bound (a b t : ℤ) :
    start a b t + 4*fee a b t ≤ 8*potential b t := by
  unfold start seed upper lower fee potential
  split_ifs <;> omega

/-- The sum for one seed down to distance n+1. The first two levels give
`start`. There are 8 vertices at distance 2, then twice as many each time. -/
def total (u : ℕ → ℤ) (t : ℤ) (n : ℕ) : ℤ :=
  start (u 0) (u 1) t +
    ∑ i ∈ range n, (8 * 2^i) * lower (u (i+1)) (u (i+2)) t

theorem partial_bound (u : ℕ → ℤ) (t : ℤ) (n : ℕ) :
    total u t n ≤ 8 * 2^n * potential (u (n+1)) t ∧
    (8 * 2^n * potential (u (n+1)) t < total u t n + 4 →
       u (n+1) = t → ∀ i ≤ n+1, u i = t) := by
  induction n with
  | zero =>
    have h := start_bound (u 0) (u 1) t
    simp only [total, range_zero, sum_empty, add_zero, pow_zero, mul_one, Nat.zero_add]
    unfold fee at h
    constructor
    · split at h <;> omega
    · intro he hb i hi
      have ha : u 0 = t := by split at h <;> omega
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · exact ha
      · exact hb
  | succ n ih =>
    have h := branch_bound (u (n+1)) (u (n+2)) t
    have hp : (1 : ℤ) ≤ 2^n := one_le_pow₀ (by decide)
    have hf : 0 ≤ fee (u (n+1)) (u (n+2)) t := by unfold fee; split <;> omega
    have hstep :
        total u t (n+1) + 4*fee (u (n+1)) (u (n+2)) t ≤
        8 * 2^(n+1) * potential (u (n+2)) t +
          (total u t n - 8 * 2^n * potential (u (n+1)) t) := by
      unfold total
      rw [sum_range_succ, pow_succ]
      have h1 := mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ 8*2^n from by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show (4 : ℤ) ≤ 8*2^n from by omega) hf
      linarith only [h1, h2]
    rw [show n+1+1 = n+2 from rfl]
    constructor
    · have := ih.1
      omega
    · intro he hb i hi
      have h0 := ih.1
      have h1 : u (n+1) = t := by unfold fee at hstep; split at hstep <;> omega
      by_cases hx : i = n+2
      · subst i; exact hb
      apply ih.2 _ h1 i (by omega)
      omega

theorem nonpositive (u : ℕ → ℤ) (n : ℕ) :
    total u (u (n+1)) n ≤ 0 := by
  simpa [potential] using (partial_bound u (u (n+1)) n).1

/-- Any nonconstant table incurs a loss of at least 4/104 = 1/26 in
the sum over the one-seed placements. -/
theorem strict (u : ℕ → ℤ) (n : ℕ) (hu : ∃ i ≤ n+1, u i ≠ u (n+1)) :
    total u (u (n+1)) n ≤ -4 := by
  obtain ⟨i, hi, h⟩ := hu
  have he := (partial_bound u (u (n+1)) n).2
  simp only [potential, lt_self_iff_false, ↓reduceIte, mul_zero] at he
  by_contra! hn
  exact h (he (by omega) trivial i hi)

end Fork

end DistanceTable
