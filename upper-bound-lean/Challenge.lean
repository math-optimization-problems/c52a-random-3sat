module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Tao Optimization Constant `52a` (`C_52a ≤ 4267 / 1000 < 4.490`)

This Mathlib-only Challenge file defines the random 3-SAT proper-clause model
(`8 * Nat.choose n 3` clauses on three distinct variables from `Fin n`, sampled i.i.d.
with replacement), the satisfiability probability `satProb n m`, and the upper
satisfiability threshold `C52aUpperThreshold` matching `teorth/optimizationproblems`
constant `52a` (maintained by Damek Davis, Paata Ivanisvili, and Terence Tao:
https://teorth.github.io/optimizationproblems/constants/52a.html).

This file states:
1. `c52a_card_clause3`: exact clause-space cardinality `Fintype.card (Clause3 n) = 8 * Nat.choose n 3`;
2. `c52a_unsat_whp`: for every `r ≥ 4267 / 1000`, `satProb n ⌊r * n⌋₊ → 0` as `n → ∞`;
3. `c52a_upper_bound`: `C52aUpperThreshold ≤ 4267 / 1000`;
4. `c52a_lt_dkmp2009`: `C52aUpperThreshold < 449 / 100`.
-/

namespace Constant52a

/-- Proper 3-clause on `Fin n`: three strictly increasing variable indices together with
three target literal polarities (`8 * Nat.choose n 3` clauses in total). -/
abbrev Clause3 (n : ℕ) : Type :=
  { c : (Fin 3 → Fin n) × (Fin 3 → Bool) // c.1 0 < c.1 1 ∧ c.1 1 < c.1 2 }

/-- A Boolean assignment `σ` satisfies `c` iff at least one literal of `c` evaluates to `true`. -/
def evalClause3 {n : ℕ} (c : Clause3 n) (σ : Fin n → Bool) : Bool :=
  (σ (c.1.1 0) == c.1.2 0) || (σ (c.1.1 1) == c.1.2 1) || (σ (c.1.1 2) == c.1.2 2)

/-- A 3-CNF formula `F : Fin m → Clause3 n` is satisfiable iff some assignment satisfies every clause. -/
def isSatisfiable {n m : ℕ} (F : Fin m → Clause3 n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ j : Fin m, evalClause3 (F j) σ = true

/-- Decidability of `isSatisfiable`. -/
instance decidableIsSatisfiable (n m : ℕ) (F : Fin m → Clause3 n) :
    Decidable (isSatisfiable F) :=
  Fintype.decidableExistsFintype

/-- Probability that a uniformly random `n`-variable 3-CNF formula of `m` proper clauses
(sampled i.i.d. with replacement from `Clause3 n`) is satisfiable. -/
noncomputable def satProb (n m : ℕ) : ℝ :=
  ((Finset.univ.filter fun F : Fin m → Clause3 n => isSatisfiable F).card : ℝ) /
    (Fintype.card (Fin m → Clause3 n) : ℝ)

/-- Upper satisfiability threshold: infimum of densities `r ≥ 0` at which a random `n`-variable
3-SAT formula with `⌊r * n⌋₊` proper clauses is unsatisfiable with probability tending to `1`. -/
noncomputable def C52aUpperThreshold : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ Filter.Tendsto (fun n : ℕ => satProb n ⌊r * (n : ℝ)⌋₊) Filter.atTop (nhds 0) }

/-- Exact cardinality of the proper 3-clause space `Clause3 n`. -/
theorem c52a_card_clause3 (n : ℕ) :
    Fintype.card (Clause3 n) = 8 * Nat.choose n 3 := by
  sorry

/-- Every clause density `r ≥ 4267 / 1000` is asymptotically unsatisfiable. -/
theorem c52a_unsat_whp (r : ℝ) (hr : (4267 / 1000 : ℝ) ≤ r) :
    Filter.Tendsto (fun n : ℕ => satProb n ⌊r * (n : ℝ)⌋₊) Filter.atTop (nhds 0) := by
  sorry

/-- Main upper bound: `C52aUpperThreshold ≤ 4267 / 1000`. -/
theorem c52a_upper_bound : C52aUpperThreshold ≤ 4267 / 1000 := by
  sorry

/-- Strict improvement over the prior unstarred upper bound `4.490` of
Díaz–Kirousis–Mitsche–Pérez-Giménez (Theoretical Computer Science 410 (2009),
doi:10.1016/j.tcs.2009.02.020): `C52aUpperThreshold < 449 / 100`. -/
theorem c52a_lt_dkmp2009 : C52aUpperThreshold < 449 / 100 := by
  sorry

end Constant52a
