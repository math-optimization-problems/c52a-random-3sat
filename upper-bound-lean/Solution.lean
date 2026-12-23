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
public import Random3SAT.Statement
import Random3SAT.Main

@[expose] public section

namespace Constant52a

theorem c52a_card_clause3 (n : ℕ) :
    Fintype.card (Clause3 n) = 8 * Nat.choose n 3 :=
  Random3SAT.c52a_card_clause3_proof n

theorem c52a_unsat_whp (r : ℝ) (hr : (4267 / 1000 : ℝ) ≤ r) :
    Filter.Tendsto (fun n : ℕ => satProb n ⌊r * (n : ℝ)⌋₊) Filter.atTop (nhds 0) :=
  Random3SAT.c52a_unsat_whp_proof r hr

theorem c52a_upper_bound : C52aUpperThreshold ≤ 4267 / 1000 :=
  Random3SAT.c52a_upper_bound_proof

theorem c52a_lt_dkmp2009 : C52aUpperThreshold < 449 / 100 :=
  Random3SAT.c52a_lt_dkmp2009_proof

end Constant52a
