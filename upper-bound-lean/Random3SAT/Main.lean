module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Random3SAT.Statement
import Random3SAT.ModelTransfer
import Random3SAT.MomentBound
import Random3SAT.Certificate
import Mathlib.Tactic.NormNum


namespace Random3SAT

open Constant52a

public theorem c52a_card_clause3_proof (n : ℕ) :
    Fintype.card (Clause3 n) = 8 * Nat.choose n 3 :=
  Constant52a.c52a_card_clause3_proof n

public theorem c52a_unsat_whp_proof (r : ℝ) (hr : (4267 / 1000 : ℝ) ≤ r) :
    Filter.Tendsto (fun n : ℕ => satProb n ⌊r * (n : ℝ)⌋₊) Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun n : ℕ => satProb n ⌊(4267 / 1000 : ℝ) * (n : ℝ)⌋₊)
      Filter.atTop (nhds 0) :=
    unsat_of_phi_neg (by norm_num : (0 : ℝ) < 426698 / 100000)
      (by norm_num : (426698 / 100000 : ℝ) < 4267 / 1000) (by norm_num : (0 : ℝ) < 24)
      uCert_nonneg uCert_le_one piCert_nonneg piCert_sum phiBound_cert_neg
  refine squeeze_zero (fun n => satProb_nonneg n _) (fun n => ?_) hbase
  exact satProb_antitone (Nat.floor_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n)))

public theorem c52a_upper_bound_proof : C52aUpperThreshold ≤ 4267 / 1000 := by
  unfold C52aUpperThreshold
  refine csInf_le ⟨0, fun _ hr => hr.1⟩ ?_
  exact ⟨by norm_num, c52a_unsat_whp_proof (4267 / 1000) le_rfl⟩

public theorem c52a_lt_dkmp2009_proof : C52aUpperThreshold < 449 / 100 :=
  lt_of_le_of_lt c52a_upper_bound_proof (by norm_num)

end Random3SAT
