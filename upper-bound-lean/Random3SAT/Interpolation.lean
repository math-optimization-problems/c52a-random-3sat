module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Random3SAT.ModelTransfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace Constant52a


public abbrev CavIdx (n N : ℕ) : Type := Fin n × Bool × Fin N

public abbrev OuterCfg (n N K : ℕ) : Type :=
  (Fin N → Option (RepClause n)) × (CavIdx n N → Option (Fin K × Fin K))

public abbrev InnerCfg (n N : ℕ) : Type := CavIdx n N → Bool

public noncomputable def cavSlotW {K : ℕ} (π : Fin K → ℝ) (q : ℝ) :
    Option (Fin K × Fin K) → ℝ
  | none => 1 - q
  | some ab => q * (π ab.1 * π ab.2)

public theorem cavSlotW_none {K : ℕ} (π : Fin K → ℝ) (q : ℝ) :
    cavSlotW π q none = 1 - q := by rfl

public theorem cavSlotW_some {K : ℕ} (π : Fin K → ℝ) (q : ℝ) (ab : Fin K × Fin K) :
    cavSlotW π q (some ab) = q * (π ab.1 * π ab.2) := by rfl

public noncomputable def outerWeight {n N K : ℕ} (π : Fin K → ℝ) (p_c p_f t : ℝ)
    (Q : OuterCfg n N K) : ℝ :=
  (∏ j : Fin N, optClauseWeight n (t * p_c) (Q.1 j)) *
    (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q.2 p))

public theorem outerWeight_def {n N K : ℕ} (π : Fin K → ℝ) (p_c p_f t : ℝ)
    (Q : OuterCfg n N K) :
    outerWeight π p_c p_f t Q =
      (∏ j : Fin N, optClauseWeight n (t * p_c) (Q.1 j)) *
        (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q.2 p)) := by rfl

public def cavProb {K : ℕ} (u : Fin K → ℝ) : Option (Fin K × Fin K) → ℝ
  | none => 0
  | some ab => u ab.1 * u ab.2

public theorem cavProb_none {K : ℕ} (u : Fin K → ℝ) : cavProb u none = 0 := by rfl

public theorem cavProb_some {K : ℕ} (u : Fin K → ℝ) (ab : Fin K × Fin K) :
    cavProb u (some ab) = u ab.1 * u ab.2 := by rfl

public def innerWeight {n N K : ℕ} (u : Fin K → ℝ) (Q : OuterCfg n N K) (ξ : InnerCfg n N) : ℝ :=
  ∏ p : CavIdx n N, if ξ p = true then cavProb u (Q.2 p) else 1 - cavProb u (Q.2 p)

public theorem innerWeight_def {n N K : ℕ} (u : Fin K → ℝ) (Q : OuterCfg n N K) (ξ : InnerCfg n N) :
    innerWeight u Q ξ =
      ∏ p : CavIdx n N, if ξ p = true then cavProb u (Q.2 p) else 1 - cavProb u (Q.2 p) := by rfl

public def fullEnergy {n N K : ℕ} (Q : OuterCfg n N K) (ξ : InnerCfg n N) (σ : Fin n → Bool) : ℕ :=
  optFormulaViol Q.1 σ + ∑ p : CavIdx n N, if ξ p = true ∧ σ p.1 = p.2.1 then 1 else 0

public theorem fullEnergy_def {n N K : ℕ} (Q : OuterCfg n N K) (ξ : InnerCfg n N) (σ : Fin n → Bool) :
    fullEnergy Q ξ σ =
      optFormulaViol Q.1 σ + ∑ p : CavIdx n N, if ξ p = true ∧ σ p.1 = p.2.1 then 1 else 0 := by rfl

public def minFullEnergy {n N K : ℕ} (Q : OuterCfg n N K) (ξ : InnerCfg n N) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (fullEnergy Q ξ)

public theorem minFullEnergy_def {n N K : ℕ} (Q : OuterCfg n N K) (ξ : InnerCfg n N) :
    minFullEnergy Q ξ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (fullEnergy Q ξ) := by rfl

public noncomputable def Z_val {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ) (Q : OuterCfg n N K) : ℝ :=
  ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ))

public theorem Z_val_def {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ) (Q : OuterCfg n N K) :
    Z_val u y Q =
      ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) := by rfl

public noncomputable def Psi {n N K : ℕ} (u π : Fin K → ℝ) (α y t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ Q : OuterCfg n N K,
    outerWeight π (α * (n : ℝ) / (N : ℝ)) (3 * α / (2 * (N : ℝ))) t Q * Real.log (Z_val u y Q)

public theorem Psi_def {n N K : ℕ} (u π : Fin K → ℝ) (α y t : ℝ) :
    Psi (n := n) (N := N) (K := K) u π α y t =
      (1 / (n : ℝ)) * ∑ Q : OuterCfg n N K,
        outerWeight π (α * (n : ℝ) / (N : ℝ)) (3 * α / (2 * (N : ℝ))) t Q * Real.log (Z_val u y Q) := by rfl

public noncomputable def clauseLogTerm {K : ℕ} (u π : Fin K → ℝ) (y : ℝ) : ℝ :=
  ∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
    π a * π b * π c * Real.log (1 - (1 - Real.exp (-y)) * (u a * u b * u c))

public theorem clauseLogTerm_def {K : ℕ} (u π : Fin K → ℝ) (y : ℝ) :
    clauseLogTerm u π y = ∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
      π a * π b * π c * Real.log (1 - (1 - Real.exp (-y)) * (u a * u b * u c)) := by rfl


private theorem mul_le_one_of_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_left hb1 ha0).trans (by linarith)

private theorem cavProb_mem_Icc {K : ℕ} {u : Fin K → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (o : Option (Fin K × Fin K)) :
    0 ≤ cavProb u o ∧ cavProb u o ≤ 1 := by
  cases o with
  | none => simp [cavProb]
  | some ab =>
    simp only [cavProb]
    exact ⟨mul_nonneg (hu0 ab.1) (hu0 ab.2),
      mul_le_one_of_bounds (hu0 ab.1) (hu1 ab.1) (hu0 ab.2) (hu1 ab.2)⟩

private theorem innerWeight_nonneg {n N K : ℕ} {u : Fin K → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (Q : OuterCfg n N K) (ξ : InnerCfg n N) :
    0 ≤ innerWeight u Q ξ := by
  refine Finset.prod_nonneg fun p _ => ?_
  have h := cavProb_mem_Icc hu0 hu1 (Q.2 p)
  split_ifs <;> linarith

private theorem sum_innerWeight {n N K : ℕ} (u : Fin K → ℝ) (Q : OuterCfg n N K) :
    ∑ ξ : InnerCfg n N, innerWeight u Q ξ = 1 := by
  unfold innerWeight
  rw [← Fintype.prod_sum (fun (p : CavIdx n N) (b : Bool) =>
    if b = true then cavProb u (Q.2 p) else 1 - cavProb u (Q.2 p))]
  refine Finset.prod_eq_one fun p _ => by simp

private theorem sum_optClauseWeight {n : ℕ} (hn : 0 < n) (q : ℝ) :
    ∑ o : Option (RepClause n), optClauseWeight n q o = 1 := by
  rw [Fintype.sum_option]
  simp only [optClauseWeight_none, optClauseWeight_some, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card (RepClause n) : ℝ) := by
    rw [card_repClause]; positivity
  field_simp [ne_of_gt hpos]
  ring

private theorem sum_cavSlotW {K : ℕ} {π : Fin K → ℝ} (hπ1 : ∑ a : Fin K, π a = 1) (q : ℝ) :
    ∑ o : Option (Fin K × Fin K), cavSlotW π q o = 1 := by
  rw [Fintype.sum_option]
  simp only [cavSlotW, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [hπ1, mul_one, hπ1]
  ring

private theorem outerWeight_nonneg {n N K : ℕ} {π : Fin K → ℝ} {p_c p_f t : ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hpc0 : 0 ≤ t * p_c) (hpc1 : t * p_c ≤ 1)
    (hpf0 : 0 ≤ (1 - t) * p_f) (hpf1 : (1 - t) * p_f ≤ 1) (Q : OuterCfg n N K) :
    0 ≤ outerWeight π p_c p_f t Q := by
  unfold outerWeight
  refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (Finset.prod_nonneg fun p _ => ?_)
  · cases Q.1 j with
    | none => rw [optClauseWeight_none]; linarith
    | some c => rw [optClauseWeight_some]; exact div_nonneg hpc0 (Nat.cast_nonneg _)
  · cases Q.2 p with
    | none => simp only [cavSlotW]; linarith
    | some ab => exact mul_nonneg hpf0 (mul_nonneg (hπ0 ab.1) (hπ0 ab.2))

private theorem sum_outerWeight {n N K : ℕ} {π : Fin K → ℝ}
    (hn : 0 < n) (hπ1 : ∑ a : Fin K, π a = 1) (p_c p_f t : ℝ) :
    ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q = 1 := by
  unfold outerWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have h1 : ∑ Q₁ : Fin N → Option (RepClause n), ∏ j : Fin N, optClauseWeight n (t * p_c) (Q₁ j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (o : Option (RepClause n)) => optClauseWeight n (t * p_c) o)]
    exact Finset.prod_eq_one fun _ _ => sum_optClauseWeight hn _
  have h2 : ∑ Q₂ : CavIdx n N → Option (Fin K × Fin K),
      ∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q₂ p) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : CavIdx n N) (o : Option (Fin K × Fin K)) =>
      cavSlotW π ((1 - t) * p_f) o)]
    exact Finset.prod_eq_one fun _ _ => sum_cavSlotW hπ1 _
  rw [h1, h2, mul_one]

private theorem Z_val_pos {n N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (Q : OuterCfg n N K) :
    0 < Z_val u y Q := by
  unfold Z_val
  have hsum := sum_innerWeight u Q
  have hex : ∃ ξ : InnerCfg n N, 0 < innerWeight u Q ξ := by
    by_contra h
    push Not at h
    have h0 : ∑ ξ : InnerCfg n N, innerWeight u Q ξ ≤ 0 :=
      Finset.sum_nonpos fun ξ _ => h ξ
    linarith
  rcases hex with ⟨ξ₀, hξ₀⟩
  have hterm : 0 < innerWeight u Q ξ₀ * Real.exp (-y * (minFullEnergy Q ξ₀ : ℝ)) :=
    mul_pos hξ₀ (Real.exp_pos _)
  have hle : innerWeight u Q ξ₀ * Real.exp (-y * (minFullEnergy Q ξ₀ : ℝ)) ≤
      ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) :=
    Finset.single_le_sum (f := fun ξ => innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)))
      (fun ξ _ => mul_nonneg (innerWeight_nonneg hu0 hu1 Q ξ) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ ξ₀)
  linarith

public theorem Psi_at_one {n N K : ℕ} {u π : Fin K → ℝ} {α y : ℝ} :
    Psi (n := n) (N := N) (K := K) u π α y 1 =
      -(y / (n : ℝ)) * optAvgMinViol n N (α * (n : ℝ) / (N : ℝ)) := by
  unfold Psi outerWeight
  rw [Fintype.sum_prod_type]
  have hzero : ∀ Q₁ : Fin N → Option (RepClause n),
      ∑ Q₂ : CavIdx n N → Option (Fin K × Fin K),
        ((∏ j : Fin N, optClauseWeight n (1 * (α * (n : ℝ) / (N : ℝ))) (Q₁ j)) *
          ∏ p : CavIdx n N, cavSlotW π ((1 - 1) * (3 * α / (2 * (N : ℝ)))) (Q₂ p)) *
        Real.log (Z_val u y (Q₁, Q₂)) =
      (∏ j : Fin N, optClauseWeight n (α * (n : ℝ) / (N : ℝ)) (Q₁ j)) *
        (-y * (optMinViol Q₁ : ℝ)) := by
    intro Q₁
    have hsingle : ∀ Q₂ : CavIdx n N → Option (Fin K × Fin K),
        Q₂ ≠ (fun _ => none) →
          (∏ p : CavIdx n N, cavSlotW π ((1 - 1) * (3 * α / (2 * (N : ℝ)))) (Q₂ p)) = 0 := by
      intro Q₂ hne
      have hex : ∃ p, Q₂ p ≠ none := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨p, hp⟩
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      cases hQp : Q₂ p with
      | none => exact absurd hQp hp
      | some ab => simp [cavSlotW]
    rw [Finset.sum_eq_single (fun _ : CavIdx n N => (none : Option (Fin K × Fin K)))]
    · have hprod1 : ∏ p : CavIdx n N, cavSlotW π ((1 - 1) * (3 * α / (2 * (N : ℝ)))) none = 1 := by
        refine Finset.prod_eq_one fun _ _ => by simp [cavSlotW]
      rw [one_mul, hprod1, mul_one]
      congr 1
      have hZ : Z_val u y (Q₁, fun _ => none) = Real.exp (-y * (optMinViol Q₁ : ℝ)) := by
        unfold Z_val
        rw [Finset.sum_eq_single (fun _ : CavIdx n N => false)]
        · have hw : innerWeight u (Q₁, fun _ => none) (fun _ => false) = 1 := by
            unfold innerWeight
            refine Finset.prod_eq_one fun _ _ => by simp [cavProb]
          have hm : minFullEnergy (K := K) (Q₁, fun _ => none) (fun _ => false) = optMinViol Q₁ := by
            rw [minFullEnergy_def, optMinViol_def]
            congr 1; funext σ; simp [fullEnergy]
          rw [hw, one_mul, hm]
        · intro ξ _ hξ
          have hex : ∃ p, ξ p = true := by
            by_contra hall
            apply hξ
            funext p
            cases h : ξ p
            · rfl
            · exact absurd ⟨p, h⟩ hall
          rcases hex with ⟨p, hp⟩
          have hw0 : innerWeight u (Q₁, fun _ => none) ξ = 0 := by
            unfold innerWeight
            refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
            simp [hp, cavProb]
          rw [hw0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hZ, Real.log_exp]
    · intro Q₂ _ hne
      rw [hsingle Q₂ hne, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hzero]
  rw [optAvgMinViol_def]
  have hfac : ∑ Q₁ : Fin N → Option (RepClause n),
      (∏ j : Fin N, optClauseWeight n (α * (n : ℝ) / (N : ℝ)) (Q₁ j)) *
        (-y * (optMinViol Q₁ : ℝ)) =
      (-y) * ∑ Q₁ : Fin N → Option (RepClause n),
        (∏ j : Fin N, optClauseWeight n (α * (n : ℝ) / (N : ℝ)) (Q₁ j)) * (optMinViol Q₁ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q₁ _ => by ring
  rw [hfac]; ring


private def frozen {n N K : ℕ} (Q : OuterCfg n N K) (ξ : InnerCfg n N) (i : Fin n) (s : Bool) : ℝ :=
  if ∀ σ : Fin n → Bool, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ i = s then 1 else 0

private noncomputable def gibbsW {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ) (Q : OuterCfg n N K)
    (ξ : InnerCfg n N) : ℝ :=
  innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) / Z_val u y Q

private theorem gibbsW_nonneg {n N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (Q : OuterCfg n N K) (ξ : InnerCfg n N) :
    0 ≤ gibbsW u y Q ξ :=
  div_nonneg (mul_nonneg (innerWeight_nonneg hu0 hu1 Q ξ) (le_of_lt (Real.exp_pos _)))
    (le_of_lt (Z_val_pos hu0 hu1 Q))

private theorem sum_gibbsW {n N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (Q : OuterCfg n N K) :
    ∑ ξ : InnerCfg n N, gibbsW u y Q ξ = 1 := by
  unfold gibbsW
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (Z_val_pos hu0 hu1 Q))

private theorem inf_add_indicator {α : Type*} [Fintype α] [Nonempty α]
    (H : α → ℕ) (P : α → Bool) :
    let m := Finset.univ.inf' Finset.univ_nonempty H
    Finset.univ.inf' Finset.univ_nonempty (fun σ => H σ + if P σ = true then 1 else 0) =
      m + if ∀ σ, H σ = m → P σ = true then 1 else 0 := by
  intro m
  by_cases hall : ∀ σ, H σ = m → P σ = true
  · rw [ite_eq_left hall]
    apply le_antisymm
    · obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H
      have hle := Finset.inf'_le (f := fun σ => H σ + if P σ = true then 1 else 0)
        (Finset.mem_univ σ₀)
      have hP : P σ₀ = true := hall σ₀ hσ₀.symm
      rw [← hσ₀] at hle
      simp only [hP, ↓reduceIte] at hle
      exact hle
    · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ => ?_
      have hmle : m ≤ H σ := Finset.inf'_le H (Finset.mem_univ σ)
      by_cases heq : H σ = m
      · have hP : P σ = true := hall σ heq
        simp [heq, hP]
      · omega
  · simp only [hall, ↓reduceIte, add_zero]
    push Not at hall
    rcases hall with ⟨σ₀, hH, hP⟩
    apply le_antisymm
    · have hle := Finset.inf'_le (f := fun σ => H σ + if P σ = true then 1 else 0)
        (Finset.mem_univ σ₀)
      have hPf : P σ₀ = false := by cases h : P σ₀ <;> simp_all
      rw [hH] at hle
      simp only [hPf, Bool.false_eq_true, ↓reduceIte, add_zero] at hle
      exact hle
    · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ => ?_
      have hmle : m ≤ H σ := Finset.inf'_le H (Finset.mem_univ σ)
      omega

private noncomputable def Z_addClause {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ)
    (Q : OuterCfg n N K) (c : RepClause n) : ℝ :=
  ∑ ξ : InnerCfg n N, innerWeight u Q ξ *
    Real.exp (-y * ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
      (fun σ => fullEnergy Q ξ σ + violRep c σ) : ℕ) : ℝ))

private noncomputable def Z_addCav {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ)
    (Q : OuterCfg n N K) (i : Fin n) (s : Bool) (w : ℝ) : ℝ :=
  (1 - w) * Z_val u y Q + w * ∑ ξ : InnerCfg n N, innerWeight u Q ξ *
    Real.exp (-y * ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
      (fun σ => fullEnergy Q ξ σ + if σ i = s then 1 else 0) : ℕ) : ℝ))

private theorem Z_addClause_div {n N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (Q : OuterCfg n N K) (c : RepClause n) :
    Z_addClause u y Q c / Z_val u y Q =
      1 - (1 - Real.exp (-y)) * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
        (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
          frozen Q ξ (c.1 2) (!(c.2 2))) := by
  have hZpos : 0 < Z_val u y Q := Z_val_pos hu0 hu1 Q
  have hterm : ∀ ξ : InnerCfg n N,
      Real.exp (-y * ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
        (fun σ => fullEnergy Q ξ σ + violRep c σ) : ℕ) : ℝ)) =
      Real.exp (-y * (minFullEnergy Q ξ : ℝ)) *
        (1 - (1 - Real.exp (-y)) *
          (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
            frozen Q ξ (c.1 2) (!(c.2 2)))) := by
    intro ξ
    have hP : (fun σ : Fin n → Bool => fullEnergy Q ξ σ + violRep c σ) =
        (fun σ => fullEnergy Q ξ σ + if (!evalRepClause c σ) = true then 1 else 0) := by
      funext σ
      rw [violRep_def]
      cases evalRepClause c σ <;> rfl
    rw [hP]
    have hinf := inf_add_indicator (fullEnergy Q ξ) (fun σ => !evalRepClause c σ)
    dsimp only at hinf
    change Real.exp (-y * ((Finset.univ.inf' Finset.univ_nonempty
      (fun σ => fullEnergy Q ξ σ + if (!evalRepClause c σ) = true then 1 else 0) : ℕ) : ℝ)) = _
    rw [hinf]
    have hviol_iff : ∀ σ : Fin n → Bool,
        ((!evalRepClause c σ) = true) ↔
          (σ (c.1 0) = !(c.2 0) ∧ σ (c.1 1) = !(c.2 1) ∧ σ (c.1 2) = !(c.2 2)) := by
      intro σ
      rw [evalRepClause_def]
      cases σ (c.1 0) <;> cases c.2 0 <;> cases σ (c.1 1) <;> cases c.2 1 <;>
        cases σ (c.1 2) <;> cases c.2 2 <;> simp
    have hall_iff :
        (∀ σ : Fin n → Bool, fullEnergy Q ξ σ = minFullEnergy Q ξ → (!evalRepClause c σ) = true) ↔
        ((∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ (c.1 0) = !(c.2 0)) ∧
         (∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ (c.1 1) = !(c.2 1)) ∧
         (∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ (c.1 2) = !(c.2 2))) := by
      constructor
      · intro h
        exact ⟨fun σ hs => ((hviol_iff σ).mp (h σ hs)).1,
               fun σ hs => ((hviol_iff σ).mp (h σ hs)).2.1,
               fun σ hs => ((hviol_iff σ).mp (h σ hs)).2.2⟩
      · rintro ⟨h0, h1, h2⟩ σ hs
        exact (hviol_iff σ).mpr ⟨h0 σ hs, h1 σ hs, h2 σ hs⟩
    change Real.exp (-y * ((minFullEnergy Q ξ +
      if ∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → (!evalRepClause c σ) = true then 1 else 0 : ℕ) : ℝ)) = _
    unfold frozen
    simp only [hall_iff]
    by_cases h0 : ∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ (c.1 0) = !(c.2 0)
    · by_cases h1 : ∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ (c.1 1) = !(c.2 1)
      · by_cases h2 : ∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ (c.1 2) = !(c.2 2)
        · rw [ite_eq_left (And.intro h0 (And.intro h1 h2)),
            ite_eq_left h0, ite_eq_left h1, ite_eq_left h2,
            Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
          ring
        · simp [h2]
      · simp [h1]
    · simp [h0]
  unfold Z_addClause
  simp_rw [hterm]
  have hsplit : ∑ ξ : InnerCfg n N, innerWeight u Q ξ *
      (Real.exp (-y * (minFullEnergy Q ξ : ℝ)) *
        (1 - (1 - Real.exp (-y)) *
          (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
            frozen Q ξ (c.1 2) (!(c.2 2))))) =
      Z_val u y Q - (1 - Real.exp (-y)) *
        ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) *
          (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
            frozen Q ξ (c.1 2) (!(c.2 2))) := by
    unfold Z_val
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hsplit, sub_div, div_self (ne_of_gt hZpos), mul_div_assoc]
  congr 2
  unfold gibbsW
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ _ => by ring

private theorem Z_addCav_div {n N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (Q : OuterCfg n N K)
    (i : Fin n) (s : Bool) (w : ℝ) :
    Z_addCav u y Q i s w / Z_val u y Q =
      1 - (1 - Real.exp (-y)) * w * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s := by
  have hZpos : 0 < Z_val u y Q := Z_val_pos hu0 hu1 Q
  have hterm : ∀ ξ : InnerCfg n N,
      Real.exp (-y * ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
        (fun σ => fullEnergy Q ξ σ + if σ i = s then 1 else 0) : ℕ) : ℝ)) =
      Real.exp (-y * (minFullEnergy Q ξ : ℝ)) * (1 - (1 - Real.exp (-y)) * frozen Q ξ i s) := by
    intro ξ
    have hP : (fun σ : Fin n → Bool => fullEnergy Q ξ σ + if σ i = s then 1 else 0) =
        (fun σ => fullEnergy Q ξ σ + if (σ i == s) = true then 1 else 0) := by
      funext σ; simp
    rw [hP]
    have hinf := inf_add_indicator (fullEnergy Q ξ) (fun σ => σ i == s)
    dsimp only at hinf
    change Real.exp (-y * ((Finset.univ.inf' Finset.univ_nonempty
      (fun σ => fullEnergy Q ξ σ + if (σ i == s) = true then 1 else 0) : ℕ) : ℝ)) = _
    rw [hinf]
    have hiff : (∀ σ : Fin n → Bool, fullEnergy Q ξ σ = minFullEnergy Q ξ → (σ i == s) = true) ↔
        (∀ σ : Fin n → Bool, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ i = s) := by
      simp
    change Real.exp (-y * ((minFullEnergy Q ξ +
      if ∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → (σ i == s) = true then 1 else 0 : ℕ) : ℝ)) = _
    unfold frozen
    simp only [hiff]
    by_cases h : ∀ σ, fullEnergy Q ξ σ = minFullEnergy Q ξ → σ i = s
    · rw [ite_eq_left h, ite_eq_left h,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
      ring
    · simp [h]
  unfold Z_addCav
  simp_rw [hterm]
  have hsplit : ∑ ξ : InnerCfg n N, innerWeight u Q ξ *
      (Real.exp (-y * (minFullEnergy Q ξ : ℝ)) * (1 - (1 - Real.exp (-y)) * frozen Q ξ i s)) =
      Z_val u y Q - (1 - Real.exp (-y)) *
        ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) *
          frozen Q ξ i s := by
    unfold Z_val
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hsplit]
  have halg : (1 - w) * Z_val u y Q + w * (Z_val u y Q - (1 - Real.exp (-y)) *
      ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) *
        frozen Q ξ i s) =
      Z_val u y Q - (1 - Real.exp (-y)) * w *
        ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) *
          frozen Q ξ i s := by ring
  rw [halg, sub_div, div_self (ne_of_gt hZpos), mul_div_assoc]
  congr 2
  unfold gibbsW
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ _ => by ring

private theorem Z_update_clause_eq {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ)
    (Q : OuterCfg n N K) (j₀ : Fin N) (hj₀ : Q.1 j₀ = none) (c : RepClause n) :
    Z_val u y (Function.update Q.1 j₀ (some c), Q.2) = Z_addClause u y Q c := by
  unfold Z_val Z_addClause
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hw : innerWeight u (Function.update Q.1 j₀ (some c), Q.2) ξ = innerWeight u Q ξ := rfl
  rw [hw]
  congr 4
  unfold minFullEnergy
  congr 1; funext σ
  unfold fullEnergy
  have hopt : optFormulaViol (Function.update Q.1 j₀ (some c)) σ =
      optFormulaViol Q.1 σ + violRep c σ := by
    rw [optFormulaViol_def, optFormulaViol_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    simp only [Function.update_self, hj₀]
    rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    omega
  dsimp only
  rw [hopt]; omega

private theorem Z_update_cav_eq {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ)
    (Q : OuterCfg n N K) (p₀ : CavIdx n N) (hp₀ : Q.2 p₀ = none) (ab : Fin K × Fin K) :
    Z_val u y (Q.1, Function.update Q.2 p₀ (some ab)) =
      Z_addCav u y Q p₀.1 p₀.2.1 (u ab.1 * u ab.2) := by
  set Q' : OuterCfg n N K := (Q.1, Function.update Q.2 p₀ (some ab))
  set w := u ab.1 * u ab.2
  have hsplit_sum : ∀ f : InnerCfg n N → ℝ,
      ∑ ξ : InnerCfg n N, f ξ =
        ∑ ξ ∈ Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = false),
          (f ξ + f (Function.update ξ p₀ true)) := by
    intro f
    rw [Finset.sum_add_distrib]
    have hcomp : Finset.univ =
        Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = false) ∪
        Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = true) := by
      ext ξ; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases ξ p₀ <;> simp
    have hdisj : Disjoint
        (Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = false))
        (Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = true)) := by
      rw [Finset.disjoint_filter]; intro ξ _ h1 h2; rw [h1] at h2; cases h2
    conv_lhs => rw [hcomp, Finset.sum_union hdisj]
    congr 1
    refine (Finset.sum_bij (fun ξ _ => Function.update ξ p₀ true) ?_ ?_ ?_ ?_).symm
    · intro ξ _; simp
    · intro ξ₁ h₁ ξ₂ h₂ heq
      funext p
      by_cases hp : p = p₀
      · subst hp
        have h1 : ξ₁ p = false := (Finset.mem_filter.mp h₁).2
        have h2 : ξ₂ p = false := (Finset.mem_filter.mp h₂).2
        rw [h1, h2]
      · have := congrFun heq p
        simpa [Function.update_of_ne hp] using this
    · intro ξ hξ
      refine ⟨Function.update ξ p₀ false, by simp, ?_⟩
      funext p
      by_cases hp : p = p₀
      · subst hp; simp [(Finset.mem_filter.mp hξ).2]
      · simp [Function.update_of_ne hp]
    · intro _ _; rfl
  have hzero_true : ∀ ξ : InnerCfg n N, ξ p₀ = true → innerWeight u Q ξ = 0 := by
    intro ξ hξ
    unfold innerWeight
    refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    simp [hξ, hp₀, cavProb]
  have hwt_false : ∀ ξ : InnerCfg n N, ξ p₀ = false →
      innerWeight u Q' ξ = (1 - w) * innerWeight u Q ξ := by
    intro ξ hξ
    unfold innerWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀)]
    have hrest : ∏ p ∈ Finset.univ.erase p₀,
        (if ξ p = true then cavProb u (Q'.2 p) else 1 - cavProb u (Q'.2 p)) =
        ∏ p ∈ Finset.univ.erase p₀,
        (if ξ p = true then cavProb u (Q.2 p) else 1 - cavProb u (Q.2 p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      simp [Q', Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [hrest]
    simp [Q', hξ, hp₀, cavProb, w]
  have hwt_true : ∀ ξ : InnerCfg n N, ξ p₀ = false →
      innerWeight u Q' (Function.update ξ p₀ true) = w * innerWeight u Q ξ := by
    intro ξ hξ
    unfold innerWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀)]
    have hrest : ∏ p ∈ Finset.univ.erase p₀,
        (if Function.update ξ p₀ true p = true then cavProb u (Q'.2 p)
          else 1 - cavProb u (Q'.2 p)) =
        ∏ p ∈ Finset.univ.erase p₀,
        (if ξ p = true then cavProb u (Q.2 p) else 1 - cavProb u (Q.2 p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne := Finset.ne_of_mem_erase hp
      simp [Q', Function.update_of_ne hne]
    rw [hrest]
    simp [Q', hξ, hp₀, cavProb, w]
  have hene_false : ∀ ξ : InnerCfg n N, minFullEnergy Q' ξ = minFullEnergy Q ξ := fun _ => rfl
  have hene_true : ∀ ξ : InnerCfg n N, ξ p₀ = false →
      minFullEnergy Q' (Function.update ξ p₀ true) =
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
          (fun σ => fullEnergy Q ξ σ + if σ p₀.1 = p₀.2.1 then 1 else 0) := by
    intro ξ hξ
    unfold minFullEnergy
    congr 1; funext σ
    unfold fullEnergy
    have hsum : ∑ p : CavIdx n N, (if Function.update ξ p₀ true p = true ∧ σ p.1 = p.2.1 then 1 else 0) =
        (∑ p : CavIdx n N, (if ξ p = true ∧ σ p.1 = p.2.1 then 1 else 0)) +
          (if σ p₀.1 = p₀.2.1 then 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hrest : ∑ p ∈ Finset.univ.erase p₀,
          (if Function.update ξ p₀ true p = true ∧ σ p.1 = p.2.1 then 1 else 0) =
          ∑ p ∈ Finset.univ.erase p₀, (if ξ p = true ∧ σ p.1 = p.2.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
      rw [hrest, Function.update_self, hξ]
      simp; omega
    change optFormulaViol Q.1 σ + _ = _
    rw [hsum]; omega
  have hsum_restrict : ∀ g : InnerCfg n N → ℝ,
      ∑ ξ : InnerCfg n N, innerWeight u Q ξ * g ξ =
        ∑ ξ ∈ Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = false),
          innerWeight u Q ξ * g ξ := by
    intro g
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun ξ _ hξ => ?_).symm
    have ht : ξ p₀ = true := by
      have := (Finset.mem_filter.not.mp hξ)
      simp only [Finset.mem_univ, true_and] at this
      cases h : ξ p₀ <;> simp_all
    rw [hzero_true ξ ht, zero_mul]
  unfold Z_val Z_addCav
  rw [hsplit_sum, Finset.sum_add_distrib]
  have hleft : ∑ ξ ∈ Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = false),
      innerWeight u Q' ξ * Real.exp (-y * (minFullEnergy Q' ξ : ℝ)) =
      (1 - w) * ∑ ξ : InnerCfg n N, innerWeight u Q ξ * Real.exp (-y * (minFullEnergy Q ξ : ℝ)) := by
    rw [hsum_restrict, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [hwt_false ξ (Finset.mem_filter.mp hξ).2, hene_false, mul_assoc]
  have hright : ∑ ξ ∈ Finset.univ.filter (fun ξ : InnerCfg n N => ξ p₀ = false),
      innerWeight u Q' (Function.update ξ p₀ true) *
        Real.exp (-y * (minFullEnergy Q' (Function.update ξ p₀ true) : ℝ)) =
      w * ∑ ξ : InnerCfg n N, innerWeight u Q ξ *
        Real.exp (-y * ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
          (fun σ => fullEnergy Q ξ σ + if σ p₀.1 = p₀.2.1 then 1 else 0) : ℕ) : ℝ)) := by
    rw [hsum_restrict, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    have hξf := (Finset.mem_filter.mp hξ).2
    rw [hwt_true ξ hξf, hene_true ξ hξf, mul_assoc]
  rw [hleft, hright]
  rfl

private theorem abs_log_div_le_of_bounds {r y : ℝ} (hy : 0 < y)
    (hlo : Real.exp (-y) ≤ r) (hhi : r ≤ 1) :
    |Real.log r| ≤ y := by
  have hrpos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hlo
  rw [abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at this
  · have := Real.log_nonpos (le_of_lt hrpos) hhi
    linarith


public theorem log_one_sub_le_neg_taylor (R : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log (1 - z) ≤ -∑ p ∈ Finset.range R, z ^ (p + 1) / ((p + 1 : ℕ) : ℝ) := by
  let f : ℝ → ℝ := fun x => Real.log (1 - x) + ∑ p ∈ Finset.range R, x ^ (p + 1) / ((p + 1 : ℕ) : ℝ)
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt f (-(x ^ R) / (1 - x)) x := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      exact hsub.log h1mx
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ p ∈ Finset.range R, t ^ (p + 1) / ((p + 1 : ℕ) : ℝ))
        (∑ p ∈ Finset.range R, x ^ p) x := by
      refine HasDerivAt.fun_sum fun p _ => ?_
      have hd := (hasDerivAt_pow (p + 1) x).div_const ((p + 1 : ℕ) : ℝ)
      have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine hd.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      field_simp [hne]
    have hgeom : (∑ p ∈ Finset.range R, x ^ p) * (1 - x) = 1 - x ^ R := by
      have := geom_sum_mul_neg x R
      linarith
    refine (hlog.fun_add hsum).congr_deriv ?_
    field_simp [h1mx]
    linarith
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) z) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 z) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hf_deriv x hxm).deriv]
      have hnum : 0 ≤ x ^ R := pow_nonneg hxm.1 R
      have hden : 0 < 1 - x := by linarith [hxm.2]
      have : 0 ≤ x ^ R / (1 - x) := div_nonneg hnum (le_of_lt hden)
      linarith [neg_div (1 - x) (x ^ R)]
  have hle := hanti (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  simp only [f] at hle
  linarith

public theorem neg_taylor_sub_rem_le_log_one_sub (R : ℕ) {z lam : ℝ}
    (hz0 : 0 ≤ z) (hz_le : z ≤ lam) (hlam : lam < 1) :
    -(∑ p ∈ Finset.range R, z ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) - lam ^ (R + 1) / (1 - lam) ≤
      Real.log (1 - z) := by
  let C : ℝ := lam ^ R / (1 - lam)
  let g : ℝ → ℝ := fun x =>
    Real.log (1 - x) + (∑ p ∈ Finset.range R, x ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) + C * x
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt g (C - x ^ R / (1 - x)) x := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      exact hsub.log h1mx
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ p ∈ Finset.range R, t ^ (p + 1) / ((p + 1 : ℕ) : ℝ))
        (∑ p ∈ Finset.range R, x ^ p) x := by
      refine HasDerivAt.fun_sum fun p _ => ?_
      have hd := (hasDerivAt_pow (p + 1) x).div_const ((p + 1 : ℕ) : ℝ)
      have hne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine hd.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      field_simp [hne]
    have hlin : HasDerivAt (fun t : ℝ => C * t) C x := by
      simpa using (hasDerivAt_id x).const_mul C
    have hgeom : (∑ p ∈ Finset.range R, x ^ p) * (1 - x) = 1 - x ^ R := by
      have := geom_sum_mul_neg x R
      linarith
    refine ((hlog.fun_add hsum).fun_add hlin).congr_deriv ?_
    field_simp [h1mx]
    linarith
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hg_deriv x hxm).deriv]
      have hxpow : x ^ R ≤ lam ^ R := pow_le_pow_left₀ hxm.1 (hxm.2.trans hz_le) R
      have hden1 : 0 < 1 - lam := by linarith
      have hden2 : 1 - lam ≤ 1 - x := by linarith [hxm.2]
      have hdiv : x ^ R / (1 - x) ≤ lam ^ R / (1 - lam) :=
        div_le_div₀ (pow_nonneg (hz0.trans hz_le) R) hxpow hden1 hden2
      linarith
  have hge := hmono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hge
  have hCz : C * z ≤ lam ^ (R + 1) / (1 - lam) := by
    have hCnn : 0 ≤ C := div_nonneg (pow_nonneg (hz0.trans hz_le) R) (by linarith)
    calc C * z ≤ C * lam := mul_le_mul_of_nonneg_left hz_le hCnn
      _ = lam ^ (R + 1) / (1 - lam) := by simp only [C, pow_succ]; ring
  simp only [g] at hge
  linarith


private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i t) t := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a t) t := hf a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun x => ∏ i ∈ s, f i x)
        (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i t) t :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.fun_mul hfs
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; rw [Finset.prod_insert ha]
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    have hrest : ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j t) * f' i t =
        ∑ i ∈ s, f a t * ((∏ j ∈ s.erase i, f j t) * f' i t) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
    rw [hrest]; ring

private theorem replica_poly_ineq {n N K : ℕ} {u π : Fin K → ℝ} {y : ℝ}
    (hn : 0 < n) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (_hπ1 : ∑ a : Fin K, π a = 1) (Q : OuterCfg n N K) (p : ℕ) :
    let cTerm := (1 / (Fintype.card (RepClause n) : ℝ)) *
      ∑ c : RepClause n,
        (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
          (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
            frozen Q ξ (c.1 2) (!(c.2 2)))) ^ p
    let fTerm := (1 / (2 * (n : ℝ))) *
      ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
        π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ p
    let kTerm := ∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
        π a * π b * π c * (u a * u b * u c) ^ p
    0 ≤ cTerm - 3 * fTerm + 2 * kTerm := by
  intro cTerm fTerm kTerm
  let B := ∑ a : Fin K, π a * u a ^ p
  let Qp : (Fin p → InnerCfg n N) → ℝ := fun ξs =>
    (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∏ r : Fin p, frozen Q (ξs r) i s
  have hQp_nn : ∀ ξs, 0 ≤ Qp ξs := fun ξs =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ =>
      Finset.prod_nonneg fun r _ => by unfold frozen; split_ifs <;> norm_num)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun a _ =>
    mul_nonneg (hπ0 a) (pow_nonneg (hu0 a) p)
  have hgw_sum : ∑ ξs : Fin p → InnerCfg n N, ∏ r : Fin p, gibbsW u y Q (ξs r) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin p) (ξ : InnerCfg n N) => gibbsW u y Q ξ)]
    exact Finset.prod_eq_one fun _ _ => sum_gibbsW hu0 hu1 Q
  have hk_eq : kTerm = B ^ 3 := by
    have hpow : ∀ a b c : Fin K,
        π a * π b * π c * (u a * u b * u c) ^ p =
          (π a * u a ^ p) * ((π b * u b ^ p) * (π c * u c ^ p)) := fun a b c => by
      rw [mul_pow, mul_pow]; ring
    simp only [kTerm]
    simp_rw [hpow, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [B]; ring
  have hf_eq : fTerm = B ^ 2 *
      ∑ ξs : Fin p → InnerCfg n N, (∏ r : Fin p, gibbsW u y Q (ξs r)) * Qp ξs := by
    have hpow_inner : ∀ (i : Fin n) (s : Bool),
        (∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ p =
          ∑ ξs : Fin p → InnerCfg n N,
            (∏ r : Fin p, gibbsW u y Q (ξs r)) * ∏ r : Fin p, frozen Q (ξs r) i s := by
      intro i s
      have hprod : (∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ p =
          ∏ _ : Fin p, ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, Fintype.prod_sum (fun (_ : Fin p) (ξ : InnerCfg n N) => gibbsW u y Q ξ * frozen Q ξ i s)]
      simp_rw [Finset.prod_mul_distrib]
    have hab : ∀ (i : Fin n) (s : Bool),
        ∑ a : Fin K, ∑ b : Fin K,
          π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ p =
        B ^ 2 * (∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ p := by
      intro i s
      have hterm : ∀ a b : Fin K,
          π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ p =
            (π a * u a ^ p) * ((π b * u b ^ p) *
              (∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ p) := fun a b => by
        rw [mul_pow, mul_pow]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [B]; ring
    simp only [fTerm]
    simp_rw [hab, hpow_inner, ← Finset.mul_sum]
    have hswap' : ∑ i : Fin n, ∑ s : Bool, ∑ ξs : Fin p → InnerCfg n N,
        (∏ r : Fin p, gibbsW u y Q (ξs r)) * ∏ r : Fin p, frozen Q (ξs r) i s =
        ∑ ξs : Fin p → InnerCfg n N,
          (∏ r : Fin p, gibbsW u y Q (ξs r)) *
            ∑ i : Fin n, ∑ s : Bool, ∏ r : Fin p, frozen Q (ξs r) i s := by
      have h1 : ∀ i : Fin n, ∑ s : Bool, ∑ ξs : Fin p → InnerCfg n N,
          (∏ r : Fin p, gibbsW u y Q (ξs r)) * ∏ r : Fin p, frozen Q (ξs r) i s =
          ∑ ξs : Fin p → InnerCfg n N, ∑ s : Bool,
            (∏ r : Fin p, gibbsW u y Q (ξs r)) * ∏ r : Fin p, frozen Q (ξs r) i s :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξs _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hswap']
    simp only [Qp]
    rw [← mul_assoc, mul_comm (1 / (2 * (n : ℝ))) (B ^ 2), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ξs _ => by ring
  have hc_eq : cTerm =
      ∑ ξs : Fin p → InnerCfg n N, (∏ r : Fin p, gibbsW u y Q (ξs r)) * Qp ξs ^ 3 := by
    have hpow_cl : ∀ c : RepClause n,
        (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
          (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
            frozen Q ξ (c.1 2) (!(c.2 2)))) ^ p =
        ∑ ξs : Fin p → InnerCfg n N, (∏ r : Fin p, gibbsW u y Q (ξs r)) *
          ((∏ r : Fin p, frozen Q (ξs r) (c.1 0) (!(c.2 0))) *
           (∏ r : Fin p, frozen Q (ξs r) (c.1 1) (!(c.2 1))) *
           (∏ r : Fin p, frozen Q (ξs r) (c.1 2) (!(c.2 2)))) := by
      intro c
      have hprod : (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
          (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
            frozen Q ξ (c.1 2) (!(c.2 2)))) ^ p =
          ∏ _ : Fin p, ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
            (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
              frozen Q ξ (c.1 2) (!(c.2 2))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, Fintype.prod_sum (fun (_ : Fin p) (ξ : InnerCfg n N) =>
        gibbsW u y Q ξ * (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
          frozen Q ξ (c.1 2) (!(c.2 2))))]
      simp_rw [Finset.prod_mul_distrib]
    simp only [cTerm]
    simp_rw [hpow_cl]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξs _ => ?_
    rw [← Finset.mul_sum]
    have hcl_cube :
        (1 / (Fintype.card (RepClause n) : ℝ)) *
          ∑ c : RepClause n,
            ((∏ r : Fin p, frozen Q (ξs r) (c.1 0) (!(c.2 0))) *
             (∏ r : Fin p, frozen Q (ξs r) (c.1 1) (!(c.2 1))) *
             (∏ r : Fin p, frozen Q (ξs r) (c.1 2) (!(c.2 2)))) = Qp ξs ^ 3 := by
      let eRep : RepClause n ≃ (Fin 3 → Fin n × Bool) :=
        { toFun := fun c k => (c.1 k, !(c.2 k))
          invFun := fun f => (fun k => (f k).1, fun k => !((f k).2))
          left_inv := fun ⟨v, b⟩ => by ext k <;> simp
          right_inv := fun f => by funext k; ext <;> simp }
      have hsum_rep : ∑ c : RepClause n,
          ((∏ r : Fin p, frozen Q (ξs r) (c.1 0) (!(c.2 0))) *
           (∏ r : Fin p, frozen Q (ξs r) (c.1 1) (!(c.2 1))) *
           (∏ r : Fin p, frozen Q (ξs r) (c.1 2) (!(c.2 2)))) =
          (∑ i : Fin n, ∑ s : Bool, ∏ r : Fin p, frozen Q (ξs r) i s) ^ 3 := by
        rw [← Equiv.sum_comp eRep.symm]
        have hprod3 : ∀ f : Fin 3 → Fin n × Bool,
            ((∏ r : Fin p, frozen Q (ξs r) ((eRep.symm f).1 0) (!((eRep.symm f).2 0))) *
             (∏ r : Fin p, frozen Q (ξs r) ((eRep.symm f).1 1) (!((eRep.symm f).2 1))) *
             (∏ r : Fin p, frozen Q (ξs r) ((eRep.symm f).1 2) (!((eRep.symm f).2 2)))) =
            ∏ k : Fin 3, ∏ r : Fin p, frozen Q (ξs r) (f k).1 (f k).2 := by
          intro f
          rw [Fin.prod_univ_three]
          simp [eRep, mul_assoc]
        simp_rw [hprod3]
        rw [← Fintype.prod_sum (fun (_ : Fin 3) (x : Fin n × Bool) =>
          ∏ r : Fin p, frozen Q (ξs r) x.1 x.2)]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type]
      rw [hsum_rep, card_repClause]
      simp only [Qp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [← mul_assoc, mul_comm (1 / (Fintype.card (RepClause n) : ℝ)) _, mul_assoc, hcl_cube]
  rw [hc_eq, hf_eq, hk_eq]
  have hcomb :
      (∑ ξs : Fin p → InnerCfg n N, (∏ r : Fin p, gibbsW u y Q (ξs r)) * Qp ξs ^ 3) -
      3 * (B ^ 2 * ∑ ξs : Fin p → InnerCfg n N, (∏ r : Fin p, gibbsW u y Q (ξs r)) * Qp ξs) +
      2 * B ^ 3 =
      ∑ ξs : Fin p → InnerCfg n N, (∏ r : Fin p, gibbsW u y Q (ξs r)) *
        ((Qp ξs - B) ^ 2 * (Qp ξs + 2 * B)) := by
    have h2 : 2 * B ^ 3 = ∑ ξs : Fin p → InnerCfg n N,
        (∏ r : Fin p, gibbsW u y Q (ξs r)) * (2 * B ^ 3) := by
      rw [← Finset.sum_mul, hgw_sum, one_mul]
    rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξs _ => by ring
  rw [hcomb]
  refine Finset.sum_nonneg fun ξs _ => mul_nonneg
    (Finset.prod_nonneg fun r _ => gibbsW_nonneg hu0 hu1 Q (ξs r))
    (mul_nonneg (sq_nonneg _) (by linarith [hQp_nn ξs, hB_nn]))

private noncomputable def deltaCl {n N K : ℕ} (u : Fin K → ℝ) (y : ℝ)
    (Q : OuterCfg n N K) : ℝ :=
  (1 / (Fintype.card (RepClause n) : ℝ)) *
    ∑ c : RepClause n, Real.log (Z_addClause u y Q c / Z_val u y Q)

private noncomputable def deltaCav {n N K : ℕ} (u π : Fin K → ℝ) (y : ℝ)
    (Q : OuterCfg n N K) (i : Fin n) (s : Bool) : ℝ :=
  ∑ a : Fin K, ∑ b : Fin K, π a * π b *
    Real.log (Z_addCav u y Q i s (u a * u b) / Z_val u y Q)

private noncomputable def clDerivVal (n : ℕ) (p_c : ℝ) : Option (RepClause n) → ℝ
  | none => -p_c
  | some _ => p_c / (Fintype.card (RepClause n) : ℝ)

private noncomputable def cavDerivVal {K : ℕ} (π : Fin K → ℝ) (p_f : ℝ) :
    Option (Fin K × Fin K) → ℝ
  | none => p_f
  | some ab => -p_f * (π ab.1 * π ab.2)

private noncomputable def PsiDeriv {n N K : ℕ} (u π : Fin K → ℝ)
    (p_c p_f y t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ Q : OuterCfg n N K,
    ((∑ j : Fin N,
        (∏ k ∈ Finset.univ.erase j, optClauseWeight n (t * p_c) (Q.1 k)) *
          clDerivVal n p_c (Q.1 j)) *
      (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q.2 p)) +
     (∏ j : Fin N, optClauseWeight n (t * p_c) (Q.1 j)) *
      (∑ p : CavIdx n N,
        (∏ q ∈ Finset.univ.erase p, cavSlotW π ((1 - t) * p_f) (Q.2 q)) *
          cavDerivVal π p_f (Q.2 p))) *
    Real.log (Z_val u y Q)

private theorem deltaCl_abs_le {n N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hn : 0 < n) (hy : 0 < y)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (Q : OuterCfg n N K) :
    |deltaCl u y Q| ≤ y := by
  set lam_y : ℝ := 1 - Real.exp (-y)
  have hlam0 : 0 ≤ lam_y := by
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hcard_rep_pos : (0 : ℝ) < (Fintype.card (RepClause n) : ℝ) := by
    rw [card_repClause]; positivity
  revert Q
  intro Q
  simp only [deltaCl, abs_mul, abs_of_pos (div_pos one_pos hcard_rep_pos)]
  calc (1 / (Fintype.card (RepClause n) : ℝ)) *
        |∑ c : RepClause n, Real.log (Z_addClause u y Q c / Z_val u y Q)|
      ≤ (1 / (Fintype.card (RepClause n) : ℝ)) *
        ∑ c : RepClause n, |Real.log (Z_addClause u y Q c / Z_val u y Q)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (Fintype.card (RepClause n) : ℝ)) * ∑ _c : RepClause n, y := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
        rw [Z_addClause_div hu0 hu1]
        have hfr0 : 0 ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
            (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
              frozen Q ξ (c.1 2) (!(c.2 2))) :=
          Finset.sum_nonneg fun ξ _ => mul_nonneg (gibbsW_nonneg hu0 hu1 Q ξ)
            (by unfold frozen; split_ifs <;> norm_num)
        have hfr1 : ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
            (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
              frozen Q ξ (c.1 2) (!(c.2 2))) ≤ 1 := by
          calc _ ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * 1 :=
                Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
                  (by unfold frozen; split_ifs <;> norm_num) (gibbsW_nonneg hu0 hu1 Q ξ)
            _ = 1 := by simp [sum_gibbsW hu0 hu1]
        refine abs_log_div_le_of_bounds hy ?_ ?_
        · have : lam_y * ∑ ξ, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2))) ≤ lam_y := by nlinarith
          linarith
        · have : 0 ≤ lam_y * ∑ ξ, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2))) := mul_nonneg hlam0 hfr0
          linarith
    _ = y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [ne_of_gt hcard_rep_pos]

private theorem deltaCav_abs_le {n N K : ℕ} {u π : Fin K → ℝ} {y : ℝ}
    (hy : 0 < y) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1)
    (Q : OuterCfg n N K) (i : Fin n) (s : Bool) :
    |deltaCav u π y Q i s| ≤ y := by
  set lam_y : ℝ := 1 - Real.exp (-y)
  have hlam0 : 0 ≤ lam_y := by
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  revert Q i s
  intro Q i s
  have hπsq : ∑ a : Fin K, ∑ b : Fin K, π a * π b = 1 := by
    simp_rw [← Finset.mul_sum, hπ1, mul_one, hπ1]
  calc |deltaCav u π y Q i s|
      ≤ ∑ a : Fin K, |∑ b : Fin K, π a * π b *
          Real.log (Z_addCav u y Q i s (u a * u b) / Z_val u y Q)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin K, ∑ b : Fin K,
          |π a * π b * Real.log (Z_addCav u y Q i s (u a * u b) / Z_val u y Q)| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin K, ∑ b : Fin K, π a * π b * y := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hπ0 a) (hπ0 b))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ0 a) (hπ0 b))
        rw [Z_addCav_div hu0 hu1]
        have hfr0 : 0 ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s :=
          Finset.sum_nonneg fun ξ _ => mul_nonneg (gibbsW_nonneg hu0 hu1 Q ξ)
            (by unfold frozen; split_ifs <;> norm_num)
        have hfr1 : ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s ≤ 1 := by
          calc _ ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * 1 :=
                Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
                  (by unfold frozen; split_ifs <;> norm_num) (gibbsW_nonneg hu0 hu1 Q ξ)
            _ = 1 := by simp [sum_gibbsW hu0 hu1]
        have huab0 : 0 ≤ u a * u b := mul_nonneg (hu0 a) (hu0 b)
        have huab1 : u a * u b ≤ 1 := mul_le_one_of_bounds (hu0 a) (hu1 a) (hu0 b) (hu1 b)
        refine abs_log_div_le_of_bounds hy ?_ ?_
        · have h1 : (u a * u b) * (∑ ξ, gibbsW u y Q ξ * frozen Q ξ i s) ≤ 1 :=
            mul_le_one_of_bounds huab0 huab1 hfr0 hfr1
          have : lam_y * (u a * u b) * (∑ ξ, gibbsW u y Q ξ * frozen Q ξ i s) ≤ lam_y := by
            rw [mul_assoc]; nlinarith
          linarith
        · have : 0 ≤ lam_y * (u a * u b) * (∑ ξ, gibbsW u y Q ξ * frozen Q ξ i s) :=
            mul_nonneg (mul_nonneg hlam0 huab0) hfr0
          linarith
    _ = y := by simp_rw [← Finset.sum_mul, hπsq, one_mul]

private theorem pointwise_1rsb_bound {n N K : ℕ} {u π : Fin K → ℝ} {α y : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hy : 0 < y)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1) (R : ℕ)
    (Q : OuterCfg n N K) :
    α * deltaCl u y Q - (3 * α / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s) +
      2 * α * clauseLogTerm u π y ≤ 3 * α * (1 - Real.exp (-y)) ^ (R + 1) / Real.exp (-y) := by
  set lam_y : ℝ := 1 - Real.exp (-y)
  set errTay : ℝ := 3 * α * lam_y ^ (R + 1) / Real.exp (-y)
  have hlam0 : 0 ≤ lam_y := by
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hlam1 : lam_y < 1 := by
    have := Real.exp_pos (-y); linarith
  have h1mlam : 1 - lam_y = Real.exp (-y) := by simp [lam_y]
  have hcard_rep_pos : (0 : ℝ) < (Fintype.card (RepClause n) : ℝ) := by
    rw [card_repClause]; positivity
  revert Q
  intro Q
  have hcl_ub : deltaCl u y Q ≤ -∑ p ∈ Finset.range R,
      (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
        ((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
          (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
            (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
              frozen Q ξ (c.1 2) (!(c.2 2)))) ^ (p + 1)) := by
    simp only [deltaCl]
    calc (1 / (Fintype.card (RepClause n) : ℝ)) *
          ∑ c : RepClause n, Real.log (Z_addClause u y Q c / Z_val u y Q)
        ≤ (1 / (Fintype.card (RepClause n) : ℝ)) *
          ∑ c : RepClause n,
            -∑ p ∈ Finset.range R,
              (lam_y * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
                (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                  frozen Q ξ (c.1 2) (!(c.2 2)))) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
          rw [Z_addClause_div hu0 hu1]
          have hfr0 : 0 ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2))) :=
            Finset.sum_nonneg fun ξ _ => mul_nonneg (gibbsW_nonneg hu0 hu1 Q ξ)
              (by unfold frozen; split_ifs <;> norm_num)
          have hfr1 : ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2))) ≤ 1 := by
            calc _ ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * 1 :=
                  Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
                    (by unfold frozen; split_ifs <;> norm_num) (gibbsW_nonneg hu0 hu1 Q ξ)
              _ = 1 := by simp [sum_gibbsW hu0 hu1]
          exact log_one_sub_le_neg_taylor R (mul_nonneg hlam0 hfr0) (by nlinarith)
      _ = _ := by
          rw [Finset.sum_neg_distrib, mul_neg, Finset.sum_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [mul_pow, div_eq_mul_inv]
          rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
  have hcav_lb : -(∑ p ∈ Finset.range R,
      (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
        ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
          π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1))) -
      lam_y ^ (R + 1) / Real.exp (-y) ≤
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s := by
    have hπsq : ∑ a : Fin K, ∑ b : Fin K, π a * π b = 1 := by
      simp_rw [← Finset.mul_sum, hπ1, mul_one, hπ1]
    have hpt_cav : ∀ (i : Fin n) (s : Bool) (a b : Fin K),
        -(∑ p ∈ Finset.range R,
            (lam_y * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s)) ^ (p + 1) /
              ((p + 1 : ℕ) : ℝ)) -
          lam_y ^ (R + 1) / Real.exp (-y) ≤
        Real.log (Z_addCav u y Q i s (u a * u b) / Z_val u y Q) := by
      intro i s a b
      rw [Z_addCav_div hu0 hu1]
      have hfr0 : 0 ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s :=
        Finset.sum_nonneg fun ξ _ => mul_nonneg (gibbsW_nonneg hu0 hu1 Q ξ)
          (by unfold frozen; split_ifs <;> norm_num)
      have hfr1 : ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s ≤ 1 := by
        calc _ ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * 1 :=
              Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
                (by unfold frozen; split_ifs <;> norm_num) (gibbsW_nonneg hu0 hu1 Q ξ)
          _ = 1 := by simp [sum_gibbsW hu0 hu1]
      have huab0 : 0 ≤ u a * u b := mul_nonneg (hu0 a) (hu0 b)
      have huab1 : u a * u b ≤ 1 := mul_le_one_of_bounds (hu0 a) (hu1 a) (hu0 b) (hu1 b)
      have hz0 : 0 ≤ lam_y * (u a * u b * ∑ ξ, gibbsW u y Q ξ * frozen Q ξ i s) :=
        mul_nonneg hlam0 (mul_nonneg huab0 hfr0)
      have hz_le : lam_y * (u a * u b * ∑ ξ, gibbsW u y Q ξ * frozen Q ξ i s) ≤ lam_y := by
        have : u a * u b * ∑ ξ, gibbsW u y Q ξ * frozen Q ξ i s ≤ 1 :=
          mul_le_one_of_bounds huab0 huab1 hfr0 hfr1
        nlinarith
      have hres := neg_taylor_sub_rem_le_log_one_sub R hz0 hz_le hlam1
      rw [h1mlam] at hres
      simpa [lam_y, mul_assoc] using hres
    have hsum_ineq :
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
          π a * π b *
            (-(∑ p ∈ Finset.range R,
                (lam_y * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s)) ^ (p + 1) /
                  ((p + 1 : ℕ) : ℝ)) -
              lam_y ^ (R + 1) / Real.exp (-y)) ≤
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s := by
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ =>
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hpt_cav i s a b) (mul_nonneg (hπ0 a) (hπ0 b)))
        (by positivity)
    refine le_trans ?_ hsum_ineq
    have hsplit_sub :
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
          π a * π b *
            (-(∑ p ∈ Finset.range R,
                (lam_y * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s)) ^ (p + 1) /
                  ((p + 1 : ℕ) : ℝ)) -
              lam_y ^ (R + 1) / Real.exp (-y)) =
        -(∑ p ∈ Finset.range R,
            (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
              ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
                π a * π b *
                  (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1))) -
        lam_y ^ (R + 1) / Real.exp (-y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
      rw [mul_sub, mul_neg]
      congr 1
      · congr 1
        have hswap1 : ∀ i s a b,
            π a * π b * ∑ p ∈ Finset.range R,
              (lam_y * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s)) ^ (p + 1) /
                ((p + 1 : ℕ) : ℝ) =
            ∑ p ∈ Finset.range R,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) := by
          intro i s a b
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_pow]; ring
        simp_rw [hswap1]
        trans (1 / (2 * (n : ℝ))) * ∑ p ∈ Finset.range R,
            (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
              ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
                π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)
        · congr 1
          have s1 : ∀ i s a, ∑ b : Fin K, ∑ p ∈ Finset.range R,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) =
              ∑ p ∈ Finset.range R, ∑ b : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) :=
            fun _ _ _ => Finset.sum_comm
          simp_rw [s1]
          have s2 : ∀ i s, ∑ a : Fin K, ∑ p ∈ Finset.range R, ∑ b : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) =
              ∑ p ∈ Finset.range R, ∑ a : Fin K, ∑ b : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) :=
            fun _ _ => Finset.sum_comm
          simp_rw [s2]
          have s3 : ∀ i, ∑ s : Bool, ∑ p ∈ Finset.range R, ∑ a : Fin K, ∑ b : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) =
              ∑ p ∈ Finset.range R, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) :=
            fun _ => Finset.sum_comm
          simp_rw [s3]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [← Finset.mul_sum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      · have hconst : ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
            π a * π b * (lam_y ^ (R + 1) / Real.exp (-y)) =
            2 * (n : ℝ) * (lam_y ^ (R + 1) / Real.exp (-y)) := by
          have hinner : ∑ a : Fin K, ∑ b : Fin K,
              π a * π b * (lam_y ^ (R + 1) / Real.exp (-y)) =
              lam_y ^ (R + 1) / Real.exp (-y) := by
            simp_rw [← Finset.sum_mul, hπsq, one_mul]
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hconst]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne]
    exact le_of_eq hsplit_sub.symm
  have hlog_ub : clauseLogTerm u π y ≤ -∑ p ∈ Finset.range R,
      (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
        (∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K, π a * π b * π c * (u a * u b * u c) ^ (p + 1)) := by
    unfold clauseLogTerm
    calc ∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
          π a * π b * π c * Real.log (1 - lam_y * (u a * u b * u c))
        ≤ ∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
          π a * π b * π c *
            (-∑ p ∈ Finset.range R, (lam_y * (u a * u b * u c)) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg (hπ0 a) (hπ0 b)) (hπ0 c))
          have huab0 : 0 ≤ u a * u b := mul_nonneg (hu0 a) (hu0 b)
          have huab1 : u a * u b ≤ 1 := mul_le_one_of_bounds (hu0 a) (hu1 a) (hu0 b) (hu1 b)
          have huabc0 : 0 ≤ u a * u b * u c := mul_nonneg huab0 (hu0 c)
          have huabc1 : u a * u b * u c ≤ 1 := mul_le_one_of_bounds huab0 huab1 (hu0 c) (hu1 c)
          exact log_one_sub_le_neg_taylor R (mul_nonneg hlam0 huabc0) (by nlinarith)
      _ = _ := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
          congr 1
          have hswap : ∀ a b c : Fin K,
              π a * π b * π c * ∑ p ∈ Finset.range R,
                (lam_y * (u a * u b * u c)) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) =
              ∑ p ∈ Finset.range R,
                (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                  (π a * π b * π c * (u a * u b * u c) ^ (p + 1)) := by
            intro a b c
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [mul_pow]; ring
          simp_rw [hswap]
          have s1 : ∀ a b, ∑ c : Fin K, ∑ p ∈ Finset.range R,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * π c * (u a * u b * u c) ^ (p + 1)) =
              ∑ p ∈ Finset.range R, ∑ c : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * π c * (u a * u b * u c) ^ (p + 1)) := fun _ _ => Finset.sum_comm
          simp_rw [s1]
          have s2 : ∀ a, ∑ b : Fin K, ∑ p ∈ Finset.range R, ∑ c : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * π c * (u a * u b * u c) ^ (p + 1)) =
              ∑ p ∈ Finset.range R, ∑ b : Fin K, ∑ c : Fin K,
              (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
                (π a * π b * π c * (u a * u b * u c) ^ (p + 1)) := fun _ => Finset.sum_comm
          simp_rw [s2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => by simp_rw [← Finset.mul_sum]
  have hsum_nonneg : 0 ≤ ∑ p ∈ Finset.range R,
      (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
        (((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
            (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2)))) ^ (p + 1)) -
         3 * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
            π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) +
         2 * (∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
            π a * π b * π c * (u a * u b * u c) ^ (p + 1))) := by
    refine Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (pow_nonneg hlam0 _) (by positivity))
        (replica_poly_ineq hn hu0 hu1 hπ0 hπ1 Q (p + 1))
  have hrew : (3 * α / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s) =
      3 * α * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s) := by ring
  rw [hrew]
  have h1 := mul_le_mul_of_nonneg_left hcl_ub (le_of_lt hα)
  have h2 := mul_le_mul_of_nonneg_left hcav_lb (by linarith : 0 ≤ 3 * α)
  have h3 := mul_le_mul_of_nonneg_left hlog_ub (by linarith : 0 ≤ 2 * α)
  have h4 : 0 ≤ α * ∑ p ∈ Finset.range R,
      (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
        (((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
            (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2)))) ^ (p + 1)) -
         3 * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
            π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) +
         2 * (∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
            π a * π b * π c * (u a * u b * u c) ^ (p + 1))) :=
    mul_nonneg (le_of_lt hα) hsum_nonneg
  have hdist :
      ∑ p ∈ Finset.range R,
        (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
          (((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
              (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
                (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                  frozen Q ξ (c.1 2) (!(c.2 2)))) ^ (p + 1)) -
           3 * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
              π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1)) +
           2 * (∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
              π a * π b * π c * (u a * u b * u c) ^ (p + 1))) =
      (∑ p ∈ Finset.range R,
        (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
          ((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
            (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2)))) ^ (p + 1))) -
      3 * (∑ p ∈ Finset.range R,
        (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
          ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
            π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1))) +
      2 * (∑ p ∈ Finset.range R,
        (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
          (∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
            π a * π b * π c * (u a * u b * u c) ^ (p + 1))) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
  rw [hdist] at h4
  set S1 := ∑ p ∈ Finset.range R,
    (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
      ((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
        (∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
          (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
            frozen Q ξ (c.1 2) (!(c.2 2)))) ^ (p + 1))
  set S2 := ∑ p ∈ Finset.range R,
    (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
      ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, ∑ a : Fin K, ∑ b : Fin K,
        π a * π b * (u a * u b * ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ i s) ^ (p + 1))
  set S3 := ∑ p ∈ Finset.range R,
    (lam_y ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
      (∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
        π a * π b * π c * (u a * u b * u c) ^ (p + 1))
  have h4' : 0 ≤ α * S1 - 3 * α * S2 + 2 * α * S3 := by
    have : α * (S1 - 3 * S2 + 2 * S3) = α * S1 - 3 * α * S2 + 2 * α * S3 := by ring
    linarith
  have h1' : α * deltaCl u y Q ≤ -(α * S1) := by linarith
  have h2' : -(3 * α * S2) - errTay ≤ 3 * α * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s) := by
    have : 3 * α * (-S2 - lam_y ^ (R + 1) / Real.exp (-y)) = -(3 * α * S2) - errTay := by
      simp only [errTay]; ring
    linarith
  have h3' : 2 * α * clauseLogTerm u π y ≤ -(2 * α * S3) := by linarith
  linarith

private theorem hasDerivAt_Psi {n N K : ℕ} (u π : Fin K → ℝ) (α y t : ℝ) :
    HasDerivAt (Psi (n := n) (N := N) (K := K) u π α y)
      (PsiDeriv (n := n) (N := N) u π (α * (n : ℝ) / (N : ℝ)) (3 * α / (2 * (N : ℝ))) y t) t := by
  set p_c : ℝ := α * (n : ℝ) / (N : ℝ)
  set p_f : ℝ := 3 * α / (2 * (N : ℝ))
  revert t
  intro t
  unfold Psi
  refine HasDerivAt.const_mul (1 / (n : ℝ)) ?_
  refine HasDerivAt.fun_sum fun Q _ => ?_
  refine HasDerivAt.mul_const ?_ (Real.log (Z_val u y Q))
  have h1 : HasDerivAt (fun x => ∏ j : Fin N, optClauseWeight n (x * p_c) (Q.1 j))
      (∑ j : Fin N, (∏ k ∈ Finset.univ.erase j, optClauseWeight n (t * p_c) (Q.1 k)) *
        clDerivVal n p_c (Q.1 j)) t := by
    refine hasDerivAt_finset_prod Finset.univ
      (fun j x => optClauseWeight n (x * p_c) (Q.1 j)) (fun j _ => clDerivVal n p_c (Q.1 j)) t ?_
    intro j _
    cases Q.1 j with
    | none =>
      have hfun : (fun x : ℝ => optClauseWeight n (x * p_c) none) = fun x => 1 - x * p_c := by
        funext x; exact optClauseWeight_none n (x * p_c)
      rw [hfun]
      simpa [clDerivVal] using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const p_c)
    | some c =>
      have hfun : (fun x : ℝ => optClauseWeight n (x * p_c) (some c)) =
          fun x => (x * p_c) / (Fintype.card (RepClause n) : ℝ) := by
        funext x; exact optClauseWeight_some n (x * p_c) c
      rw [hfun]
      simpa [clDerivVal] using ((hasDerivAt_id t).mul_const p_c).div_const (Fintype.card (RepClause n) : ℝ)
  have h2 : HasDerivAt (fun x => ∏ p : CavIdx n N, cavSlotW π ((1 - x) * p_f) (Q.2 p))
      (∑ p : CavIdx n N, (∏ q ∈ Finset.univ.erase p, cavSlotW π ((1 - t) * p_f) (Q.2 q)) *
        cavDerivVal π p_f (Q.2 p)) t := by
    refine hasDerivAt_finset_prod Finset.univ
      (fun p x => cavSlotW π ((1 - x) * p_f) (Q.2 p)) (fun p _ => cavDerivVal π p_f (Q.2 p)) t ?_
    intro p _
    have h1mx : HasDerivAt (fun x : ℝ => (1 - x) * p_f) (-p_f) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const p_f
    cases Q.2 p with
    | none =>
      have hfun : (fun x : ℝ => cavSlotW π ((1 - x) * p_f) none) = fun x => 1 - (1 - x) * p_f := by
        funext x; rfl
      rw [hfun]
      simpa [cavDerivVal] using (hasDerivAt_const t (1 : ℝ)).fun_sub h1mx
    | some ab =>
      have hfun : (fun x : ℝ => cavSlotW π ((1 - x) * p_f) (some ab)) =
          fun x => ((1 - x) * p_f) * (π ab.1 * π ab.2) := by
        funext x; rfl
      rw [hfun]
      simpa [cavDerivVal] using h1mx.mul_const (π ab.1 * π ab.2)
  have hmul := h1.fun_mul h2
  exact hmul

private theorem clSlot_deriv_eq {n N K : ℕ} {u π : Fin K → ℝ} {y : ℝ}
    (hn : 0 < n) (hy : 0 < y)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (p_c p_f t : ℝ) (j₀ : Fin N) :
    ∑ Q : OuterCfg n N K,
      ((∏ k ∈ Finset.univ.erase j₀, optClauseWeight n (t * p_c) (Q.1 k)) * clDerivVal n p_c (Q.1 j₀)) *
        (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q.2 p)) * Real.log (Z_val u y Q) =
    p_c * ∑ Q : OuterCfg n N K,
      outerWeight π p_c p_f t Q * deltaCl u y (Function.update Q.1 j₀ none, Q.2) := by
  have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcard_rep_pos : (0 : ℝ) < (Fintype.card (RepClause n) : ℝ) := by
    rw [card_repClause]; positivity
  revert j₀
  intro j₀
  let restW : OuterCfg n N K → ℝ := fun Q =>
    (∏ k ∈ Finset.univ.erase j₀, optClauseWeight n (t * p_c) (Q.1 k)) *
      (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q.2 p))
  let fib0 := Finset.univ.filter (fun Q : OuterCfg n N K => Q.1 j₀ = none)
  have hfib_sum : ∀ g : OuterCfg n N K → ℝ,
      ∑ Q : OuterCfg n N K, g Q =
        ∑ o : Option (RepClause n), ∑ Q ∈ fib0, g (Function.update Q.1 j₀ o, Q.2) := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q : OuterCfg n N K => Q.1 j₀)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun o _ => ?_
    refine (Finset.sum_bij (fun Q _ => (Function.update Q.1 j₀ o, Q.2)) ?_ ?_ ?_ ?_).symm
    · intro Q _; simp
    · intro Q₁ h₁ Q₂ h₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      refine Prod.ext (funext fun j => ?_) h2
      by_cases hj : j = j₀
      · subst hj
        rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      · have := congrFun h1 j
        simpa [Function.update_of_ne hj] using this
    · intro Q hQ
      refine ⟨(Function.update Q.1 j₀ none, Q.2), by simp [fib0], ?_⟩
      refine Prod.ext (funext fun j => ?_) rfl
      by_cases hj : j = j₀
      · subst hj; simp [(Finset.mem_filter.mp hQ).2]
      · simp [Function.update_of_ne hj]
    · intro _ _; rfl
  have hrest_upd : ∀ Q o, restW (Function.update Q.1 j₀ o, Q.2) = restW Q := by
    intro Q o; unfold restW; congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    dsimp only
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hLHS : ∑ Q : OuterCfg n N K,
      restW Q * clDerivVal n p_c (Q.1 j₀) * Real.log (Z_val u y Q) =
      p_c * ∑ Q ∈ fib0, restW Q * deltaCl u y Q := by
    rw [hfib_sum, Fintype.sum_option]
    simp only [Function.update_self, clDerivVal]
    have hnone_term : ∑ Q ∈ fib0,
        restW (Function.update Q.1 j₀ none, Q.2) * (-p_c) *
          Real.log (Z_val u y (Function.update Q.1 j₀ none, Q.2)) =
        -p_c * ∑ Q ∈ fib0, restW Q * Real.log (Z_val u y Q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hupd : (Function.update Q.1 j₀ none, Q.2) = Q :=
        Prod.ext (Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hQ).2.symm) rfl
      rw [hupd]; ring
    have hsome_term : ∑ c : RepClause n, ∑ Q ∈ fib0,
        restW (Function.update Q.1 j₀ (some c), Q.2) *
          (p_c / (Fintype.card (RepClause n) : ℝ)) *
          Real.log (Z_val u y (Function.update Q.1 j₀ (some c), Q.2)) =
        p_c * ∑ Q ∈ fib0, restW Q *
          ((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
            Real.log (Z_addClause u y Q c)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQnone : Q.1 j₀ = none := (Finset.mem_filter.mp hQ).2
      have hterm : ∀ c : RepClause n,
          restW (Function.update Q.1 j₀ (some c), Q.2) *
            (p_c / (Fintype.card (RepClause n) : ℝ)) *
            Real.log (Z_val u y (Function.update Q.1 j₀ (some c), Q.2)) =
          p_c * restW Q * (1 / (Fintype.card (RepClause n) : ℝ)) *
            Real.log (Z_addClause u y Q c) := by
        intro c
        rw [hrest_upd, Z_update_clause_eq u y Q j₀ hQnone c]
        ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hnone_term, hsome_term]
    have hsub : -p_c * ∑ Q ∈ fib0, restW Q * Real.log (Z_val u y Q) +
        p_c * ∑ Q ∈ fib0, restW Q *
          ((1 / (Fintype.card (RepClause n) : ℝ)) * ∑ c : RepClause n,
            Real.log (Z_addClause u y Q c)) =
        p_c * ∑ Q ∈ fib0, restW Q * deltaCl u y Q := by
      rw [neg_mul, ← sub_eq_neg_add, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [← mul_sub]
      congr 1
      have hlogdiv : ∀ c : RepClause n,
          Real.log (Z_addClause u y Q c / Z_val u y Q) =
            Real.log (Z_addClause u y Q c) - Real.log (Z_val u y Q) := by
        intro c
        have hZp : 0 < Z_val u y Q := Z_val_pos hu0 hu1 Q
        have hZc : 0 < Z_addClause u y Q c := by
          have hdiv := Z_addClause_div (y := y) hu0 hu1 Q c
          have hfr1 : ∑ ξ : InnerCfg n N, gibbsW u y Q ξ *
              (frozen Q ξ (c.1 0) (!(c.2 0)) * frozen Q ξ (c.1 1) (!(c.2 1)) *
                frozen Q ξ (c.1 2) (!(c.2 2))) ≤ 1 := by
            calc _ ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * 1 :=
                  Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
                    (by unfold frozen; split_ifs <;> norm_num) (gibbsW_nonneg hu0 hu1 Q ξ)
              _ = 1 := by simp [sum_gibbsW hu0 hu1]
          have hge : Real.exp (-y) ≤ Z_addClause u y Q c / Z_val u y Q := by
            rw [hdiv]; nlinarith
          have hpos : 0 < Z_addClause u y Q c / Z_val u y Q :=
            lt_of_lt_of_le (Real.exp_pos _) hge
          exact (div_pos_iff_of_pos_right hZp).mp hpos
        exact Real.log_div (ne_of_gt hZc) (ne_of_gt hZp)
      simp only [deltaCl]
      simp_rw [hlogdiv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_sub]
      congr 1
      field_simp [ne_of_gt hcard_rep_pos]
    exact hsub
  have hRHS : ∑ Q : OuterCfg n N K,
      outerWeight π p_c p_f t Q * deltaCl u y (Function.update Q.1 j₀ none, Q.2) =
      ∑ Q ∈ fib0, restW Q * deltaCl u y Q := by
    rw [hfib_sum]
    have hstep : ∀ o : Option (RepClause n), ∑ Q ∈ fib0,
        outerWeight π p_c p_f t (Function.update Q.1 j₀ o, Q.2) *
          deltaCl u y (Function.update (Function.update Q.1 j₀ o) j₀ none, Q.2) =
        optClauseWeight n (t * p_c) o * ∑ Q ∈ fib0, restW Q * deltaCl u y Q := by
      intro o
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hupd : (Function.update (Function.update Q.1 j₀ o) j₀ none, Q.2) = Q := by
        rw [Function.update_idem]
        exact Prod.ext (Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hQ).2.symm) rfl
      rw [hupd]
      have how : outerWeight π p_c p_f t (Function.update Q.1 j₀ o, Q.2) =
          optClauseWeight n (t * p_c) o * restW Q := by
        unfold outerWeight restW
        dsimp only
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), Function.update_self]
        have hprod : ∏ k ∈ Finset.univ.erase j₀,
            optClauseWeight n (t * p_c) (Function.update Q.1 j₀ o k) =
            ∏ k ∈ Finset.univ.erase j₀, optClauseWeight n (t * p_c) (Q.1 k) :=
          Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hprod]; ring
      rw [how]; ring
    simp_rw [hstep, ← Finset.sum_mul, sum_optClauseWeight hn, one_mul]
  rw [hRHS]
  convert hLHS using 1
  refine Finset.sum_congr rfl fun Q _ => by simp only [restW]; ring

private theorem cavSlot_deriv_eq {n N K : ℕ} {u π : Fin K → ℝ} {y : ℝ}
    (hy : 0 < y) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ1 : ∑ a : Fin K, π a = 1)
    (p_c p_f t : ℝ) (p₀ : CavIdx n N) :
    ∑ Q : OuterCfg n N K,
      (∏ j : Fin N, optClauseWeight n (t * p_c) (Q.1 j)) *
        ((∏ q ∈ Finset.univ.erase p₀, cavSlotW π ((1 - t) * p_f) (Q.2 q)) *
          cavDerivVal π p_f (Q.2 p₀)) * Real.log (Z_val u y Q) =
    -p_f * ∑ Q : OuterCfg n N K,
      outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1 := by
  have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  revert p₀
  intro p₀
  let restW : OuterCfg n N K → ℝ := fun Q =>
    (∏ j : Fin N, optClauseWeight n (t * p_c) (Q.1 j)) *
      (∏ q ∈ Finset.univ.erase p₀, cavSlotW π ((1 - t) * p_f) (Q.2 q))
  let fib0 := Finset.univ.filter (fun Q : OuterCfg n N K => Q.2 p₀ = none)
  have hfib_sum : ∀ g : OuterCfg n N K → ℝ,
      ∑ Q : OuterCfg n N K, g Q =
        ∑ o : Option (Fin K × Fin K), ∑ Q ∈ fib0, g (Q.1, Function.update Q.2 p₀ o) := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q : OuterCfg n N K => Q.2 p₀)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun o _ => ?_
    refine (Finset.sum_bij (fun Q _ => (Q.1, Function.update Q.2 p₀ o)) ?_ ?_ ?_ ?_).symm
    · intro Q _; simp
    · intro Q₁ h₁ Q₂ h₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      refine Prod.ext h1 (funext fun p => ?_)
      by_cases hp : p = p₀
      · subst hp
        rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      · have := congrFun h2 p
        simpa [Function.update_of_ne hp] using this
    · intro Q hQ
      refine ⟨(Q.1, Function.update Q.2 p₀ none), by simp [fib0], ?_⟩
      refine Prod.ext rfl (funext fun p => ?_)
      by_cases hp : p = p₀
      · subst hp; simp [(Finset.mem_filter.mp hQ).2]
      · simp [Function.update_of_ne hp]
    · intro _ _; rfl
  have hrest_upd : ∀ Q o, restW (Q.1, Function.update Q.2 p₀ o) = restW Q := by
    intro Q o; unfold restW; congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    dsimp only
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  have hπsq : ∑ a : Fin K, ∑ b : Fin K, π a * π b = 1 := by
    simp_rw [← Finset.mul_sum, hπ1, mul_one, hπ1]
  have hLHS : ∑ Q : OuterCfg n N K,
      restW Q * cavDerivVal π p_f (Q.2 p₀) * Real.log (Z_val u y Q) =
      -p_f * ∑ Q ∈ fib0, restW Q * deltaCav u π y Q p₀.1 p₀.2.1 := by
    rw [hfib_sum, Fintype.sum_option]
    simp only [Function.update_self, cavDerivVal]
    have hnone_term : ∑ Q ∈ fib0,
        restW (Q.1, Function.update Q.2 p₀ none) * p_f *
          Real.log (Z_val u y (Q.1, Function.update Q.2 p₀ none)) =
        p_f * ∑ Q ∈ fib0, restW Q * Real.log (Z_val u y Q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hupd : (Q.1, Function.update Q.2 p₀ none) = Q :=
        Prod.ext rfl (Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hQ).2.symm)
      rw [hupd]; ring
    have hsome_term : ∑ ab : Fin K × Fin K, ∑ Q ∈ fib0,
        restW (Q.1, Function.update Q.2 p₀ (some ab)) * (-p_f * (π ab.1 * π ab.2)) *
          Real.log (Z_val u y (Q.1, Function.update Q.2 p₀ (some ab))) =
        -p_f * ∑ Q ∈ fib0, restW Q *
          ∑ a : Fin K, ∑ b : Fin K, π a * π b *
            Real.log (Z_addCav u y Q p₀.1 p₀.2.1 (u a * u b)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQnone : Q.2 p₀ = none := (Finset.mem_filter.mp hQ).2
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a b : Fin K,
          restW (Q.1, Function.update Q.2 p₀ (some (a, b))) * (-p_f * (π a * π b)) *
            Real.log (Z_val u y (Q.1, Function.update Q.2 p₀ (some (a, b)))) =
          (-p_f * restW Q) * (π a * π b *
            Real.log (Z_addCav u y Q p₀.1 p₀.2.1 (u a * u b))) := by
        intro a b
        rw [hrest_upd, Z_update_cav_eq u y Q p₀ hQnone (a, b)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hnone_term, hsome_term]
    have hcomb : p_f * ∑ Q ∈ fib0, restW Q * Real.log (Z_val u y Q) +
        -p_f * ∑ Q ∈ fib0, restW Q *
          ∑ a : Fin K, ∑ b : Fin K, π a * π b *
            Real.log (Z_addCav u y Q p₀.1 p₀.2.1 (u a * u b)) =
        -p_f * ∑ Q ∈ fib0, restW Q * deltaCav u π y Q p₀.1 p₀.2.1 := by
      have hneg : p_f * ∑ Q ∈ fib0, restW Q * Real.log (Z_val u y Q) =
          -(-p_f * ∑ Q ∈ fib0, restW Q * Real.log (Z_val u y Q)) := by ring
      rw [hneg, neg_add_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [← mul_sub]
      congr 1
      have hlogdiv : ∀ a b : Fin K,
          Real.log (Z_addCav u y Q p₀.1 p₀.2.1 (u a * u b) / Z_val u y Q) =
            Real.log (Z_addCav u y Q p₀.1 p₀.2.1 (u a * u b)) - Real.log (Z_val u y Q) := by
        intro a b
        have hZp : 0 < Z_val u y Q := Z_val_pos hu0 hu1 Q
        have hZc : 0 < Z_addCav u y Q p₀.1 p₀.2.1 (u a * u b) := by
          have hdiv := Z_addCav_div (y := y) hu0 hu1 Q p₀.1 p₀.2.1 (u a * u b)
          have hfr0 : 0 ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ p₀.1 p₀.2.1 :=
            Finset.sum_nonneg fun ξ _ => mul_nonneg (gibbsW_nonneg hu0 hu1 Q ξ)
              (by unfold frozen; split_ifs <;> norm_num)
          have hfr1 : ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * frozen Q ξ p₀.1 p₀.2.1 ≤ 1 := by
            calc _ ≤ ∑ ξ : InnerCfg n N, gibbsW u y Q ξ * 1 :=
                  Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
                    (by unfold frozen; split_ifs <;> norm_num) (gibbsW_nonneg hu0 hu1 Q ξ)
              _ = 1 := by simp [sum_gibbsW hu0 hu1]
          have huab1 : u a * u b ≤ 1 := mul_le_one_of_bounds (hu0 a) (hu1 a) (hu0 b) (hu1 b)
          have hprod1 : u a * u b * ∑ ξ, gibbsW u y Q ξ * frozen Q ξ p₀.1 p₀.2.1 ≤ 1 :=
            mul_le_one_of_bounds (mul_nonneg (hu0 a) (hu0 b)) huab1 hfr0 hfr1
          have hge : Real.exp (-y) ≤ Z_addCav u y Q p₀.1 p₀.2.1 (u a * u b) / Z_val u y Q := by
            rw [hdiv, mul_assoc]; nlinarith
          exact (div_pos_iff_of_pos_right hZp).mp (lt_of_lt_of_le (Real.exp_pos _) hge)
        exact Real.log_div (ne_of_gt hZc) (ne_of_gt hZp)
      simp only [deltaCav]
      simp_rw [hlogdiv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπsq, one_mul]
    exact hcomb
  have hRHS : ∑ Q : OuterCfg n N K,
      outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1 =
      ∑ Q ∈ fib0, restW Q * deltaCav u π y Q p₀.1 p₀.2.1 := by
    rw [hfib_sum]
    have hstep : ∀ o : Option (Fin K × Fin K), ∑ Q ∈ fib0,
        outerWeight π p_c p_f t (Q.1, Function.update Q.2 p₀ o) *
          deltaCav u π y (Q.1, Function.update (Function.update Q.2 p₀ o) p₀ none) p₀.1 p₀.2.1 =
        cavSlotW π ((1 - t) * p_f) o * ∑ Q ∈ fib0, restW Q * deltaCav u π y Q p₀.1 p₀.2.1 := by
      intro o
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hupd : (Q.1, Function.update (Function.update Q.2 p₀ o) p₀ none) = Q := by
        rw [Function.update_idem]
        exact Prod.ext rfl (Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hQ).2.symm)
      rw [hupd]
      have how : outerWeight π p_c p_f t (Q.1, Function.update Q.2 p₀ o) =
          cavSlotW π ((1 - t) * p_f) o * restW Q := by
        unfold outerWeight restW
        dsimp only
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀), Function.update_self]
        have hprod : ∏ q ∈ Finset.univ.erase p₀,
            cavSlotW π ((1 - t) * p_f) (Function.update Q.2 p₀ o q) =
            ∏ q ∈ Finset.univ.erase p₀, cavSlotW π ((1 - t) * p_f) (Q.2 q) :=
          Finset.prod_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
        rw [hprod]; ring
      rw [how]; ring
    simp_rw [hstep, ← Finset.sum_mul, sum_cavSlotW hπ1, one_mul]
  rw [hRHS]
  convert hLHS using 1
  refine Finset.sum_congr rfl fun Q _ => by simp only [restW]; ring

private theorem clSlot_coup_le {n N K : ℕ} {u π : Fin K → ℝ} {y p_c p_f t : ℝ}
    (hn : 0 < n) (hy : 0 < y)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1)
    (hpc0 : 0 ≤ p_c) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (htp_c0 : 0 ≤ t * p_c) (htp_c1 : t * p_c ≤ 1)
    (htp_f0 : 0 ≤ (1 - t) * p_f) (htp_f1 : (1 - t) * p_f ≤ 1)
    (j₀ : Fin N) :
    ∑ Q : OuterCfg n N K,
      outerWeight π p_c p_f t Q * (deltaCl u y (Function.update Q.1 j₀ none, Q.2) - deltaCl u y Q) ≤
    2 * y * p_c := by
  have how_nn : ∀ Q : OuterCfg n N K, 0 ≤ outerWeight π p_c p_f t Q :=
    outerWeight_nonneg hπ0 htp_c0 htp_c1 htp_f0 htp_f1
  revert j₀
  intro j₀
  have hprob_active : ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.1 j₀ ≠ none),
      outerWeight π p_c p_f t Q = t * p_c := by
    have htot := sum_outerWeight (N := N) hn hπ1 p_c p_f t
    have hsplit : ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q =
        (∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.1 j₀ = none),
          outerWeight π p_c p_f t Q) +
        (∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.1 j₀ ≠ none),
          outerWeight π p_c p_f t Q) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Q : OuterCfg n N K => Q.1 j₀ = none) _).symm
    have hnone_prob : ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.1 j₀ = none),
        outerWeight π p_c p_f t Q = 1 - t * p_c := by
      have h1 : ∑ Q : OuterCfg n N K,
          (if Q.1 j₀ = none then outerWeight π p_c p_f t Q else 0) = 1 - t * p_c := by
        unfold outerWeight
        rw [Fintype.sum_prod_type]
        have hQ2 : ∑ Q₂ : CavIdx n N → Option (Fin K × Fin K),
            ∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q₂ p) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : CavIdx n N) (o : Option (Fin K × Fin K)) =>
            cavSlotW π ((1 - t) * p_f) o)]
          exact Finset.prod_eq_one fun _ _ => sum_cavSlotW hπ1 _
        have hsplit1 : ∀ Q₁ : Fin N → Option (RepClause n),
            ∑ Q₂ : CavIdx n N → Option (Fin K × Fin K),
              (if Q₁ j₀ = none then (∏ j : Fin N, optClauseWeight n (t * p_c) (Q₁ j)) *
                (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q₂ p)) else 0) =
            (if Q₁ j₀ = none then ∏ j : Fin N, optClauseWeight n (t * p_c) (Q₁ j) else 0) := by
          intro Q₁
          by_cases h : Q₁ j₀ = none
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, hQ2, mul_one]
          · simp [h]
        simp_rw [hsplit1]
        have hprod_ite : ∀ Q₁ : Fin N → Option (RepClause n),
            (if Q₁ j₀ = none then ∏ j : Fin N, optClauseWeight n (t * p_c) (Q₁ j) else 0) =
            ∏ j : Fin N, if j = j₀ then (if Q₁ j = none then 1 - t * p_c else 0)
              else optClauseWeight n (t * p_c) (Q₁ j) := by
          intro Q₁
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if j = j₀ then (if Q₁ j = none then 1 - t * p_c else 0)
              else optClauseWeight n (t * p_c) (Q₁ j)) (Finset.mem_univ j₀)]
          simp only [↓reduceIte]
          have hr : ∏ j ∈ Finset.univ.erase j₀,
              (if j = j₀ then (if Q₁ j = none then 1 - t * p_c else 0)
                else optClauseWeight n (t * p_c) (Q₁ j)) =
              ∏ j ∈ Finset.univ.erase j₀, optClauseWeight n (t * p_c) (Q₁ j) :=
            Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hr]
          by_cases h : Q₁ j₀ = none
          · simp only [h, ↓reduceIte]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), h, optClauseWeight_none]
          · simp [h]
        simp_rw [hprod_ite]
        rw [← Fintype.prod_sum (fun (j : Fin N) (o : Option (RepClause n)) =>
          if j = j₀ then (if o = none then 1 - t * p_c else 0) else optClauseWeight n (t * p_c) o)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        have hr : ∏ j ∈ Finset.univ.erase j₀, ∑ o : Option (RepClause n),
            (if j = j₀ then (if o = none then 1 - t * p_c else 0)
              else optClauseWeight n (t * p_c) o) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          simp [Finset.ne_of_mem_erase hj, sum_optClauseWeight hn]
        rw [hr, mul_one, Fintype.sum_option]
        simp
      rwa [← Finset.sum_filter] at h1
    linarith
  calc ∑ Q : OuterCfg n N K,
        outerWeight π p_c p_f t Q * (deltaCl u y (Function.update Q.1 j₀ none, Q.2) - deltaCl u y Q)
      = ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.1 j₀ ≠ none),
        outerWeight π p_c p_f t Q * (deltaCl u y (Function.update Q.1 j₀ none, Q.2) - deltaCl u y Q) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun Q _ hQ => ?_).symm
        have heq : Q.1 j₀ = none := by
          have := Finset.mem_filter.not.mp hQ
          simp only [Finset.mem_univ, true_and, not_not] at this
          exact this
        have hupd : Function.update Q.1 j₀ none = Q.1 := Function.update_eq_self_iff.mpr heq.symm
        rw [hupd, sub_self, mul_zero]
    _ ≤ ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.1 j₀ ≠ none),
        outerWeight π p_c p_f t Q * (2 * y) := by
        refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_ (how_nn Q)
        have h1 := (abs_le.mp (deltaCl_abs_le hn hy hu0 hu1 (Function.update Q.1 j₀ none, Q.2))).2
        have h2 := (abs_le.mp (deltaCl_abs_le hn hy hu0 hu1 Q)).1
        linarith
    _ = (2 * y) * (t * p_c) := by rw [← Finset.sum_mul, hprob_active]; ring
    _ ≤ 2 * y * p_c := by
        have hle : t * p_c ≤ p_c := by nlinarith
        exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * y)).trans_eq (by ring)

private theorem cavSlot_coup_le {n N K : ℕ} {u π : Fin K → ℝ} {y p_c p_f t : ℝ}
    (hn : 0 < n) (hy : 0 < y)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1)
    (hpf0 : 0 ≤ p_f) (ht0 : 0 ≤ t) (_ht1 : t ≤ 1)
    (htp_c0 : 0 ≤ t * p_c) (htp_c1 : t * p_c ≤ 1)
    (htp_f0 : 0 ≤ (1 - t) * p_f) (htp_f1 : (1 - t) * p_f ≤ 1)
    (p₀ : CavIdx n N) :
    ∑ Q : OuterCfg n N K,
      outerWeight π p_c p_f t Q *
        (deltaCav u π y Q p₀.1 p₀.2.1 - deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1) ≤
    2 * y * p_f := by
  have how_nn : ∀ Q : OuterCfg n N K, 0 ≤ outerWeight π p_c p_f t Q :=
    outerWeight_nonneg hπ0 htp_c0 htp_c1 htp_f0 htp_f1
  revert p₀
  intro p₀
  have hprob_active : ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.2 p₀ ≠ none),
      outerWeight π p_c p_f t Q = (1 - t) * p_f := by
    have htot := sum_outerWeight (N := N) hn hπ1 p_c p_f t
    have hsplit : ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q =
        (∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.2 p₀ = none),
          outerWeight π p_c p_f t Q) +
        (∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.2 p₀ ≠ none),
          outerWeight π p_c p_f t Q) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Q : OuterCfg n N K => Q.2 p₀ = none) _).symm
    have hnone_prob : ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.2 p₀ = none),
        outerWeight π p_c p_f t Q = 1 - (1 - t) * p_f := by
      have h1 : ∑ Q : OuterCfg n N K,
          (if Q.2 p₀ = none then outerWeight π p_c p_f t Q else 0) = 1 - (1 - t) * p_f := by
        unfold outerWeight
        rw [Fintype.sum_prod_type_right]
        have hQ1 : ∑ Q₁ : Fin N → Option (RepClause n),
            ∏ j : Fin N, optClauseWeight n (t * p_c) (Q₁ j) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin N) (o : Option (RepClause n)) =>
            optClauseWeight n (t * p_c) o)]
          exact Finset.prod_eq_one fun _ _ => sum_optClauseWeight hn _
        have hsplit2 : ∀ Q₂ : CavIdx n N → Option (Fin K × Fin K),
            ∑ Q₁ : Fin N → Option (RepClause n),
              (if Q₂ p₀ = none then (∏ j : Fin N, optClauseWeight n (t * p_c) (Q₁ j)) *
                (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q₂ p)) else 0) =
            (if Q₂ p₀ = none then ∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q₂ p) else 0) := by
          intro Q₂
          by_cases h : Q₂ p₀ = none
          · simp only [h, ↓reduceIte, ← Finset.sum_mul, hQ1, one_mul]
          · simp [h]
        simp_rw [hsplit2]
        have hprod_ite : ∀ Q₂ : CavIdx n N → Option (Fin K × Fin K),
            (if Q₂ p₀ = none then ∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q₂ p) else 0) =
            ∏ p : CavIdx n N, if p = p₀ then (if Q₂ p = none then 1 - (1 - t) * p_f else 0)
              else cavSlotW π ((1 - t) * p_f) (Q₂ p) := by
          intro Q₂
          rw [← Finset.mul_prod_erase Finset.univ
            (fun p => if p = p₀ then (if Q₂ p = none then 1 - (1 - t) * p_f else 0)
              else cavSlotW π ((1 - t) * p_f) (Q₂ p)) (Finset.mem_univ p₀)]
          simp only [↓reduceIte]
          have hr : ∏ p ∈ Finset.univ.erase p₀,
              (if p = p₀ then (if Q₂ p = none then 1 - (1 - t) * p_f else 0)
                else cavSlotW π ((1 - t) * p_f) (Q₂ p)) =
              ∏ p ∈ Finset.univ.erase p₀, cavSlotW π ((1 - t) * p_f) (Q₂ p) :=
            Finset.prod_congr rfl fun p hp => by simp [Finset.ne_of_mem_erase hp]
          rw [hr]
          by_cases h : Q₂ p₀ = none
          · simp only [h, ↓reduceIte]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀), h]
            rfl
          · simp [h]
        simp_rw [hprod_ite]
        rw [← Fintype.prod_sum (fun (p : CavIdx n N) (o : Option (Fin K × Fin K)) =>
          if p = p₀ then (if o = none then 1 - (1 - t) * p_f else 0)
            else cavSlotW π ((1 - t) * p_f) o)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀)]
        have hr : ∏ p ∈ Finset.univ.erase p₀, ∑ o : Option (Fin K × Fin K),
            (if p = p₀ then (if o = none then 1 - (1 - t) * p_f else 0)
              else cavSlotW π ((1 - t) * p_f) o) = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          simp [Finset.ne_of_mem_erase hp, sum_cavSlotW hπ1]
        rw [hr, mul_one, Fintype.sum_option]
        simp
      rwa [← Finset.sum_filter] at h1
    linarith
  calc ∑ Q : OuterCfg n N K,
        outerWeight π p_c p_f t Q *
          (deltaCav u π y Q p₀.1 p₀.2.1 - deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1)
      = ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.2 p₀ ≠ none),
        outerWeight π p_c p_f t Q *
          (deltaCav u π y Q p₀.1 p₀.2.1 - deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun Q _ hQ => ?_).symm
        have heq : Q.2 p₀ = none := by
          have := Finset.mem_filter.not.mp hQ
          simp only [Finset.mem_univ, true_and, not_not] at this
          exact this
        have hupd : Function.update Q.2 p₀ none = Q.2 := Function.update_eq_self_iff.mpr heq.symm
        rw [hupd, sub_self, mul_zero]
    _ ≤ ∑ Q ∈ Finset.univ.filter (fun Q : OuterCfg n N K => Q.2 p₀ ≠ none),
        outerWeight π p_c p_f t Q * (2 * y) := by
        refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_ (how_nn Q)
        have h1 := (abs_le.mp (deltaCav_abs_le hy hu0 hu1 hπ0 hπ1 Q p₀.1 p₀.2.1)).2
        have h2 := (abs_le.mp (deltaCav_abs_le hy hu0 hu1 hπ0 hπ1 (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1)).1
        linarith
    _ = (2 * y) * ((1 - t) * p_f) := by rw [← Finset.sum_mul, hprob_active]; ring
    _ ≤ 2 * y * p_f := by
        have hle : (1 - t) * p_f ≤ p_f := by nlinarith
        exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * y)).trans_eq (by ring)

public theorem Psi_one_le_Psi_zero {n N K : ℕ} {u π : Fin K → ℝ} {α y : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hα : 0 < α) (hy : 0 < y)
    (hpc1 : α * (n : ℝ) / (N : ℝ) ≤ 1) (hpf1 : 3 * α / (2 * (N : ℝ)) ≤ 1)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1) (R : ℕ) :
    Psi (n := n) (N := N) (K := K) u π α y 1 ≤
      Psi (n := n) (N := N) (K := K) u π α y 0 - 2 * α * clauseLogTerm u π y +
        (2 * y * α ^ 2 * (n : ℝ) + 9 * y * α ^ 2) / (N : ℝ) +
        3 * α * (1 - Real.exp (-y)) ^ (R + 1) / Real.exp (-y) := by
  set p_c : ℝ := α * (n : ℝ) / (N : ℝ)
  set p_f : ℝ := 3 * α / (2 * (N : ℝ))
  set errCoup : ℝ := (2 * y * α ^ 2 * (n : ℝ) + 9 * y * α ^ 2) / (N : ℝ)
  set errTay : ℝ := 3 * α * (1 - Real.exp (-y)) ^ (R + 1) / Real.exp (-y)
  have hpc0 : 0 ≤ p_c := by positivity
  have hpf0 : 0 ≤ p_f := by positivity
  have hPsi'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      PsiDeriv (n := n) (N := N) u π p_c p_f y t + 2 * α * clauseLogTerm u π y ≤ errCoup + errTay := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have htp_c0 : 0 ≤ t * p_c := mul_nonneg ht0 hpc0
    have htp_c1 : t * p_c ≤ 1 := by nlinarith
    have htp_f0 : 0 ≤ (1 - t) * p_f := mul_nonneg (by linarith) hpf0
    have htp_f1 : (1 - t) * p_f ≤ 1 := by nlinarith
    have how_nn : ∀ Q : OuterCfg n N K, 0 ≤ outerWeight π p_c p_f t Q :=
      outerWeight_nonneg hπ0 htp_c0 htp_c1 htp_f0 htp_f1
    have hPsi'_eq : PsiDeriv (n := n) (N := N) u π p_c p_f y t =
        (1 / (n : ℝ)) * (p_c * ∑ j₀ : Fin N, ∑ Q : OuterCfg n N K,
          outerWeight π p_c p_f t Q * deltaCl u y (Function.update Q.1 j₀ none, Q.2)) -
        (1 / (n : ℝ)) * (p_f * ∑ p₀ : CavIdx n N, ∑ Q : OuterCfg n N K,
          outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1) := by
      simp only [PsiDeriv]
      have hdist : ∑ Q : OuterCfg n N K,
          ((∑ j : Fin N, (∏ k ∈ Finset.univ.erase j, optClauseWeight n (t * p_c) (Q.1 k)) *
              clDerivVal n p_c (Q.1 j)) *
            (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q.2 p)) +
           (∏ j : Fin N, optClauseWeight n (t * p_c) (Q.1 j)) *
            (∑ p : CavIdx n N, (∏ q ∈ Finset.univ.erase p, cavSlotW π ((1 - t) * p_f) (Q.2 q)) *
              cavDerivVal π p_f (Q.2 p))) * Real.log (Z_val u y Q) =
          (∑ j : Fin N, ∑ Q : OuterCfg n N K,
            ((∏ k ∈ Finset.univ.erase j, optClauseWeight n (t * p_c) (Q.1 k)) * clDerivVal n p_c (Q.1 j)) *
              (∏ p : CavIdx n N, cavSlotW π ((1 - t) * p_f) (Q.2 p)) * Real.log (Z_val u y Q)) +
          (∑ p : CavIdx n N, ∑ Q : OuterCfg n N K,
            (∏ j : Fin N, optClauseWeight n (t * p_c) (Q.1 j)) *
              ((∏ q ∈ Finset.univ.erase p, cavSlotW π ((1 - t) * p_f) (Q.2 q)) * cavDerivVal π p_f (Q.2 p)) *
              Real.log (Z_val u y Q)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        · simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm
      rw [hdist]
      simp_rw [(clSlot_deriv_eq hn hy hu0 hu1 p_c p_f t), (cavSlot_deriv_eq hy hu0 hu1 hπ1 p_c p_f t), ← Finset.mul_sum]
      ring
    have hcl_tot : p_c * ∑ j₀ : Fin N, ∑ Q : OuterCfg n N K,
        outerWeight π p_c p_f t Q * deltaCl u y (Function.update Q.1 j₀ none, Q.2) ≤
        ((N : ℝ) * p_c) * (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCl u y Q) +
          (N : ℝ) * p_c * (2 * y * p_c) := by
      have h1 : ∀ j₀ : Fin N,
          ∑ Q : OuterCfg n N K,
            outerWeight π p_c p_f t Q * deltaCl u y (Function.update Q.1 j₀ none, Q.2) ≤
          (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCl u y Q) + 2 * y * p_c := by
        intro j₀
        have hc := (clSlot_coup_le hn hy hu0 hu1 hπ0 hπ1 hpc0 ht0 ht1 htp_c0 htp_c1 htp_f0 htp_f1) j₀
        simp_rw [mul_sub, Finset.sum_sub_distrib] at hc
        linarith
      calc p_c * ∑ j₀ : Fin N, ∑ Q : OuterCfg n N K,
            outerWeight π p_c p_f t Q * deltaCl u y (Function.update Q.1 j₀ none, Q.2)
          ≤ p_c * ∑ _j₀ : Fin N,
              ((∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCl u y Q) + 2 * y * p_c) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₀ _ => h1 j₀) hpc0
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcav_tot : -p_f * ∑ p₀ : CavIdx n N, ∑ Q : OuterCfg n N K,
        outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1 ≤
        -((N : ℝ) * p_f) * (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
          (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s)) +
        (2 * (n : ℝ) * (N : ℝ)) * p_f * (2 * y * p_f) := by
      have h1 : ∀ p₀ : CavIdx n N,
          -(∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
              deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1) ≤
          -(∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCav u π y Q p₀.1 p₀.2.1) + 2 * y * p_f := by
        intro p₀
        have hc := (cavSlot_coup_le hn hy hu0 hu1 hπ0 hπ1 hpf0 ht0 ht1 htp_c0 htp_c1 htp_f0 htp_f1) p₀
        simp_rw [mul_sub, Finset.sum_sub_distrib] at hc
        linarith
      have hsum_cav : ∑ p₀ : CavIdx n N, ∑ Q : OuterCfg n N K,
          outerWeight π p_c p_f t Q * deltaCav u π y Q p₀.1 p₀.2.1 =
          (N : ℝ) * ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
            (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [← Finset.mul_sum]
        have hidx : ∑ p₀ : CavIdx n N, deltaCav u π y Q p₀.1 p₀.2.1 =
            (N : ℝ) * ∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s := by
          unfold CavIdx
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
        rw [hidx]; ring
      have hcard_cav : (Fintype.card (CavIdx n N) : ℝ) = 2 * (n : ℝ) * (N : ℝ) := by
        unfold CavIdx
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Fintype.card_fin]
        push_cast; ring
      have hneg : -p_f * ∑ p₀ : CavIdx n N, ∑ Q : OuterCfg n N K,
          outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1 =
          p_f * ∑ p₀ : CavIdx n N, -(∑ Q : OuterCfg n N K,
            outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1) := by
        rw [Finset.sum_neg_distrib]; ring
      rw [hneg]
      calc p_f * ∑ p₀ : CavIdx n N, -(∑ Q : OuterCfg n N K,
            outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1)
          ≤ p_f * ∑ p₀ : CavIdx n N,
              (-(∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCav u π y Q p₀.1 p₀.2.1) +
                2 * y * p_f) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₀ _ => h1 p₀) hpf0
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, hcard_cav, hsum_cav]
            ring
    have hmain_avg :
        ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
          (α * deltaCl u y Q - (3 * α / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s) +
            2 * α * clauseLogTerm u π y) ≤ errTay := by
      calc _ ≤ ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * errTay :=
            Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ((pointwise_1rsb_bound hn hα hy hu0 hu1 hπ0 hπ1 R) Q) (how_nn Q)
        _ = errTay := by rw [← Finset.sum_mul, sum_outerWeight hn hπ1, one_mul]
    have hmain_expand :
        ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
          (α * deltaCl u y Q - (3 * α / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s) +
            2 * α * clauseLogTerm u π y) =
        α * (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCl u y Q) -
        (3 * α / (2 * (n : ℝ))) * (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
          (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s)) +
        2 * α * clauseLogTerm u π y := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ => by ring
      · rw [← Finset.sum_mul, sum_outerWeight hn hπ1, one_mul]
    rw [hmain_expand] at hmain_avg
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have halg_c : (1 / (n : ℝ)) * ((N : ℝ) * p_c) = α := by
      dsimp only [p_c]; field_simp [hn_ne, hN_ne]
    have halg_f : (1 / (n : ℝ)) * ((N : ℝ) * p_f) = 3 * α / (2 * (n : ℝ)) := by
      dsimp only [p_f]; field_simp [hn_ne, hN_ne]
    have halg_err : (1 / (n : ℝ)) * ((N : ℝ) * p_c * (2 * y * p_c)) +
        (1 / (n : ℝ)) * ((2 * (n : ℝ) * (N : ℝ)) * p_f * (2 * y * p_f)) = errCoup := by
      dsimp only [p_c, p_f, errCoup]
      field_simp [hn_ne, hN_ne]
      ring
    rw [hPsi'_eq]
    have h1 := mul_le_mul_of_nonneg_left hcl_tot (by positivity : 0 ≤ 1 / (n : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hcav_tot (by positivity : 0 ≤ 1 / (n : ℝ))
    have hneg_rew : (1 / (n : ℝ)) * (-p_f * ∑ p₀ : CavIdx n N, ∑ Q : OuterCfg n N K,
        outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1) =
        -((1 / (n : ℝ)) * (p_f * ∑ p₀ : CavIdx n N, ∑ Q : OuterCfg n N K,
          outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1)) := by ring
    rw [hneg_rew] at h2
    have h1' : (1 / (n : ℝ)) * (p_c * ∑ j₀ : Fin N, ∑ Q : OuterCfg n N K,
        outerWeight π p_c p_f t Q * deltaCl u y (Function.update Q.1 j₀ none, Q.2)) ≤
        α * (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCl u y Q) +
          (1 / (n : ℝ)) * ((N : ℝ) * p_c * (2 * y * p_c)) := by
      have h1a : (1 / (n : ℝ)) * ((N : ℝ) * p_c * ∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCl u y Q) =
          α * (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q * deltaCl u y Q) := by
        rw [← mul_assoc, halg_c]
      rw [mul_add, h1a] at h1; exact h1
    have h2' : -((1 / (n : ℝ)) * (p_f * ∑ p₀ : CavIdx n N, ∑ Q : OuterCfg n N K,
        outerWeight π p_c p_f t Q * deltaCav u π y (Q.1, Function.update Q.2 p₀ none) p₀.1 p₀.2.1)) ≤
        -(3 * α / (2 * (n : ℝ))) * (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
          (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s)) +
          (1 / (n : ℝ)) * ((2 * (n : ℝ) * (N : ℝ)) * p_f * (2 * y * p_f)) := by
      have : (1 / (n : ℝ)) * (-((N : ℝ) * p_f) *
          (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
            (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s))) =
          -(3 * α / (2 * (n : ℝ))) *
          (∑ Q : OuterCfg n N K, outerWeight π p_c p_f t Q *
            (∑ i : Fin n, ∑ s : Bool, deltaCav u π y Q i s)) := by
        rw [← halg_f]; ring
      rw [mul_add, this] at h2; exact h2
    linarith
  let F : ℝ → ℝ := fun t =>
    Psi (n := n) (N := N) (K := K) u π α y t +
      (2 * α * clauseLogTerm u π y - errCoup - errTay) * t
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (PsiDeriv (n := n) (N := N) u π p_c p_f y t + (2 * α * clauseLogTerm u π y - errCoup - errTay)) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => (2 * α * clauseLogTerm u π y - errCoup - errTay) * x)
        (2 * α * clauseLogTerm u π y - errCoup - errTay) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * α * clauseLogTerm u π y - errCoup - errTay)
    exact (hasDerivAt_Psi (n := n) (N := N) u π α y t).add hlin
  have hanti : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt).continuousOn
    · exact fun t _ => (hF_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF_deriv t).deriv]
      linarith [hPsi'_le t (interior_subset ht)]
  have hle := hanti (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1)
  simp only [F, mul_one, mul_zero, add_zero] at hle
  linarith

end Constant52a
