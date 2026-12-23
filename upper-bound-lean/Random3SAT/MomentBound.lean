module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Random3SAT.Interpolation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace Constant52a


public def muVal {K : ℕ} (u π : Fin K → ℝ) (j : ℕ) : ℝ :=
  ∑ a : Fin K, ∑ b : Fin K, π a * π b * (1 - u a * u b) ^ j

public theorem muVal_def {K : ℕ} (u π : Fin K → ℝ) (j : ℕ) :
    muVal u π j = ∑ a : Fin K, ∑ b : Fin K, π a * π b * (1 - u a * u b) ^ j := by rfl

public noncomputable def momentVal {K : ℕ} (u π : Fin K → ℝ) (α : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * Real.exp (-(3 * α / 2) * (1 - muVal u π j))

public theorem momentVal_def {K : ℕ} (u π : Fin K → ℝ) (α : ℝ) (m : ℕ) :
    momentVal u π α m = ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * Real.exp (-(3 * α / 2) * (1 - muVal u π j)) := by rfl

public noncomputable def phiBound {K : ℕ} (u π : Fin K → ℝ) (α y : ℝ) (M : ℕ) : ℝ :=
  -(∑ m ∈ Finset.range M,
      ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (momentVal u π α (m + 1)) ^ 2) -
    2 * α * clauseLogTerm u π y

public theorem phiBound_def {K : ℕ} (u π : Fin K → ℝ) (α y : ℝ) (M : ℕ) :
    phiBound u π α y M =
      -(∑ m ∈ Finset.range M,
          ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (momentVal u π α (m + 1)) ^ 2) -
        2 * α * clauseLogTerm u π y := by rfl

public noncomputable def diffTable {K : ℕ} (u π : Fin K → ℝ) (α : ℝ) (m j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * Real.exp (-(3 * α / 2) * (1 - muVal u π (j + r)))

public theorem diffTable_zero {K : ℕ} (u π : Fin K → ℝ) (α : ℝ) (j : ℕ) :
    diffTable u π α 0 j = Real.exp (-(3 * α / 2) * (1 - muVal u π j)) := by
  simp [diffTable]

public theorem diffTable_col_zero {K : ℕ} (u π : Fin K → ℝ) (α : ℝ) (m : ℕ) :
    diffTable u π α m 0 = momentVal u π α m := by
  simp [diffTable, momentVal]

public theorem diffTable_succ {K : ℕ} (u π : Fin K → ℝ) (α : ℝ) (m j : ℕ) :
    diffTable u π α (m + 1) j = diffTable u π α m j - diffTable u π α m (j + 1) := by
  unfold diffTable
  set f : ℕ → ℝ := fun k => Real.exp (-(3 * α / 2) * (1 - muVal u π k))
  have h1 : ∑ r ∈ Finset.range (m + 2), (-1 : ℝ) ^ r * (Nat.choose (m + 1) r : ℝ) * f (j + r) =
      f j + ∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (r + 1) * (Nat.choose (m + 1) (r + 1) : ℝ) * f (j + (r + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have h2 : ∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (r + 1) * (Nat.choose (m + 1) (r + 1) : ℝ) * f (j + (r + 1)) =
      (∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (r + 1) * (Nat.choose m r : ℝ) * f (j + 1 + r)) +
      (∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (r + 1) * (Nat.choose m (r + 1) : ℝ) * f (j + (r + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, show j + (r + 1) = j + 1 + r by omega]
    ring
  have h3 : f j + ∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (r + 1) * (Nat.choose m (r + 1) : ℝ) * f (j + (r + 1)) =
      ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * f (j + r) := by
    have hlast : (Nat.choose m (m + 1) : ℝ) = 0 := by simp
    rw [Finset.sum_range_succ, hlast, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have h4 : ∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (r + 1) * (Nat.choose m r : ℝ) * f (j + 1 + r) =
      -∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * f (j + 1 + r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_succ]; ring
  change ∑ r ∈ Finset.range (m + 2), (-1 : ℝ) ^ r * (Nat.choose (m + 1) r : ℝ) * f (j + r) =
    (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * f (j + r)) -
    (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * f (j + 1 + r))
  linarith

private theorem mul_le_one_of_bounds' {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_left hb1 ha0).trans (by linarith)

private theorem prod_le_one_of_bounds {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_le_one_of_bounds' (h0 a (Finset.mem_insert_self a t))
      (h1 a (Finset.mem_insert_self a t))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))


private def piProd {N K : ℕ} (u : Fin K → ℝ) (q : Fin N → Option (Fin K × Fin K)) : ℝ :=
  ∏ j : Fin N, (1 - cavProb u (q j))

private def oneInnerW {N K : ℕ} (u : Fin K → ℝ) (q : Fin N → Option (Fin K × Fin K))
    (ξ : Fin N → Bool) : ℝ :=
  ∏ j : Fin N, if ξ j = true then cavProb u (q j) else 1 - cavProb u (q j)

private def oneCount {N : ℕ} (ξ : Fin N → Bool) : ℕ :=
  ∑ j : Fin N, if ξ j = true then 1 else 0

private noncomputable def Z_one {N K : ℕ} (u : Fin K → ℝ) (y : ℝ)
    (qP qM : Fin N → Option (Fin K × Fin K)) : ℝ :=
  ∑ xiP : Fin N → Bool, ∑ xiM : Fin N → Bool,
    oneInnerW u qP xiP * oneInnerW u qM xiM *
      Real.exp (-y * (min (oneCount xiP) (oneCount xiM) : ℝ))

private theorem cavProb_bounds {K : ℕ} {u : Fin K → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1) (o : Option (Fin K × Fin K)) :
    0 ≤ cavProb u o ∧ cavProb u o ≤ 1 := by
  cases o with
  | none => simp [cavProb_none]
  | some ab =>
    rw [cavProb_some]
    exact ⟨mul_nonneg (hu0 ab.1) (hu0 ab.2),
      mul_le_one_of_bounds' (hu0 ab.1) (hu1 ab.1) (hu0 ab.2) (hu1 ab.2)⟩

private theorem oneInnerW_nonneg {N K : ℕ} {u : Fin K → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (q : Fin N → Option (Fin K × Fin K)) (ξ : Fin N → Bool) :
    0 ≤ oneInnerW u q ξ := by
  refine Finset.prod_nonneg fun j _ => ?_
  have h := cavProb_bounds hu0 hu1 (q j)
  split_ifs <;> linarith

private theorem sum_oneInnerW {N K : ℕ} (u : Fin K → ℝ) (q : Fin N → Option (Fin K × Fin K)) :
    ∑ ξ : Fin N → Bool, oneInnerW u q ξ = 1 := by
  unfold oneInnerW
  rw [← Fintype.prod_sum (fun (j : Fin N) (b : Bool) =>
    if b = true then cavProb u (q j) else 1 - cavProb u (q j))]
  refine Finset.prod_eq_one fun _ _ => by simp

private theorem Z_one_pos {N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (qP qM : Fin N → Option (Fin K × Fin K)) :
    0 < Z_one u y qP qM := by
  have hex : ∀ q : Fin N → Option (Fin K × Fin K), ∃ ξ : Fin N → Bool, 0 < oneInnerW u q ξ := by
    intro q
    by_contra h
    push Not at h
    have h0 : ∑ ξ : Fin N → Bool, oneInnerW u q ξ ≤ 0 := Finset.sum_nonpos fun ξ _ => h ξ
    linarith [sum_oneInnerW u q]
  rcases hex qP with ⟨ξ₁, hξ₁⟩
  rcases hex qM with ⟨ξ₂, hξ₂⟩
  have hterm : 0 < oneInnerW u qP ξ₁ * oneInnerW u qM ξ₂ *
      Real.exp (-y * (min (oneCount ξ₁) (oneCount ξ₂) : ℝ)) :=
    mul_pos (mul_pos hξ₁ hξ₂) (Real.exp_pos _)
  have hle1 : oneInnerW u qP ξ₁ * oneInnerW u qM ξ₂ *
      Real.exp (-y * (min (oneCount ξ₁) (oneCount ξ₂) : ℝ)) ≤
      ∑ xiM : Fin N → Bool, oneInnerW u qP ξ₁ * oneInnerW u qM xiM *
        Real.exp (-y * (min (oneCount ξ₁) (oneCount xiM) : ℝ)) :=
    Finset.single_le_sum
      (f := fun xiM => oneInnerW u qP ξ₁ * oneInnerW u qM xiM *
        Real.exp (-y * (min (oneCount ξ₁) (oneCount xiM) : ℝ)))
      (fun xiM _ => mul_nonneg (mul_nonneg (oneInnerW_nonneg hu0 hu1 qP ξ₁)
        (oneInnerW_nonneg hu0 hu1 qM xiM)) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ ξ₂)
  have hle2 : ∑ xiM : Fin N → Bool, oneInnerW u qP ξ₁ * oneInnerW u qM xiM *
      Real.exp (-y * (min (oneCount ξ₁) (oneCount xiM) : ℝ)) ≤ Z_one u y qP qM :=
    Finset.single_le_sum
      (f := fun xiP => ∑ xiM : Fin N → Bool, oneInnerW u qP xiP * oneInnerW u qM xiM *
        Real.exp (-y * (min (oneCount xiP) (oneCount xiM) : ℝ)))
      (fun xiP _ => Finset.sum_nonneg fun xiM _ =>
        mul_nonneg (mul_nonneg (oneInnerW_nonneg hu0 hu1 qP xiP)
          (oneInnerW_nonneg hu0 hu1 qM xiM)) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ ξ₁)
  linarith

private theorem Z_one_le_one_sub {N K : ℕ} {u : Fin K → ℝ} {y : ℝ}
    (hy : 0 < y) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (qP qM : Fin N → Option (Fin K × Fin K)) :
    Z_one u y qP qM ≤ 1 - (1 - Real.exp (-y)) * (1 - piProd u qP) * (1 - piProd u qM) := by
  have hpt : ∀ a b : ℕ, Real.exp (-y * (min a b : ℝ)) ≤
      1 - (1 - Real.exp (-y)) * (if a = 0 then (0 : ℝ) else 1) * (if b = 0 then (0 : ℝ) else 1) := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp only [ha, hb, ↓reduceIte, mul_one, sub_sub_cancel]
        have hmin : (1 : ℝ) ≤ (min a b : ℝ) := by exact_mod_cast (show 1 ≤ min a b by omega)
        exact Real.exp_le_exp.mpr (by nlinarith)
  have hnz : ∀ q : Fin N → Option (Fin K × Fin K),
      ∑ ξ : Fin N → Bool, oneInnerW u q ξ * (if oneCount ξ = 0 then (0 : ℝ) else 1) =
        1 - piProd u q := by
    intro q
    have hiff : ∀ ξ : Fin N → Bool, oneCount ξ = 0 ↔ ξ = fun _ => false := by
      intro ξ
      unfold oneCount
      rw [Finset.sum_eq_zero_iff]
      constructor
      · intro h; funext j
        have hj := h j (Finset.mem_univ j)
        cases hξ : ξ j <;> simp_all
      · intro h j _; simp [h]
    have hsum1 : ∑ ξ : Fin N → Bool, oneInnerW u q ξ * (if oneCount ξ = 0 then (1 : ℝ) else 0) =
        piProd u q := by
      rw [Finset.sum_eq_single (fun _ : Fin N => false)]
      · have h0 : oneCount (fun _ : Fin N => false) = 0 := by simp [oneCount]
        simp [h0, oneInnerW, piProd]
      · intro ξ _ hne
        have hnz' : oneCount ξ ≠ 0 := fun h => hne ((hiff ξ).mp h)
        simp [hnz']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcompl : ∀ ξ : Fin N → Bool,
        oneInnerW u q ξ * (if oneCount ξ = 0 then (0 : ℝ) else 1) =
          oneInnerW u q ξ - oneInnerW u q ξ * (if oneCount ξ = 0 then (1 : ℝ) else 0) := by
      intro ξ; split_ifs <;> ring
    simp_rw [hcompl, Finset.sum_sub_distrib, sum_oneInnerW, hsum1]
  unfold Z_one
  calc ∑ xiP : Fin N → Bool, ∑ xiM : Fin N → Bool,
        oneInnerW u qP xiP * oneInnerW u qM xiM *
          Real.exp (-y * (min (oneCount xiP) (oneCount xiM) : ℝ))
      ≤ ∑ xiP : Fin N → Bool, ∑ xiM : Fin N → Bool,
        oneInnerW u qP xiP * oneInnerW u qM xiM *
          (1 - (1 - Real.exp (-y)) * (if oneCount xiP = 0 then (0 : ℝ) else 1) *
            (if oneCount xiM = 0 then (0 : ℝ) else 1)) := by
        refine Finset.sum_le_sum fun xiP _ => Finset.sum_le_sum fun xiM _ =>
          mul_le_mul_of_nonneg_left (hpt _ _)
            (mul_nonneg (oneInnerW_nonneg hu0 hu1 qP xiP) (oneInnerW_nonneg hu0 hu1 qM xiM))
    _ = 1 - (1 - Real.exp (-y)) * (1 - piProd u qP) * (1 - piProd u qM) := by
        have hrew : ∀ xiP xiM : Fin N → Bool,
            oneInnerW u qP xiP * oneInnerW u qM xiM *
              (1 - (1 - Real.exp (-y)) * (if oneCount xiP = 0 then (0 : ℝ) else 1) *
                (if oneCount xiM = 0 then (0 : ℝ) else 1)) =
            oneInnerW u qP xiP * oneInnerW u qM xiM -
              (1 - Real.exp (-y)) *
                ((oneInnerW u qP xiP * (if oneCount xiP = 0 then (0 : ℝ) else 1)) *
                 (oneInnerW u qM xiM * (if oneCount xiM = 0 then (0 : ℝ) else 1))) := fun _ _ => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_oneInnerW, hnz]
        ring

private theorem Psi_at_zero_eq_single_var {n N K : ℕ} {u π : Fin K → ℝ} {α y : ℝ}
    (hn : 0 < n) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ1 : ∑ a : Fin K, π a = 1) :
    let p_f := 3 * α / (2 * (N : ℝ))
    Psi (n := n) (N := N) (K := K) u π α y 0 =
      ∑ qP : Fin N → Option (Fin K × Fin K), ∑ qM : Fin N → Option (Fin K × Fin K),
        (∏ j : Fin N, cavSlotW π p_f (qP j)) * (∏ j : Fin N, cavSlotW π p_f (qM j)) *
          Real.log (Z_one u y qP qM) := by
  intro p_f
  have hsum_cav : ∑ o : Option (Fin K × Fin K), cavSlotW π p_f o = 1 := by
    rw [Fintype.sum_option]
    simp only [cavSlotW_none, cavSlotW_some, ← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [hπ1, mul_one, hπ1]
    ring
  have hQ1 : Psi (n := n) (N := N) (K := K) u π α y 0 =
      (1 / (n : ℝ)) * ∑ Q₂ : CavIdx n N → Option (Fin K × Fin K),
        (∏ p : CavIdx n N, cavSlotW π p_f (Q₂ p)) *
          Real.log (Z_val u y (fun _ => none, Q₂)) := by
    rw [Psi_def]
    congr 1
    simp_rw [outerWeight_def]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin N => (none : Option (RepClause n)))]
    · refine Finset.sum_congr rfl fun Q₂ _ => ?_
      have h1 : ∏ j : Fin N, optClauseWeight n (0 * (α * (n : ℝ) / (N : ℝ))) none = 1 :=
        Finset.prod_eq_one fun _ _ => by rw [optClauseWeight_none]; ring
      simp only [h1, one_mul, sub_zero, p_f]
    · intro Q₁ _ hne
      have hex : ∃ j, Q₁ j ≠ none := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨j, hj⟩
      have h0 : ∏ k : Fin N, optClauseWeight n 0 (Q₁ k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        cases hQj : Q₁ j with
        | none => exact absurd hQj hj
        | some c => rw [optClauseWeight_some]; simp
      simp only [zero_mul, h0, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hQ1]
  let splitCav : (CavIdx n N → Option (Fin K × Fin K)) ≃
      (Fin n → (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K))) :=
    { toFun := fun Q₂ i => (fun j => Q₂ (i, true, j), fun j => Q₂ (i, false, j))
      invFun := fun f p => if p.2.1 = true then (f p.1).1 p.2.2 else (f p.1).2 p.2.2
      left_inv := fun Q₂ => by
        funext ⟨i, s, j⟩; cases s <;> simp
      right_inv := fun f => by
        funext i; ext j <;> simp }
  let splitInner : InnerCfg n N ≃ (Fin n → (Fin N → Bool) × (Fin N → Bool)) :=
    { toFun := fun ξ i => (fun j => ξ (i, true, j), fun j => ξ (i, false, j))
      invFun := fun g p => if p.2.1 = true then (g p.1).1 p.2.2 else (g p.1).2 p.2.2
      left_inv := fun ξ => by
        funext ⟨i, s, j⟩; cases s <;> simp
      right_inv := fun g => by
        funext i; ext j <;> simp }
  have hZ_factor : ∀ f : Fin n → (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
      Z_val u y (fun _ => none, splitCav.symm f) =
        ∏ i : Fin n, Z_one u y (f i).1 (f i).2 := by
    intro f
    rw [Z_val_def]
    rw [← Equiv.sum_comp splitInner.symm]
    have hterm : ∀ g : Fin n → (Fin N → Bool) × (Fin N → Bool),
        innerWeight u (fun _ => none, splitCav.symm f) (splitInner.symm g) *
          Real.exp (-y * (minFullEnergy (fun _ => none, splitCav.symm f) (splitInner.symm g) : ℝ)) =
        ∏ i : Fin n, (oneInnerW u (f i).1 (g i).1 * oneInnerW u (f i).2 (g i).2 *
          Real.exp (-y * (min (oneCount (g i).1) (oneCount (g i).2) : ℝ))) := by
      intro g
      have hmin : minFullEnergy (fun _ => none, splitCav.symm f) (splitInner.symm g) =
          ∑ i : Fin n, min (oneCount (g i).1) (oneCount (g i).2) := by
        have hE : ∀ σ : Fin n → Bool,
            fullEnergy (fun _ => none, splitCav.symm f) (splitInner.symm g) σ =
              ∑ i : Fin n, if σ i = true then oneCount (g i).1 else oneCount (g i).2 := by
          intro σ
          rw [fullEnergy_def, optFormulaViol_def]
          simp only [Finset.sum_const_zero, zero_add]
          unfold CavIdx
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          cases hσ : σ i <;> simp [splitInner, oneCount, hσ]
        apply le_antisymm
        · let σstar : Fin n → Bool := fun i => decide (oneCount (g i).1 ≤ oneCount (g i).2)
          rw [minFullEnergy_def]
          have hle := Finset.inf'_le (f := fullEnergy (fun _ => none, splitCav.symm f) (splitInner.symm g))
            (Finset.mem_univ σstar)
          refine le_trans hle (le_of_eq ?_)
          rw [hE σstar]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [σstar, decide_eq_true_eq]
          split_ifs with h
          · exact (Nat.min_eq_left h).symm
          · exact (Nat.min_eq_right (le_of_not_ge h)).symm
        · rw [minFullEnergy_def]
          refine Finset.le_inf' _ _ fun σ _ => ?_
          rw [hE σ]
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact Nat.min_le_left _ _
          · exact Nat.min_le_right _ _
      have hw : innerWeight u (fun _ => none, splitCav.symm f) (splitInner.symm g) =
          ∏ i : Fin n, (oneInnerW u (f i).1 (g i).1 * oneInnerW u (f i).2 (g i).2) := by
        rw [innerWeight_def]
        unfold CavIdx
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.prod_prod_type, Fintype.prod_bool]
        simp [splitInner, splitCav, oneInnerW]
      rw [hw, hmin, Nat.cast_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [Nat.cast_min]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (i : Fin n) (p : (Fin N → Bool) × (Fin N → Bool)) =>
      oneInnerW u (f i).1 p.1 * oneInnerW u (f i).2 p.2 *
        Real.exp (-y * (min (oneCount p.1) (oneCount p.2) : ℝ)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]; rfl
  rw [← Equiv.sum_comp splitCav.symm]
  have hwt_factor : ∀ f : Fin n → (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
      ∏ p : CavIdx n N, cavSlotW π p_f (splitCav.symm f p) =
        ∏ i : Fin n, ((∏ j : Fin N, cavSlotW π p_f ((f i).1 j)) *
          (∏ j : Fin N, cavSlotW π p_f ((f i).2 j))) := by
    intro f
    unfold CavIdx
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    simp [splitCav]
  have hlog_factor : ∀ f : Fin n → (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
      Real.log (Z_val u y (fun _ => none, splitCav.symm f)) =
        ∑ i : Fin n, Real.log (Z_one u y (f i).1 (f i).2) := by
    intro f
    rw [hZ_factor f, Real.log_prod]
    intro i _
    exact ne_of_gt (Z_one_pos hu0 hu1 (f i).1 (f i).2)
  simp_rw [hwt_factor, hlog_factor, Finset.mul_sum]
  rw [Finset.sum_comm]
  let pairW : ((Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K))) → ℝ :=
    fun pq => (∏ j : Fin N, cavSlotW π p_f (pq.1 j)) * (∏ j : Fin N, cavSlotW π p_f (pq.2 j))
  have hsum_pairW : ∑ pq : (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
      pairW pq = 1 := by
    unfold pairW
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : ∑ q : Fin N → Option (Fin K × Fin K), ∏ j : Fin N, cavSlotW π p_f (q j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin N) (o : Option (Fin K × Fin K)) => cavSlotW π p_f o)]
      exact Finset.prod_eq_one fun _ _ => hsum_cav
    simp only [h1, mul_one]
  have hcoord : ∀ i₀ : Fin n,
      ∑ f : Fin n → (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
        (∏ i : Fin n, pairW (f i)) * Real.log (Z_one u y (f i₀).1 (f i₀).2) =
      ∑ pq : (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
        pairW pq * Real.log (Z_one u y pq.1 pq.2) := by
    intro i₀
    have hprod : ∀ f : Fin n → (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
        (∏ i : Fin n, pairW (f i)) * Real.log (Z_one u y (f i₀).1 (f i₀).2) =
        ∏ i : Fin n, if i = i₀ then pairW (f i) * Real.log (Z_one u y (f i).1 (f i).2)
          else pairW (f i) := by
      intro f
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      have hr : ∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then pairW (f i) * Real.log (Z_one u y (f i).1 (f i).2) else pairW (f i)) =
          ∏ i ∈ Finset.univ.erase i₀, pairW (f i) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hr]; ring
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : Fin n)
      (pq : (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K))) =>
      if i = i₀ then pairW pq * Real.log (Z_one u y pq.1 pq.2) else pairW pq)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hr : ∏ i ∈ Finset.univ.erase i₀,
        ∑ pq : (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
          (if i = i₀ then pairW pq * Real.log (Z_one u y pq.1 pq.2) else pairW pq) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi, hsum_pairW]
    rw [hr, mul_one]; simp
  have hsum_coord :
      (∑ i : Fin n, ∑ f : Fin n → (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
        (∏ k : Fin n, (∏ j : Fin N, cavSlotW π p_f ((f k).1 j)) *
          (∏ j : Fin N, cavSlotW π p_f ((f k).2 j))) * Real.log (Z_one u y (f i).1 (f i).2)) =
      ∑ _i : Fin n, ∑ pq : (Fin N → Option (Fin K × Fin K)) × (Fin N → Option (Fin K × Fin K)),
        pairW pq * Real.log (Z_one u y pq.1 pq.2) :=
    Finset.sum_congr rfl fun i _ => hcoord i
  simp_rw [← Finset.mul_sum]
  rw [hsum_coord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hn_ne, one_mul, Fintype.sum_prod_type]

private theorem expected_one_sub_pi_pow {N K : ℕ} {u π : Fin K → ℝ} {p_f : ℝ}
    (_hπ1 : ∑ a : Fin K, π a = 1) (m : ℕ) :
    ∑ q : Fin N → Option (Fin K × Fin K),
      (∏ j : Fin N, cavSlotW π p_f (q j)) * (1 - piProd u q) ^ m =
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N := by
  have hbinom : ∀ q : Fin N → Option (Fin K × Fin K),
      (1 - piProd u q) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (piProd u q) ^ j := by
    intro q
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    ring
  simp_rw [hbinom, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpull : ∑ q : Fin N → Option (Fin K × Fin K),
      (∏ r : Fin N, cavSlotW π p_f (q r)) * ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (piProd u q) ^ j) =
      (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) *
        ∑ q : Fin N → Option (Fin K × Fin K), (∏ r : Fin N, cavSlotW π p_f (q r)) * (piProd u q) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hpull]
  congr 1
  have hprod : ∀ q : Fin N → Option (Fin K × Fin K),
      (∏ r : Fin N, cavSlotW π p_f (q r)) * (piProd u q) ^ j =
        ∏ r : Fin N, cavSlotW π p_f (q r) * (1 - cavProb u (q r)) ^ j := by
    intro q
    unfold piProd
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (o : Option (Fin K × Fin K)) =>
    cavSlotW π p_f o * (1 - cavProb u o) ^ j)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_option]
  simp only [cavSlotW_none, cavSlotW_some, cavProb_none, cavProb_some, sub_zero, one_pow, mul_one,
    Fintype.sum_prod_type]
  have hmu : ∑ a : Fin K, ∑ b : Fin K, p_f * (π a * π b) * (1 - u a * u b) ^ j =
      p_f * muVal u π j := by
    unfold muVal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hmu]; ring

public theorem Psi_at_zero_le_finite_moments {n N K : ℕ} {u π : Fin K → ℝ} {α y : ℝ}
    (hn : 0 < n) (hy : 0 < y) (hpf0 : 0 ≤ 3 * α / (2 * (N : ℝ))) (hpf1 : 3 * α / (2 * (N : ℝ)) ≤ 1)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1) (M : ℕ) :
    let p_f := 3 * α / (2 * (N : ℝ))
    Psi (n := n) (N := N) (K := K) u π α y 0 ≤
      -∑ m ∈ Finset.range M,
        ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          (∑ j ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N) ^ 2 := by
  intro p_f
  rw [Psi_at_zero_eq_single_var hn hu0 hu1 hπ1]
  have hcw_nn : ∀ o : Option (Fin K × Fin K), 0 ≤ cavSlotW π p_f o := by
    intro o; cases o with
    | none => rw [cavSlotW_none]; linarith
    | some ab => rw [cavSlotW_some]; exact mul_nonneg hpf0 (mul_nonneg (hπ0 ab.1) (hπ0 ab.2))
  have hlam0 : 0 ≤ 1 - Real.exp (-y) := by
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hlam1 : 1 - Real.exp (-y) < 1 := by linarith [Real.exp_pos (-y)]
  have hpi_bounds : ∀ q : Fin N → Option (Fin K × Fin K), 0 ≤ piProd u q ∧ piProd u q ≤ 1 := by
    intro q
    constructor
    · refine Finset.prod_nonneg fun j _ => by linarith [(cavProb_bounds hu0 hu1 (q j)).2]
    · unfold piProd
      exact prod_le_one_of_bounds _ _ (fun j _ => by linarith [(cavProb_bounds hu0 hu1 (q j)).2])
        (fun j _ => by linarith [(cavProb_bounds hu0 hu1 (q j)).1])
  calc ∑ qP : Fin N → Option (Fin K × Fin K), ∑ qM : Fin N → Option (Fin K × Fin K),
        (∏ j : Fin N, cavSlotW π p_f (qP j)) * (∏ j : Fin N, cavSlotW π p_f (qM j)) *
          Real.log (Z_one u y qP qM)
      ≤ ∑ qP : Fin N → Option (Fin K × Fin K), ∑ qM : Fin N → Option (Fin K × Fin K),
        (∏ j : Fin N, cavSlotW π p_f (qP j)) * (∏ j : Fin N, cavSlotW π p_f (qM j)) *
          (-∑ m ∈ Finset.range M,
            ((1 - Real.exp (-y)) * (1 - piProd u qP) * (1 - piProd u qM)) ^ (m + 1) /
              ((m + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun qP _ => Finset.sum_le_sum fun qM _ =>
          mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Finset.prod_nonneg fun j _ => hcw_nn _)
              (Finset.prod_nonneg fun j _ => hcw_nn _))
        have h1 := Real.log_le_log (Z_one_pos hu0 hu1 qP qM) (Z_one_le_one_sub hy hu0 hu1 qP qM)
        have hz0 : 0 ≤ (1 - Real.exp (-y)) * (1 - piProd u qP) * (1 - piProd u qM) :=
          mul_nonneg (mul_nonneg hlam0 (by linarith [(hpi_bounds qP).2]))
            (by linarith [(hpi_bounds qM).2])
        have hz1 : (1 - Real.exp (-y)) * (1 - piProd u qP) * (1 - piProd u qM) < 1 := by
          have hp : (1 - piProd u qP) * (1 - piProd u qM) ≤ 1 :=
            mul_le_one_of_bounds' (by linarith [(hpi_bounds qP).2]) (by linarith [(hpi_bounds qP).1])
              (by linarith [(hpi_bounds qM).2]) (by linarith [(hpi_bounds qM).1])
          rw [mul_assoc]; nlinarith
        exact h1.trans (log_one_sub_le_neg_taylor M hz0 hz1)
    _ = -∑ m ∈ Finset.range M,
        ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          (∑ q : Fin N → Option (Fin K × Fin K),
            (∏ j : Fin N, cavSlotW π p_f (q j)) * (1 - piProd u q) ^ (m + 1)) ^ 2 := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
        congr 1
        have hswap1 : ∀ qP qM : Fin N → Option (Fin K × Fin K),
            (∏ j : Fin N, cavSlotW π p_f (qP j)) * (∏ j : Fin N, cavSlotW π p_f (qM j)) *
              ∑ m ∈ Finset.range M,
                ((1 - Real.exp (-y)) * (1 - piProd u qP) * (1 - piProd u qM)) ^ (m + 1) /
                  ((m + 1 : ℕ) : ℝ) =
            ∑ m ∈ Finset.range M,
              ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
                (((∏ j : Fin N, cavSlotW π p_f (qP j)) * (1 - piProd u qP) ^ (m + 1)) *
                 ((∏ j : Fin N, cavSlotW π p_f (qM j)) * (1 - piProd u qM) ^ (m + 1))) := by
          intro qP qM
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_pow, mul_pow]; ring
        simp_rw [hswap1]
        have s1 : ∀ qP, ∑ qM : Fin N → Option (Fin K × Fin K), ∑ m ∈ Finset.range M,
            ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
              (((∏ j : Fin N, cavSlotW π p_f (qP j)) * (1 - piProd u qP) ^ (m + 1)) *
               ((∏ j : Fin N, cavSlotW π p_f (qM j)) * (1 - piProd u qM) ^ (m + 1))) =
            ∑ m ∈ Finset.range M, ∑ qM : Fin N → Option (Fin K × Fin K),
            ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
              (((∏ j : Fin N, cavSlotW π p_f (qP j)) * (1 - piProd u qP) ^ (m + 1)) *
               ((∏ j : Fin N, cavSlotW π p_f (qM j)) * (1 - piProd u qM) ^ (m + 1))) :=
          fun _ => Finset.sum_comm
        simp_rw [s1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ = -∑ m ∈ Finset.range M,
        ((1 - Real.exp (-y)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          (∑ j ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [expected_one_sub_pi_pow hπ1 (m + 1)]


private theorem one_sub_div_pow_bounds {c : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hN : 0 < N) (h2c : 2 * c ≤ (N : ℝ)) :
    Real.exp (-c) - c ^ 2 / (N : ℝ) ≤ (1 - c / (N : ℝ)) ^ N ∧
      (1 - c / (N : ℝ)) ^ N ≤ Real.exp (-c) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set x := c / (N : ℝ)
  have hx0 : 0 ≤ x := div_nonneg hc (le_of_lt hNpos)
  have hx12 : x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  constructor
  ·
    let h : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2)
    have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * (1 - 2 * t) * Real.exp (t + t ^ 2)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => s + s ^ 2) (1 + 2 * t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact (hasDerivAt_id t).fun_add hsq
      have h3 : HasDerivAt (fun s : ℝ => Real.exp (s + s ^ 2)) ((1 + 2 * t) * Real.exp (t + t ^ 2)) t := by
        simpa [mul_comm] using h2.exp
      refine (h1.fun_mul h3).congr_deriv ?_; ring
    have hmono : MonotoneOn h (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
      · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm := interior_subset ht
        rw [(hh_deriv t).deriv]
        exact mul_nonneg (mul_nonneg htm.1 (by linarith [htm.2])) (le_of_lt (Real.exp_pos _))
    have hge1 : 1 ≤ h x := by
      have := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx12⟩ hx0
      simpa [h] using this
    have hexp_le : Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
      have := mul_le_mul_of_nonneg_right hge1 (le_of_lt (Real.exp_pos (-(x + x ^ 2))))
      simp only [h, one_mul, mul_assoc, ← Real.exp_add] at this
      simpa using this
    have hpow_le : Real.exp (-c - c ^ 2 / (N : ℝ)) ≤ (1 - x) ^ N := by
      have h1 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_le N
      rw [← Real.exp_nat_mul] at h1
      have heq : (N : ℝ) * -(x + x ^ 2) = -c - c ^ 2 / (N : ℝ) := by
        simp only [x]; field_simp [ne_of_gt hNpos]; ring
      rwa [heq] at h1
    have hdiff : Real.exp (-c) - Real.exp (-c - c ^ 2 / (N : ℝ)) ≤ c ^ 2 / (N : ℝ) := by
      have hfac : Real.exp (-c) - Real.exp (-c - c ^ 2 / (N : ℝ)) =
          Real.exp (-c) * (1 - Real.exp (-(c ^ 2 / (N : ℝ)))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        rw [show -c + -(c ^ 2 / (N : ℝ)) = -c - c ^ 2 / (N : ℝ) by ring]
      have h1 : 1 - c ^ 2 / (N : ℝ) ≤ Real.exp (-(c ^ 2 / (N : ℝ))) := by
        linarith [Real.add_one_le_exp (-(c ^ 2 / (N : ℝ)))]
      have h2 : 1 - Real.exp (-(c ^ 2 / (N : ℝ))) ≤ c ^ 2 / (N : ℝ) := by linarith
      have h3 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : 0 ≤ 1 - Real.exp (-(c ^ 2 / (N : ℝ))) := by
        have : Real.exp (-(c ^ 2 / (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have : 0 ≤ c ^ 2 / (N : ℝ) := by positivity
          linarith)
        linarith
      rw [hfac]
      nlinarith [Real.exp_pos (-c)]
    linarith
  ·
    have hle : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - x) hle N
    rw [← Real.exp_nat_mul] at hpow
    have heq : (N : ℝ) * -x = -c := by simp only [x]; field_simp [ne_of_gt hNpos]
    rwa [heq] at hpow

public theorem diffTable_nonneg {K : ℕ} {u π : Fin K → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1) (m j : ℕ) :
    0 ≤ diffTable u π α m j := by
  have hmu_b : ∀ k : ℕ, 0 ≤ muVal u π k ∧ muVal u π k ≤ 1 := by
    intro k
    have hπsq : ∑ a : Fin K, ∑ b : Fin K, π a * π b = 1 := by
      simp_rw [← Finset.mul_sum, hπ1, mul_one, hπ1]
    constructor
    · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hπ0 a) (hπ0 b))
          (pow_nonneg (by linarith [mul_le_one_of_bounds' (hu0 a) (hu1 a) (hu0 b) (hu1 b)]) k)
    · calc muVal u π k
          ≤ ∑ a : Fin K, ∑ b : Fin K, π a * π b * 1 := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left
                (pow_le_one₀ (by linarith [mul_le_one_of_bounds' (hu0 a) (hu1 a) (hu0 b) (hu1 b)])
                  (by linarith [mul_nonneg (hu0 a) (hu0 b)]))
                (mul_nonneg (hπ0 a) (hπ0 b))
        _ = 1 := by simp [hπsq]
  by_contra hlt
  push Not at hlt
  set ε := -diffTable u π α m j
  have hε : 0 < ε := by simp only [ε]; linarith
  set C := (2 : ℝ) ^ m * (3 * α / 2) ^ 2
  set N : ℕ := max (Nat.ceil (3 * α) + 1) (Nat.ceil (C / ε) + 1)
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_3a : 3 * α ≤ (N : ℝ) := by
    have h1 : Nat.ceil (3 * α) + 1 ≤ N := le_max_left _ _
    have h2 : 3 * α ≤ (Nat.ceil (3 * α) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (3 * α) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
    linarith
  have hN_C : C / ε < (N : ℝ) := by
    have h1 : Nat.ceil (C / ε) + 1 ≤ N := le_max_right _ _
    have h2 : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  set p_f := 3 * α / (2 * (N : ℝ))
  have hpf0 : 0 ≤ p_f := by positivity
  have hpf1 : p_f ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * (N : ℝ))]; linarith
  have hcw_nn : ∀ o : Option (Fin K × Fin K), 0 ≤ cavSlotW π p_f o := by
    intro o; cases o with
    | none => rw [cavSlotW_none]; linarith
    | some ab => rw [cavSlotW_some]; exact mul_nonneg hpf0 (mul_nonneg (hπ0 ab.1) (hπ0 ab.2))
  have hpi_b : ∀ q : Fin N → Option (Fin K × Fin K), 0 ≤ piProd u q ∧ piProd u q ≤ 1 := by
    intro q
    unfold piProd
    exact ⟨Finset.prod_nonneg fun r _ => by linarith [(cavProb_bounds hu0 hu1 (q r)).2],
           prod_le_one_of_bounds _ _ (fun r _ => by linarith [(cavProb_bounds hu0 hu1 (q r)).2])
             (fun r _ => by linarith [(cavProb_bounds hu0 hu1 (q r)).1])⟩
  have hAN_nn : 0 ≤ ∑ q : Fin N → Option (Fin K × Fin K),
      (∏ r : Fin N, cavSlotW π p_f (q r)) * (piProd u q) ^ j * (1 - piProd u q) ^ m :=
    Finset.sum_nonneg fun q _ => mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun _ _ => hcw_nn _) (pow_nonneg (hpi_b q).1 j))
      (pow_nonneg (by linarith [(hpi_b q).2]) m)
  have hAN_eq : ∑ q : Fin N → Option (Fin K × Fin K),
      (∏ r : Fin N, cavSlotW π p_f (q r)) * (piProd u q) ^ j * (1 - piProd u q) ^ m =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * (1 - p_f * (1 - muVal u π (j + r))) ^ N := by
    have hbinom : ∀ q : Fin N → Option (Fin K × Fin K),
        (∏ r : Fin N, cavSlotW π p_f (q r)) * (piProd u q) ^ j * (1 - piProd u q) ^ m =
          ∑ r ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) *
              ((∏ i : Fin N, cavSlotW π p_f (q i)) * (piProd u q) ^ (j + r)) := by
      intro q
      rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]; ring
    simp_rw [hbinom]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hprod : ∀ q : Fin N → Option (Fin K × Fin K),
        (∏ i : Fin N, cavSlotW π p_f (q i)) * (piProd u q) ^ (j + r) =
          ∏ i : Fin N, cavSlotW π p_f (q i) * (1 - cavProb u (q i)) ^ (j + r) := by
      intro q; unfold piProd; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (o : Option (Fin K × Fin K)) =>
      cavSlotW π p_f o * (1 - cavProb u o) ^ (j + r))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.sum_option]
    simp only [cavSlotW_none, cavSlotW_some, cavProb_none, cavProb_some, sub_zero, one_pow,
      mul_one, Fintype.sum_prod_type]
    have hmu : ∑ a : Fin K, ∑ b : Fin K, p_f * (π a * π b) * (1 - u a * u b) ^ (j + r) =
        p_f * muVal u π (j + r) := by
      unfold muVal; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hmu]; ring
  rw [hAN_eq] at hAN_nn
  have hdiff : |(∑ r ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * (1 - p_f * (1 - muVal u π (j + r))) ^ N) -
      diffTable u π α m j| ≤ C / (N : ℝ) := by
    unfold diffTable
    rw [← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * (1 - p_f * (1 - muVal u π (j + r))) ^ N -
           (-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * Real.exp (-(3 * α / 2) * (1 - muVal u π (j + r))))|
        ≤ ∑ r ∈ Finset.range (m + 1),
          |(-1 : ℝ) ^ r * (Nat.choose m r : ℝ) *
            ((1 - p_f * (1 - muVal u π (j + r))) ^ N -
              Real.exp (-(3 * α / 2) * (1 - muVal u π (j + r))))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun r _ => by ring_nf
      _ ≤ ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * ((3 * α / 2) ^ 2 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          set c := (3 * α / 2) * (1 - muVal u π (j + r))
          have hc0 : 0 ≤ c := mul_nonneg (by positivity) (by linarith [(hmu_b (j + r)).2])
          have hc_le : c ≤ 3 * α / 2 := by
            have h1 : 1 - muVal u π (j + r) ≤ 1 := by linarith [(hmu_b (j + r)).1]
            simpa only [c, mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * α / 2)
          have hbd := one_sub_div_pow_bounds hc0 hN_pos (by linarith)
          have hrew : p_f * (1 - muVal u π (j + r)) = c / (N : ℝ) := by simp only [p_f, c]; ring
          rw [hrew, show -(3 * α / 2) * (1 - muVal u π (j + r)) = -c by simp only [c]; ring]
          have habs : |(1 - c / (N : ℝ)) ^ N - Real.exp (-c)| ≤ c ^ 2 / (N : ℝ) := by
            rw [abs_le]; constructor <;> linarith [hbd.1, hbd.2]
          exact habs.trans (div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hN_rpos))
      _ = C / (N : ℝ) := by
          rw [← Finset.sum_mul]
          have hch : (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ)) = (2 : ℝ) ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [hch]; simp only [C]; ring
  have hlt_eps : C / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_rpos]
    have := (div_lt_iff₀ hε).mp hN_C
    linarith
  have hle := (abs_le.mp hdiff).2
  linarith


public theorem unsat_of_phi_neg {K : ℕ} {u π : Fin K → ℝ} {α_cert α₀ y : ℝ} {M : ℕ}
    (hα_pos : 0 < α_cert) (hα_lt : α_cert < α₀) (hy : 0 < y)
    (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a : Fin K, π a = 1)
    (hphi : phiBound u π α_cert y M < 0) :
    Filter.Tendsto (fun n : ℕ => satProb n ⌊α₀ * (n : ℝ)⌋₊) Filter.atTop (nhds 0) := by
  set δ := -phiBound u π α_cert y M
  have hδ : 0 < δ := by simp only [δ]; linarith
  set lam_y := 1 - Real.exp (-y)
  have hlam0 : 0 ≤ lam_y := by
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hlam1 : lam_y < 1 := by linarith [Real.exp_pos (-y)]
  have hexR : ∃ R : ℕ, 3 * α_cert * lam_y ^ (R + 1) / Real.exp (-y) ≤ δ / 4 := by
    have htarget : 0 < (δ / 4) * Real.exp (-y) / (3 * α_cert) := by positivity
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one htarget hlam1
    refine ⟨R, ?_⟩
    rw [div_le_iff₀ (Real.exp_pos (-y))]
    have h1 : lam_y ^ (R + 1) ≤ lam_y ^ R := by
      rw [pow_succ]; nlinarith [pow_nonneg hlam0 R]
    have h2 : lam_y ^ (R + 1) < (δ / 4) * Real.exp (-y) / (3 * α_cert) := lt_of_le_of_lt h1 hR
    have h3 := (lt_div_iff₀' (by positivity : (0 : ℝ) < 3 * α_cert)).mp h2
    linarith
  rcases hexR with ⟨R, hR⟩
  have hmu_bounds : ∀ j : ℕ, 0 ≤ muVal u π j ∧ muVal u π j ≤ 1 := by
    intro j
    have hπsq : ∑ a : Fin K, ∑ b : Fin K, π a * π b = 1 := by
      simp_rw [← Finset.mul_sum, hπ1, mul_one, hπ1]
    constructor
    · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hπ0 a) (hπ0 b))
          (pow_nonneg (by linarith [mul_le_one_of_bounds' (hu0 a) (hu1 a) (hu0 b) (hu1 b)]) j)
    · calc muVal u π j
          ≤ ∑ a : Fin K, ∑ b : Fin K, π a * π b * 1 := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left
                (pow_le_one₀ (by linarith [mul_le_one_of_bounds' (hu0 a) (hu1 a) (hu0 b) (hu1 b)])
                  (by linarith [mul_nonneg (hu0 a) (hu0 b)]))
                (mul_nonneg (hπ0 a) (hπ0 b))
        _ = 1 := by simp [hπsq]
  set C_var : ℝ := (M : ℝ) * 3 * (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2
  have hCvar_nn : 0 ≤ C_var := by positivity
  have hopt_lb : ∀ n : ℕ, 0 < n →
      ∃ N : ℕ, 0 < N ∧ α_cert * (n : ℝ) / (N : ℝ) ≤ 1 ∧
        (δ / (4 * y)) * (n : ℝ) ≤ optAvgMinViol n N (α_cert * (n : ℝ) / (N : ℝ)) := by
    intro n hn
    set B_req : ℝ := max (max (3 * α_cert + 1) (α_cert * (n : ℝ) + 1))
      (max ((2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 + 1)
        ((C_var + 2 * y * α_cert ^ 2 * (n : ℝ) + 9 * y * α_cert ^ 2) / (δ / 4) + 1))
    set N : ℕ := Nat.ceil B_req + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_gt : B_req < (N : ℝ) := by
      have := Nat.le_ceil B_req
      dsimp only [N]; push_cast; linarith
    have hN_ge_3a : 3 * α_cert ≤ (N : ℝ) := by
      have : 3 * α_cert + 1 ≤ B_req := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hN_ge_an : α_cert * (n : ℝ) ≤ (N : ℝ) := by
      have : α_cert * (n : ℝ) + 1 ≤ B_req := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hN_ge_2M : (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 ≤ (N : ℝ) := by
      have : (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 + 1 ≤ B_req :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hN_ge_err : (C_var + 2 * y * α_cert ^ 2 * (n : ℝ) + 9 * y * α_cert ^ 2) / (δ / 4) ≤ (N : ℝ) := by
      have : (C_var + 2 * y * α_cert ^ 2 * (n : ℝ) + 9 * y * α_cert ^ 2) / (δ / 4) + 1 ≤ B_req :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hpc1 : α_cert * (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_rpos).mpr hN_ge_an
    have hpf0 : 0 ≤ 3 * α_cert / (2 * (N : ℝ)) := by positivity
    have hpf1 : 3 * α_cert / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * (N : ℝ))]; linarith
    refine ⟨N, hN_pos, hpc1, ?_⟩
    have h_interp := Psi_one_le_Psi_zero hn hN_pos hα_pos hy hpc1 hpf1 hu0 hu1 hπ0 hπ1 R
    have h_zero := Psi_at_zero_le_finite_moments hn hy hpf0 hpf1 hu0 hu1 hπ0 hπ1 M
    set p_f := 3 * α_cert / (2 * (N : ℝ))
    have h_mom_diff : ∀ m ∈ Finset.range M,
        (momentVal u π α_cert (m + 1)) ^ 2 -
          (∑ j ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N) ^ 2 ≤
        3 * (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 / (N : ℝ) := by
      intro m hm
      have hm_lt : m + 1 ≤ M := Finset.mem_range.mp hm
      set A := ∑ j ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N
      set B := momentVal u π α_cert (m + 1)
      have hA_in : 0 ≤ A ∧ A ≤ 1 := by
        have hA_eq := (expected_one_sub_pi_pow (N := N) (u := u) (p_f := p_f) hπ1 (m + 1)).symm
        change A = _ at hA_eq
        rw [hA_eq]
        have hcw_nn : ∀ o : Option (Fin K × Fin K), 0 ≤ cavSlotW π p_f o := by
          intro o; cases o with
          | none => rw [cavSlotW_none]; linarith
          | some ab => rw [cavSlotW_some]; exact mul_nonneg hpf0 (mul_nonneg (hπ0 ab.1) (hπ0 ab.2))
        have hsum_cw : ∑ q : Fin N → Option (Fin K × Fin K), ∏ r : Fin N, cavSlotW π p_f (q r) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin N) (o : Option (Fin K × Fin K)) => cavSlotW π p_f o)]
          refine Finset.prod_eq_one fun _ _ => ?_
          rw [Fintype.sum_option]
          simp only [cavSlotW_none, cavSlotW_some, ← Finset.mul_sum, Fintype.sum_prod_type]
          simp_rw [hπ1, mul_one, hπ1]
          ring
        have hpi_b : ∀ q : Fin N → Option (Fin K × Fin K), 0 ≤ piProd u q ∧ piProd u q ≤ 1 := by
          intro q
          unfold piProd
          exact ⟨Finset.prod_nonneg fun j _ => by linarith [(cavProb_bounds hu0 hu1 (q j)).2],
                 prod_le_one_of_bounds _ _ (fun j _ => by linarith [(cavProb_bounds hu0 hu1 (q j)).2])
                   (fun j _ => by linarith [(cavProb_bounds hu0 hu1 (q j)).1])⟩
        constructor
        · exact Finset.sum_nonneg fun q _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hcw_nn _)
            (pow_nonneg (by linarith [(hpi_b q).2]) _)
        · calc ∑ q, (∏ r, cavSlotW π p_f (q r)) * (1 - piProd u q) ^ (m + 1)
              ≤ ∑ q, (∏ r, cavSlotW π p_f (q r)) * 1 :=
                Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
                  (pow_le_one₀ (by linarith [(hpi_b q).2]) (by linarith [(hpi_b q).1]))
                  (Finset.prod_nonneg fun _ _ => hcw_nn _)
            _ = 1 := by simp [hsum_cw]
      have hAB_abs : |B - A| ≤ (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 / (N : ℝ) := by
        simp only [A, B, momentVal, ← Finset.sum_sub_distrib]
        calc |∑ j ∈ Finset.range (m + 2),
              ((-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) *
                Real.exp (-(3 * α_cert / 2) * (1 - muVal u π j)) -
               (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) *
                (1 - p_f * (1 - muVal u π j)) ^ N)|
            ≤ ∑ j ∈ Finset.range (m + 2),
              |(-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) *
                (Real.exp (-(3 * α_cert / 2) * (1 - muVal u π j)) -
                  (1 - p_f * (1 - muVal u π j)) ^ N)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun j _ => by ring_nf
          _ ≤ ∑ j ∈ Finset.range (m + 2),
              (Nat.choose (m + 1) j : ℝ) * ((3 * α_cert / 2) ^ 2 / (N : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _)]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              set c := (3 * α_cert / 2) * (1 - muVal u π j)
              have hc0 : 0 ≤ c := mul_nonneg (by positivity) (by linarith [(hmu_bounds j).2])
              have hc_le : c ≤ 3 * α_cert / 2 := by
                have h1 : 1 - muVal u π j ≤ 1 := by linarith [(hmu_bounds j).1]
                simpa only [c, mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * α_cert / 2)
              have h2c : 2 * c ≤ (N : ℝ) := by linarith
              have hbd := one_sub_div_pow_bounds hc0 hN_pos h2c
              have hrew : p_f * (1 - muVal u π j) = c / (N : ℝ) := by
                simp only [p_f, c]; ring
              rw [hrew, show -(3 * α_cert / 2) * (1 - muVal u π j) = -c by simp only [c]; ring]
              have habs : |Real.exp (-c) - (1 - c / (N : ℝ)) ^ N| ≤ c ^ 2 / (N : ℝ) := by
                rw [abs_le]; constructor <;> linarith [hbd.1, hbd.2]
              have hcsq : c ^ 2 ≤ (3 * α_cert / 2) ^ 2 := by nlinarith
              exact habs.trans (div_le_div_of_nonneg_right hcsq (le_of_lt hN_rpos))
          _ = (2 : ℝ) ^ (m + 1) * ((3 * α_cert / 2) ^ 2 / (N : ℝ)) := by
              rw [← Finset.sum_mul]
              congr 1
              have hch := Nat.sum_range_choose (m + 1)
              have hch_r : (∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ)) =
                  (2 : ℝ) ^ (m + 1) := by exact_mod_cast hch
              exact hch_r
          _ ≤ (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 / (N : ℝ) := by
              rw [← mul_div_assoc]
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_lt) (by positivity))
                (le_of_lt hN_rpos)
      have hAB_le1 : |B - A| ≤ 1 := hAB_abs.trans ((div_le_one hN_rpos).mpr hN_ge_2M)
      have hBA_sum : |B + A| ≤ 3 := by
        have h1 : |B - A| + |2 * A| ≤ 3 := by
          rw [abs_of_nonneg (show 0 ≤ 2 * A by linarith [hA_in.1])]; linarith [hAB_le1, hA_in.2]
        have h2 : B + A = (B - A) + 2 * A := by ring
        rw [h2]
        exact (abs_add_le _ _).trans h1
      calc B ^ 2 - A ^ 2 ≤ |B ^ 2 - A ^ 2| := le_abs_self _
        _ = |B - A| * |B + A| := by rw [← abs_mul]; congr 1; ring
        _ ≤ ((2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 / (N : ℝ)) * 3 :=
            mul_le_mul hAB_abs hBA_sum (abs_nonneg _) (by positivity)
        _ = 3 * (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 / (N : ℝ) := by ring
    have hvar_close :
        -(∑ m ∈ Finset.range M,
          (lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
            (∑ j ∈ Finset.range (m + 2),
              (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N) ^ 2) ≤
        -(∑ m ∈ Finset.range M,
          (lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (momentVal u π α_cert (m + 1)) ^ 2) +
          C_var / (N : ℝ) := by
      have hdiff : ∑ m ∈ Finset.range M,
          (lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
            ((momentVal u π α_cert (m + 1)) ^ 2 -
              (∑ j ∈ Finset.range (m + 2),
                (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N) ^ 2) ≤
          C_var / (N : ℝ) := by
        calc _ ≤ ∑ m ∈ Finset.range M,
              (1 : ℝ) * (3 * (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 / (N : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hcoeff_nn : 0 ≤ lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ) :=
                div_nonneg (pow_nonneg hlam0 _) (by positivity)
              have hcoeff_le1 : lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
                have hpow1 : lam_y ^ (m + 1) ≤ 1 := pow_le_one₀ hlam0 (le_of_lt hlam1)
                have hden1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
                exact (div_le_one (by positivity)).mpr (hpow1.trans hden1)
              have h1 := mul_le_mul_of_nonneg_left (h_mom_diff m hm) hcoeff_nn
              have h2 := mul_le_mul_of_nonneg_right hcoeff_le1
                (by positivity : 0 ≤ 3 * (2 : ℝ) ^ M * (3 * α_cert / 2) ^ 2 / (N : ℝ))
              exact h1.trans h2
          _ = C_var / (N : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [C_var]; ring
      have hsplit : ∑ m ∈ Finset.range M,
          (lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
            ((momentVal u π α_cert (m + 1)) ^ 2 -
              (∑ j ∈ Finset.range (m + 2),
                (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N) ^ 2) =
          (∑ m ∈ Finset.range M,
            (lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (momentVal u π α_cert (m + 1)) ^ 2) -
          (∑ m ∈ Finset.range M,
            (lam_y ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
              (∑ j ∈ Finset.range (m + 2),
                (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ) * (1 - p_f * (1 - muVal u π j)) ^ N) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => mul_sub _ _ _
      rw [hsplit] at hdiff
      linarith
    have herr_sum : (C_var + 2 * y * α_cert ^ 2 * (n : ℝ) + 9 * y * α_cert ^ 2) / (N : ℝ) ≤ δ / 4 := by
      rw [div_le_iff₀ hN_rpos]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 4)).mp hN_ge_err
      linarith
    have hPsi1_le : Psi (n := n) (N := N) (K := K) u π α_cert y 1 ≤ -(δ / 4) := by
      have hphi_eq : phiBound u π α_cert y M = -δ := by simp [δ]
      have h1 : Psi (n := n) (N := N) (K := K) u π α_cert y 1 ≤
          phiBound u π α_cert y M +
            (C_var + 2 * y * α_cert ^ 2 * (n : ℝ) + 9 * y * α_cert ^ 2) / (N : ℝ) +
            3 * α_cert * lam_y ^ (R + 1) / Real.exp (-y) := by
        unfold phiBound
        have hadd : (C_var + 2 * y * α_cert ^ 2 * (n : ℝ) + 9 * y * α_cert ^ 2) / (N : ℝ) =
            C_var / (N : ℝ) + (2 * y * α_cert ^ 2 * (n : ℝ) + 9 * y * α_cert ^ 2) / (N : ℝ) := by ring
        rw [hadd]
        linarith
      linarith
    rw [Psi_at_one] at hPsi1_le
    have hyn_pos : 0 < y / (n : ℝ) := by positivity
    have h2 : (δ / 4) ≤ (y / (n : ℝ)) * optAvgMinViol n N (α_cert * (n : ℝ) / (N : ℝ)) := by linarith
    have h3 : (δ / (4 * y)) * (n : ℝ) * (y / (n : ℝ)) = δ / 4 := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hy_ne : y ≠ 0 := ne_of_gt hy
      field_simp [hn_ne, hy_ne]
    nlinarith
  set c_exp : ℝ := 2 * (δ / (8 * y)) ^ 2 / α₀
  have hα₀_pos : 0 < α₀ := lt_trans hα_pos hα_lt
  have hc_pos : 0 < c_exp := by positivity
  have h_eventually : ∀ᶠ n : ℕ in Filter.atTop,
      satProb n ⌊α₀ * (n : ℝ)⌋₊ ≤ Real.exp (6 * α₀) * Real.exp (-c_exp * (n : ℝ)) := by
    set N₀ : ℕ := max 6 (max (Nat.ceil (1 / (α₀ - α_cert)) + 1)
      (Nat.ceil (α_cert / (δ / (8 * y)) ^ 2) + 1))
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : 0 < n := by omega
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hgap : 1 / (α₀ - α_cert) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (1 / (α₀ - α_cert)) + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have h2 : 1 / (α₀ - α_cert) ≤ (Nat.ceil (1 / (α₀ - α_cert)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (1 / (α₀ - α_cert)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ n)
      linarith
    have hsqrt_cond : α_cert / (δ / (8 * y)) ^ 2 ≤ (n : ℝ) := by
      have h1 : Nat.ceil (α_cert / (δ / (8 * y)) ^ 2) + 1 ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have h2 : α_cert / (δ / (8 * y)) ^ 2 ≤ (Nat.ceil (α_cert / (δ / (8 * y)) ^ 2) : ℝ) :=
        Nat.le_ceil _
      have h3 : (Nat.ceil (α_cert / (δ / (8 * y)) ^ 2) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil _ ≤ n)
      linarith
    set m : ℕ := ⌊α₀ * (n : ℝ)⌋₊
    have hm_ge : α_cert * (n : ℝ) ≤ (m : ℝ) := by
      have hfloor : α₀ * (n : ℝ) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one (α₀ * (n : ℝ)); linarith
      have h1 : 1 ≤ (α₀ - α_cert) * (n : ℝ) := by
        have := (div_le_iff₀ (by linarith : 0 < α₀ - α_cert)).mp hgap
        linarith
      linarith
    have hm_le : (m : ℝ) ≤ α₀ * (n : ℝ) := Nat.floor_le (by positivity)
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
      exact_mod_cast this
    obtain ⟨N, hN_pos, hpc1, hopt⟩ := hopt_lb n hn_pos
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hNp_eq : (N : ℝ) * (α_cert * (n : ℝ) / (N : ℝ)) = α_cert * (n : ℝ) := by
      field_simp [ne_of_gt hN_rpos]
    have havg_ge1 := optAvgMinViol_le_avgMinViol_add_sqrt hn_pos (by positivity) hpc1
      (by rw [hNp_eq]; exact hm_ge)
    rw [hNp_eq] at havg_ge1
    have hsqrt_le : Real.sqrt (α_cert * (n : ℝ)) ≤ (δ / (8 * y)) * (n : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : α_cert ≤ (n : ℝ) * (δ / (8 * y)) ^ 2 :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < (δ / (8 * y)) ^ 2)).mp hsqrt_cond
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_rpos)
      nlinarith
    have havg_ge : (δ / (8 * y)) * (n : ℝ) ≤ avgMinViol n m := by
      have hhalf : (δ / (4 * y)) * (n : ℝ) = 2 * ((δ / (8 * y)) * (n : ℝ)) := by ring
      linarith
    have hsat_step1 := satProb_le_exp_mul_repSatProb (m := m) hn6
    have hsat_step2 := repSatProb_le_exp_neg_sq hn_pos hm_pos
    have hexp1 : Real.exp (6 * (m : ℝ) / (n : ℝ)) ≤ Real.exp (6 * α₀) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ hn_rpos]; linarith
    have hexp2 : Real.exp (-2 * (avgMinViol n m) ^ 2 / (m : ℝ)) ≤ Real.exp (-c_exp * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hsq : ((δ / (8 * y)) * (n : ℝ)) ^ 2 ≤ (avgMinViol n m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) havg_ge 2
      have hdiv : c_exp * (n : ℝ) ≤ 2 * (avgMinViol n m) ^ 2 / (m : ℝ) := by
        rw [le_div_iff₀ hm_rpos]
        simp only [c_exp]
        have h1 : 2 * (δ / (8 * y)) ^ 2 / α₀ * (n : ℝ) * (m : ℝ) ≤
            2 * (δ / (8 * y)) ^ 2 / α₀ * (n : ℝ) * (α₀ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
        have h2 : 2 * (δ / (8 * y)) ^ 2 / α₀ * (n : ℝ) * (α₀ * (n : ℝ)) =
            2 * ((δ / (8 * y)) * (n : ℝ)) ^ 2 := by
          field_simp [ne_of_gt hα₀_pos]
        linarith
      have hneg_eq : -2 * (avgMinViol n m) ^ 2 / (m : ℝ) = -(2 * (avgMinViol n m) ^ 2 / (m : ℝ)) := by ring
      linarith
    calc satProb n m
        ≤ Real.exp (6 * (m : ℝ) / (n : ℝ)) * repSatProb n m := hsat_step1
      _ ≤ Real.exp (6 * (m : ℝ) / (n : ℝ)) * Real.exp (-2 * (avgMinViol n m) ^ 2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsat_step2 (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (6 * α₀) * Real.exp (-c_exp * (n : ℝ)) :=
          mul_le_mul hexp1 hexp2 (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
  have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (6 * α₀) * Real.exp (-c_exp * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun n : ℕ => (Real.exp (-c_exp)) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.exp_pos _))
        (Real.exp_lt_one_iff.mpr (by linarith))
    have hmul : Filter.Tendsto (fun n : ℕ => Real.exp (6 * α₀) * (Real.exp (-c_exp)) ^ n)
        Filter.atTop (nhds (Real.exp (6 * α₀) * 0)) := hbase.const_mul _
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 2; ring
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => satProb_nonneg n _) h_eventually hlim

end Constant52a
