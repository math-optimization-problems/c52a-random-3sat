module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Random3SAT.Statement
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace Constant52a


private theorem strictMono_fin3 {α : Type*} [Preorder α] {v : Fin 3 → α}
    (h01 : v 0 < v 1) (h12 : v 1 < v 2) : StrictMono v := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | exact h01 | exact h12 | exact lt_trans h01 h12

private def strictTripleToFinset {n : ℕ} (v : { v : Fin 3 → Fin n // v 0 < v 1 ∧ v 1 < v 2 }) :
    { s : Finset (Fin n) // s.card = 3 } :=
  ⟨Finset.image v.1 Finset.univ, by
    have hinj : Function.Injective v.1 := (strictMono_fin3 v.2.1 v.2.2).injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩

private def finsetToStrictTriple {n : ℕ} (s : { s : Finset (Fin n) // s.card = 3 }) :
    { v : Fin 3 → Fin n // v 0 < v 1 ∧ v 1 < v 2 } :=
  let e := s.1.orderEmbOfFin s.2
  ⟨e, e.strictMono (by decide), e.strictMono (by decide)⟩

private def strictTripleEquivFinset (n : ℕ) :
    { v : Fin 3 → Fin n // v 0 < v 1 ∧ v 1 < v 2 } ≃ { s : Finset (Fin n) // s.card = 3 } where
  toFun := strictTripleToFinset
  invFun := finsetToStrictTriple
  left_inv v := by
    apply Subtype.ext
    have hmono : StrictMono v.1 := strictMono_fin3 v.2.1 v.2.2
    have hmem : ∀ x : Fin 3, v.1 x ∈ (strictTripleToFinset v).1 := fun x =>
      Finset.mem_image_of_mem v.1 (Finset.mem_univ x)
    exact (Finset.orderEmbOfFin_unique (strictTripleToFinset v).2 hmem hmono).symm
  right_inv s := by
    apply Subtype.ext
    ext x
    simp only [strictTripleToFinset, finsetToStrictTriple, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem s.1 s.2 i
    · intro hx
      have hcard : (Finset.image (s.1.orderEmbOfFin s.2) Finset.univ).card = s.1.card := by
        rw [Finset.card_image_of_injective _ (s.1.orderEmbOfFin s.2).injective,
          Finset.card_univ, Fintype.card_fin, s.2]
      have hsub : Finset.image (s.1.orderEmbOfFin s.2) Finset.univ ⊆ s.1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact Finset.orderEmbOfFin_mem s.1 s.2 i
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hx' : x ∈ Finset.image (s.1.orderEmbOfFin s.2) Finset.univ := heq.symm ▸ hx
      rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩

private def clause3Equiv (n : ℕ) :
    Clause3 n ≃ { v : Fin 3 → Fin n // v 0 < v 1 ∧ v 1 < v 2 } × (Fin 3 → Bool) where
  toFun c := (⟨c.1.1, c.2⟩, c.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public theorem c52a_card_clause3_proof (n : ℕ) :
    Fintype.card (Clause3 n) = 8 * Nat.choose n 3 := by
  rw [Fintype.card_congr (clause3Equiv n), Fintype.card_prod,
    Fintype.card_congr (strictTripleEquivFinset n)]
  have hcard : Fintype.card { s : Finset (Fin n) // s.card = 3 } = Nat.choose n 3 := by
    have h1 : Fintype.card { s : Finset (Fin n) // s.card = 3 } =
        ((Finset.univ : Finset (Fin n)).powersetCard 3).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
          invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  ring

public theorem satProb_nonneg (n m : ℕ) : 0 ≤ satProb n m := by
  unfold satProb
  positivity

public theorem satProb_antitone {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    satProb n m₂ ≤ satProb n m₁ := by
  unfold satProb
  by_cases hc : Fintype.card (Clause3 n) = 0
  · have hpos : ∀ k, (Fintype.card (Fin k → Clause3 n) : ℝ) = (Fintype.card (Clause3 n) : ℝ) ^ k := by
      intro k; rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    by_cases hm₁ : m₁ = 0
    · subst hm₁
      by_cases hm₂ : m₂ = 0
      · subst hm₂; exact le_rfl
      · have h0 : Fintype.card (Fin m₂ → Clause3 n) = 0 := by
          rw [Fintype.card_fun, Fintype.card_fin, hc, zero_pow hm₂]
        rw [h0]; simp only [Nat.cast_zero, div_zero]
        positivity
    · have h1 : Fintype.card (Fin m₁ → Clause3 n) = 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, hc, zero_pow hm₁]
      have hm₂ : m₂ ≠ 0 := by omega
      have h2 : Fintype.card (Fin m₂ → Clause3 n) = 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, hc, zero_pow hm₂]
      rw [h1, h2]; simp
  · have hc_pos : 0 < Fintype.card (Clause3 n) := Nat.pos_of_ne_zero hc
    let hsplit : (Fin m₂ → Clause3 n) ≃ (Fin m₁ → Clause3 n) × (Fin (m₂ - m₁) → Clause3 n) :=
      { toFun := fun F => (fun i => F ⟨i.1, lt_of_lt_of_le i.2 h⟩,
            fun j => F ⟨m₁ + j.1, by omega⟩)
        invFun := fun p k => if hk : k.1 < m₁ then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m₁, by omega⟩
        left_inv := fun F => by
          funext k
          by_cases hk : k.1 < m₁
          · simp [hk]
          · simp only [hk, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨F₁, F₂⟩ => by
          refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
          · simp [i.2]
          · have hj : ¬ (m₁ + j.1 < m₁) := by omega
            simp only [hj, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega }
    have hsat_card : (Finset.univ.filter fun F : Fin m₂ → Clause3 n => isSatisfiable F).card ≤
        (Finset.univ.filter fun F : Fin m₁ → Clause3 n => isSatisfiable F).card *
          Fintype.card (Fin (m₂ - m₁) → Clause3 n) := by
      have hsub :
          (Finset.univ.filter fun F : Fin m₂ → Clause3 n => isSatisfiable F).map hsplit.toEmbedding ⊆
            (Finset.univ.filter fun F : Fin m₁ → Clause3 n => isSatisfiable F) ×ˢ Finset.univ := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨F, hF, rfl⟩
        rcases (Finset.mem_filter.mp hF).2 with ⟨σ, hσ⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, fun i => ?_⟩⟩,
          Finset.mem_univ _⟩
        dsimp [hsplit]
        exact hσ ⟨i.1, lt_of_lt_of_le i.2 h⟩
      calc (Finset.univ.filter fun F : Fin m₂ → Clause3 n => isSatisfiable F).card
          = ((Finset.univ.filter fun F : Fin m₂ → Clause3 n => isSatisfiable F).map
              hsplit.toEmbedding).card := (Finset.card_map _).symm
        _ ≤ ((Finset.univ.filter fun F : Fin m₁ → Clause3 n => isSatisfiable F) ×ˢ
              (Finset.univ : Finset (Fin (m₂ - m₁) → Clause3 n))).card :=
            Finset.card_le_card hsub
        _ = (Finset.univ.filter fun F : Fin m₁ → Clause3 n => isSatisfiable F).card *
              Fintype.card (Fin (m₂ - m₁) → Clause3 n) := by
            rw [Finset.card_product, Finset.card_univ]
    have hcard2 : Fintype.card (Fin m₂ → Clause3 n) =
        Fintype.card (Fin m₁ → Clause3 n) * Fintype.card (Fin (m₂ - m₁) → Clause3 n) := by
      rw [Fintype.card_congr hsplit, Fintype.card_prod]
    have hden1 : (0 : ℝ) < (Fintype.card (Fin m₁ → Clause3 n) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    have hden_rem : (0 : ℝ) < (Fintype.card (Fin (m₂ - m₁) → Clause3 n) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    rw [hcard2, Nat.cast_mul, div_le_div_iff₀ (mul_pos hden1 hden_rem) hden1]
    have hsat_r : ((Finset.univ.filter fun F : Fin m₂ → Clause3 n => isSatisfiable F).card : ℝ) ≤
        ((Finset.univ.filter fun F : Fin m₁ → Clause3 n => isSatisfiable F).card : ℝ) *
          (Fintype.card (Fin (m₂ - m₁) → Clause3 n) : ℝ) := by exact_mod_cast hsat_card
    nlinarith


public abbrev RepClause (n : ℕ) : Type :=
  (Fin 3 → Fin n) × (Fin 3 → Bool)

public def evalRepClause {n : ℕ} (c : RepClause n) (σ : Fin n → Bool) : Bool :=
  (σ (c.1 0) == c.2 0) || (σ (c.1 1) == c.2 1) || (σ (c.1 2) == c.2 2)

public def violRep {n : ℕ} (c : RepClause n) (σ : Fin n → Bool) : ℕ :=
  if evalRepClause c σ = true then 0 else 1

public theorem evalRepClause_def {n : ℕ} (c : RepClause n) (σ : Fin n → Bool) :
    evalRepClause c σ =
      ((σ (c.1 0) == c.2 0) || (σ (c.1 1) == c.2 1) || (σ (c.1 2) == c.2 2)) := by rfl

public theorem violRep_def {n : ℕ} (c : RepClause n) (σ : Fin n → Bool) :
    violRep c σ = if evalRepClause c σ = true then 0 else 1 := by rfl

public def formulaViol {n m : ℕ} (F : Fin m → RepClause n) (σ : Fin n → Bool) : ℕ :=
  ∑ j : Fin m, violRep (F j) σ

public def minViol {n m : ℕ} (F : Fin m → RepClause n) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (formulaViol F)

public theorem minViol_le {n m : ℕ} (F : Fin m → RepClause n) (σ : Fin n → Bool) :
    minViol F ≤ formulaViol F σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

public theorem exists_minViol {n m : ℕ} (F : Fin m → RepClause n) :
    ∃ σ : Fin n → Bool, formulaViol F σ = minViol F := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (formulaViol F)
  exact ⟨σ, hσ.symm⟩

public theorem minViol_eq_zero_iff {n m : ℕ} (F : Fin m → RepClause n) :
    minViol F = 0 ↔ ∃ σ : Fin n → Bool, ∀ j : Fin m, evalRepClause (F j) σ = true := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_minViol F
    refine ⟨σ, fun j => ?_⟩
    have h0 : ∑ k : Fin m, violRep (F k) σ = 0 := hσ.trans h
    have hj : violRep (F j) σ = 0 := (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
    unfold violRep at hj
    by_cases he : evalRepClause (F j) σ = true
    · exact he
    · simp [he] at hj
  · rintro ⟨σ, hσ⟩
    have h0 : formulaViol F σ = 0 := by
      unfold formulaViol
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [violRep, hσ j]
    exact Nat.eq_zero_of_le_zero ((minViol_le F σ).trans_eq h0)

public noncomputable def repSatProb (n m : ℕ) : ℝ :=
  ((Finset.univ.filter fun F : Fin m → RepClause n => minViol F = 0).card : ℝ) /
    (Fintype.card (Fin m → RepClause n) : ℝ)

public noncomputable def avgMinViol (n m : ℕ) : ℝ :=
  (∑ F : Fin m → RepClause n, (minViol F : ℝ)) /
    (Fintype.card (Fin m → RepClause n) : ℝ)

public theorem card_repClause (n : ℕ) : Fintype.card (RepClause n) = 8 * n ^ 3 := by
  unfold RepClause
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool]
  ring

private def embedClause {n : ℕ} (p : Equiv.Perm (Fin 3) × Clause3 n) : RepClause n :=
  (p.2.1.1 ∘ p.1, p.2.1.2 ∘ p.1)

private theorem embedClause_injective (n : ℕ) : Function.Injective (@embedClause n) := by
  rintro ⟨π₁, c₁⟩ ⟨π₂, c₂⟩ heq
  have hv : c₁.1.1 ∘ π₁ = c₂.1.1 ∘ π₂ := congrArg Prod.fst heq
  have hb : c₁.1.2 ∘ π₁ = c₂.1.2 ∘ π₂ := congrArg Prod.snd heq
  have hmono₁ : StrictMono c₁.1.1 := strictMono_fin3 c₁.2.1 c₁.2.2
  have hmono₂ : StrictMono c₂.1.1 := strictMono_fin3 c₂.2.1 c₂.2.2
  have himg : Finset.image c₁.1.1 Finset.univ = Finset.image c₂.1.1 Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨π₂ (π₁.symm i), ?_⟩
      have h := congrFun hv (π₁.symm i)
      simpa using h.symm
    · rintro ⟨i, rfl⟩
      refine ⟨π₁ (π₂.symm i), ?_⟩
      have h := congrFun hv (π₂.symm i)
      simpa using h
  have hc1 : c₁.1.1 = c₂.1.1 := by
    have hcard : (Finset.image c₁.1.1 Finset.univ).card = 3 := by
      rw [Finset.card_image_of_injective _ hmono₁.injective, Finset.card_univ, Fintype.card_fin]
    have e1 := Finset.orderEmbOfFin_unique hcard (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) hmono₁
    have e2 := Finset.orderEmbOfFin_unique hcard (fun x => himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)) hmono₂
    exact e1.trans e2.symm
  have hπ : π₁ = π₂ := by
    refine Equiv.ext fun i => ?_
    have h := congrFun hv i
    simp only [Function.comp_apply, hc1] at h
    exact hmono₂.injective h
  have hc2 : c₁.1.2 = c₂.1.2 := by
    funext i
    have h := congrFun hb (π₁.symm i)
    simp only [Function.comp_apply, ← hπ, Equiv.apply_symm_apply] at h
    exact h
  have hc : c₁ = c₂ := Subtype.ext (Prod.ext hc1 hc2)
  exact Prod.ext hπ hc

private theorem evalRepClause_embed {n : ℕ} (π : Equiv.Perm (Fin 3)) (c : Clause3 n)
    (σ : Fin n → Bool) :
    evalRepClause (embedClause (π, c)) σ = evalClause3 c σ := by
  unfold evalRepClause evalClause3 embedClause
  have hiff : ((σ (c.1.1 (π 0)) == c.1.2 (π 0)) || (σ (c.1.1 (π 1)) == c.1.2 (π 1)) ||
      (σ (c.1.1 (π 2)) == c.1.2 (π 2)) = true) ↔
      ((σ (c.1.1 0) == c.1.2 0) || (σ (c.1.1 1) == c.1.2 1) ||
      (σ (c.1.1 2) == c.1.2 2) = true) := by
    simp only [Bool.or_eq_true]
    have hmem : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by intro a; fin_cases a <;> simp
    constructor
    · rintro ((h | h) | h)
      · rcases hmem (π 0) with e | e | e <;> simp [e] at h <;> simp [h]
      · rcases hmem (π 1) with e | e | e <;> simp [e] at h <;> simp [h]
      · rcases hmem (π 2) with e | e | e <;> simp [e] at h <;> simp [h]
    · rintro ((h | h) | h)
      · have h0 := π.apply_symm_apply 0
        rcases hmem (π.symm 0) with e | e | e <;> rw [e] at h0
        · left; left; rw [h0]; exact h
        · left; right; rw [h0]; exact h
        · right; rw [h0]; exact h
      · have h1 := π.apply_symm_apply 1
        rcases hmem (π.symm 1) with e | e | e <;> rw [e] at h1
        · left; left; rw [h1]; exact h
        · left; right; rw [h1]; exact h
        · right; rw [h1]; exact h
      · have h2 := π.apply_symm_apply 2
        rcases hmem (π.symm 2) with e | e | e <;> rw [e] at h2
        · left; left; rw [h2]; exact h
        · left; right; rw [h2]; exact h
        · right; rw [h2]; exact h
  exact Bool.eq_iff_iff.mpr hiff

private theorem ratio_le_exp_six_div {n : ℕ} (hn : 6 ≤ n) :
    ((n : ℝ) ^ 3) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤ Real.exp (6 / (n : ℝ)) := by
  have hn_r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
    mul_pos (mul_pos hn_pos (by linarith)) (by linarith)
  have h1 : (n : ℝ) ^ 3 * (1 - 3 / (n : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hfield : (n : ℝ) ^ 3 * (1 - 3 / (n : ℝ)) = (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 := by
      field_simp
    rw [hfield]
    nlinarith
  have h2 : (1 : ℝ) ≤ (1 - 3 / (n : ℝ)) * (1 + 6 / (n : ℝ)) := by
    have : (1 - 3 / (n : ℝ)) * (1 + 6 / (n : ℝ)) - 1 = (3 / (n : ℝ)) * (1 - 6 / (n : ℝ)) := by
      ring
    have h6 : 6 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_r
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (le_of_lt hn_pos)]
  have h3 : 1 + 6 / (n : ℝ) ≤ Real.exp (6 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (6 / (n : ℝ))]
  rw [div_le_iff₀ hden_pos]
  have h1m : 0 < 1 - 3 / (n : ℝ) := by
    have : 3 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  calc (n : ℝ) ^ 3
      = (n : ℝ) ^ 3 * 1 := by ring
    _ ≤ (n : ℝ) ^ 3 * ((1 - 3 / (n : ℝ)) * (1 + 6 / (n : ℝ))) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((n : ℝ) ^ 3 * (1 - 3 / (n : ℝ))) * (1 + 6 / (n : ℝ)) := by ring
    _ ≤ ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (1 + 6 / (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * Real.exp (6 / (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left h3 (le_of_lt hden_pos)
    _ = Real.exp (6 / (n : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by ring

public theorem satProb_le_exp_mul_repSatProb {n m : ℕ} (hn : 6 ≤ n) :
    satProb n m ≤ Real.exp (6 * (m : ℝ) / (n : ℝ)) * repSatProb n m := by
  have h_emb : Function.Injective (fun p : Fin m → Equiv.Perm (Fin 3) × Clause3 n =>
      fun j => embedClause (p j)) := fun p₁ p₂ h => by
    funext j
    exact embedClause_injective n (congrFun h j)
  let eSplit : (Fin m → Equiv.Perm (Fin 3) × Clause3 n) ≃
      (Fin m → Equiv.Perm (Fin 3)) × (Fin m → Clause3 n) :=
    { toFun := fun p => (fun j => (p j).1, fun j => (p j).2)
      invFun := fun q j => (q.1 j, q.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_le : 6 ^ m * (Finset.univ.filter fun F : Fin m → Clause3 n => isSatisfiable F).card ≤
      (Finset.univ.filter fun F : Fin m → RepClause n => minViol F = 0).card := by
    let S₁ : Finset (Fin m → Equiv.Perm (Fin 3) × Clause3 n) :=
      Finset.univ.filter (fun p => isSatisfiable (fun j => (p j).2))
    have hS1_card : S₁.card = 6 ^ m *
        (Finset.univ.filter fun F : Fin m → Clause3 n => isSatisfiable F).card := by
      have hmap : S₁.map eSplit.toEmbedding =
          Finset.univ ×ˢ (Finset.univ.filter fun F : Fin m → Clause3 n => isSatisfiable F) := by
        ext ⟨π, F⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Equiv.coe_toEmbedding, S₁]
        constructor
        · rintro ⟨p, hp, hpeq⟩
          have h2 : (fun j => (p j).2) = F := congrArg Prod.snd hpeq
          exact h2 ▸ hp
        · intro hF
          exact ⟨fun j => (π j, F j), hF, rfl⟩
      rw [← Finset.card_map eSplit.toEmbedding, hmap, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      rfl
    rw [← hS1_card]
    have hsub : S₁.map ⟨fun p j => embedClause (p j), h_emb⟩ ⊆
        Finset.univ.filter (fun F : Fin m → RepClause n => minViol F = 0) := by
      intro F hF
      rcases Finset.mem_map.mp hF with ⟨p, hp, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (minViol_eq_zero_iff _).mpr ?_⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨σ, hσ⟩
      refine ⟨σ, fun j => ?_⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [evalRepClause_embed]
      exact hσ j
    calc S₁.card
        = (S₁.map ⟨fun p j => embedClause (p j), h_emb⟩).card := (Finset.card_map _).symm
      _ ≤ (Finset.univ.filter fun F : Fin m → RepClause n => minViol F = 0).card :=
          Finset.card_le_card hsub
  have hchoose : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ n by omega)
    have hd : Nat.descFactorial n 3 = n * (n - 1) * (n - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    have h2 := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [hd] at h2
    have : Nat.factorial 3 = 6 := by decide
    rw [this] at h2
    linarith
  have hcl_card : (Fintype.card (Fin m → Clause3 n) : ℝ) =
      ((8 : ℝ) * (Nat.choose n 3 : ℝ)) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, c52a_card_clause3_proof]
    push_cast; rfl
  have hrep_card : (Fintype.card (Fin m → RepClause n) : ℝ) =
      ((8 : ℝ) * (n : ℝ) ^ 3) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, card_repClause]
    push_cast; rfl
  have hchoose_r : (6 : ℝ) * (Nat.choose n 3 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ n by omega)
    have := congrArg (Nat.cast (R := ℝ)) hchoose
    push_cast at this
    rw [hn1, hn2] at this
    exact this
  have hden_n_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hn_r : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hcl_pos : (0 : ℝ) < (Fintype.card (Fin m → Clause3 n) : ℝ) := by
    rw [hcl_card]
    have : (0 : ℝ) < (Nat.choose n 3 : ℝ) := by linarith
    positivity
  have hrep_pos : (0 : ℝ) < (Fintype.card (Fin m → RepClause n) : ℝ) := by
    rw [hrep_card]
    have : (0 : ℝ) < (n : ℝ) := by positivity
    positivity
  have hratio_pow : ((Fintype.card (Fin m → RepClause n) : ℝ) /
      ((6 : ℝ) ^ m * (Fintype.card (Fin m → Clause3 n) : ℝ))) ≤
      Real.exp (6 * (m : ℝ) / (n : ℝ)) := by
    rw [hrep_card, hcl_card, ← mul_pow, ← div_pow]
    have hbase : ((8 : ℝ) * (n : ℝ) ^ 3) / (6 * (8 * (Nat.choose n 3 : ℝ))) =
        (n : ℝ) ^ 3 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      rw [show (6 : ℝ) * (8 * (Nat.choose n 3 : ℝ)) = 8 * (6 * (Nat.choose n 3 : ℝ)) by ring,
        hchoose_r]
      field_simp
    rw [hbase]
    have hexp : Real.exp (6 / (n : ℝ)) ^ m = Real.exp (6 * (m : ℝ) / (n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [← hexp]
    exact pow_le_pow_left₀ (div_nonneg (by positivity) (le_of_lt hden_n_pos))
      (ratio_le_exp_six_div hn) m
  unfold satProb repSatProb
  have hcard_le_r : (6 : ℝ) ^ m *
      ((Finset.univ.filter fun F : Fin m → Clause3 n => isSatisfiable F).card : ℝ) ≤
      ((Finset.univ.filter fun F : Fin m → RepClause n => minViol F = 0).card : ℝ) := by
    exact_mod_cast hcard_le
  have hsat_le :
      ((Finset.univ.filter fun F : Fin m → Clause3 n => isSatisfiable F).card : ℝ) /
        (Fintype.card (Fin m → Clause3 n) : ℝ) ≤
      ((Fintype.card (Fin m → RepClause n) : ℝ) /
        ((6 : ℝ) ^ m * (Fintype.card (Fin m → Clause3 n) : ℝ))) *
      (((Finset.univ.filter fun F : Fin m → RepClause n => minViol F = 0).card : ℝ) /
        (Fintype.card (Fin m → RepClause n) : ℝ)) := by
    have h6pos : (0 : ℝ) < (6 : ℝ) ^ m := by positivity
    rw [div_mul_div_comm, mul_comm (Fintype.card (Fin m → RepClause n) : ℝ) _,
      mul_div_mul_right _ _ (ne_of_gt hrep_pos), div_le_div_iff₀ hcl_pos (mul_pos h6pos hcl_pos)]
    nlinarith
  exact hsat_le.trans (mul_le_mul_of_nonneg_right hratio_pow (by positivity))


private theorem hoeffding_cgf_bound {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) :
    (1 - p + p * Real.exp s) * Real.exp (-s * p) ≤ Real.exp (s ^ 2 / 8) := by
  have hbase_pos : ∀ t : ℝ, 0 < 1 - p + p * Real.exp t := by
    intro t
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have h1 : 0 ≤ 1 - p := by linarith
      have h2 : 0 < p * Real.exp t := mul_pos hp_pos (Real.exp_pos t)
      linarith
  let g : ℝ → ℝ := fun t => t ^ 2 / 8 + t * p - Real.log (1 - p + p * Real.exp t)
  let g' : ℝ → ℝ := fun t => t / 4 + p - (p * Real.exp t) / (1 - p + p * Real.exp t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const 8
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => x * p) p t := by
      simpa using (hasDerivAt_id t).mul_const p
    have h3 : HasDerivAt (fun x : ℝ => 1 - p + p * Real.exp x) (p * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
    have h4 : HasDerivAt (fun x : ℝ => Real.log (1 - p + p * Real.exp x))
        ((p * Real.exp t) / (1 - p + p * Real.exp t)) t :=
      h3.log (ne_of_gt (hbase_pos t))
    exact (h1.add h2).sub h4
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g'
      (1 / 4 - ((p * Real.exp t) / (1 - p + p * Real.exp t)) *
        (1 - (p * Real.exp t) / (1 - p + p * Real.exp t))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x / 4 + p) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const 4).add_const p
    have hnum : HasDerivAt (fun x : ℝ => p * Real.exp x) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hden : HasDerivAt (fun x : ℝ => 1 - p + p * Real.exp x) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden (ne_of_gt (hbase_pos t))
    convert h1.sub hq using 1
    have hd : 1 - p + p * Real.exp t ≠ 0 := ne_of_gt (hbase_pos t)
    field_simp [hd]
  have hg'_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g' t := by
    have hmono : MonotoneOn g' (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun t => (hg'_deriv t).continuousAt).continuousOn
      · exact fun t _ => (hg'_deriv t).differentiableAt.differentiableWithinAt
      · intro t _
        rw [(hg'_deriv t).deriv]
        set q := (p * Real.exp t) / (1 - p + p * Real.exp t)
        have : 1 / 4 - q * (1 - q) = (q - 1 / 2) ^ 2 := by ring
        rw [this]; positivity
    intro t ht
    have hg0 : g' 0 = 0 := by simp [g']
    rw [← hg0]
    exact hmono le_rfl ht ht
  have hg_nonneg : 0 ≤ g s := by
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
      · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg_deriv t).deriv]
        exact hg'_nonneg t (interior_subset ht)
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hmono le_rfl hs hs
  have hlog : Real.log (1 - p + p * Real.exp s) ≤ s ^ 2 / 8 + s * p := by
    simp only [g] at hg_nonneg; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hbase_pos s)] at hexp
  calc (1 - p + p * Real.exp s) * Real.exp (-s * p)
      ≤ Real.exp (s ^ 2 / 8 + s * p) * Real.exp (-s * p) :=
        mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos _))
    _ = Real.exp (s ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

private theorem hoeffding_finite_avg {α : Type*} [Fintype α] [Nonempty α]
    (h : α → ℝ) (lo : ℝ) (hsum : ∑ a : α, h a = 0)
    (hlo : ∀ a, lo ≤ h a) (hhi : ∀ a, h a ≤ lo + 1) {s : ℝ} (hs : 0 ≤ s) :
    (∑ a : α, Real.exp (s * h a)) / (Fintype.card α : ℝ) ≤ Real.exp (s ^ 2 / 8) := by
  have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  set p := -lo
  have hp0 : 0 ≤ p := by
    have hle : (Fintype.card α : ℝ) * lo ≤ ∑ a : α, h a := by
      simpa using Finset.card_nsmul_le_sum Finset.univ h lo (fun a _ => hlo a)
    rw [hsum] at hle
    have : lo ≤ 0 := by nlinarith
    linarith
  have hp1 : p ≤ 1 := by
    have hge := Finset.sum_le_card_nsmul Finset.univ h (lo + 1) (fun a _ => hhi a)
    simp only [Finset.card_univ, nsmul_eq_mul] at hge
    rw [hsum] at hge
    have : 0 ≤ lo + 1 := by nlinarith
    linarith
  have hconv : ∀ a : α, Real.exp (s * (h a - lo)) ≤ 1 - (h a - lo) + (h a - lo) * Real.exp s := by
    intro a
    set b := h a - lo
    have hb0 : 0 ≤ b := sub_nonneg.mpr (hlo a)
    have hb1 : b ≤ 1 := by linarith [hhi a]
    have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s) (sub_nonneg.mpr hb1) hb0
      (by ring : (1 - b) + b = 1)
    simpa [smul_eq_mul, Real.exp_zero, mul_comm s b] using hcvx
  have hsum_b : ∑ a : α, (h a - lo) = (Fintype.card α : ℝ) * p := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [p]
  have havg_b : (∑ a : α, Real.exp (s * (h a - lo))) / (Fintype.card α : ℝ) ≤
      1 - p + p * Real.exp s := by
    rw [div_le_iff₀ hN_pos]
    calc ∑ a : α, Real.exp (s * (h a - lo))
        ≤ ∑ a : α, (1 - (h a - lo) + (h a - lo) * Real.exp s) :=
          Finset.sum_le_sum fun a _ => hconv a
      _ = (Fintype.card α : ℝ) - ∑ a : α, (h a - lo) + (∑ a : α, (h a - lo)) * Real.exp s := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
      _ = (1 - p + p * Real.exp s) * (Fintype.card α : ℝ) := by
          rw [hsum_b]; ring
  have hshift : (∑ a : α, Real.exp (s * h a)) / (Fintype.card α : ℝ) =
      ((∑ a : α, Real.exp (s * (h a - lo))) / (Fintype.card α : ℝ)) * Real.exp (-s * p) := by
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Real.exp_add]
    congr 1; simp [p]; ring
  rw [hshift]
  exact (mul_le_mul_of_nonneg_right havg_b (le_of_lt (Real.exp_pos _))).trans
    (hoeffding_cgf_bound hp0 hp1 hs)

private theorem mcdiarmid_mgf {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    ∀ (m : ℕ) (f : (Fin m → Ω) → ℝ),
      (∀ (k : Fin m) (x y : Fin m → Ω), (∀ j ≠ k, x j = y j) → |f x - f y| ≤ 1) →
      ∀ {s : ℝ}, 0 ≤ s →
        let μ := (∑ x : Fin m → Ω, f x) / (Fintype.card (Fin m → Ω) : ℝ)
        (∑ x : Fin m → Ω, Real.exp (s * (μ - f x))) / (Fintype.card (Fin m → Ω) : ℝ) ≤
          Real.exp ((m : ℝ) * s ^ 2 / 8)
  | 0, f, _, s, _ => by
    dsimp only
    have hcard : Fintype.card (Fin 0 → Ω) = 1 := by simp
    have hμ : (∑ x : Fin 0 → Ω, f x) / (Fintype.card (Fin 0 → Ω) : ℝ) = f default := by
      rw [hcard, Nat.cast_one, div_one, Fintype.sum_unique]
    rw [hμ, hcard, Nat.cast_one, div_one, Fintype.sum_unique]
    simp
  | m + 1, f, hlip, s, hs => by
    dsimp only
    let e : (Fin (m + 1) → Ω) ≃ Ω × (Fin m → Ω) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, y⟩ => by
          ext
          · simp
          · simp }
    let g : (Fin m → Ω) → ℝ := fun y =>
      (∑ a : Ω, f (Fin.cons a y)) / (Fintype.card Ω : ℝ)
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
    have hcard_prod : (Fintype.card (Fin (m + 1) → Ω) : ℝ) =
        (Fintype.card Ω : ℝ) * (Fintype.card (Fin m → Ω) : ℝ) := by
      rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; rfl
    have hμ_eq : (∑ x : Fin (m + 1) → Ω, f x) / (Fintype.card (Fin (m + 1) → Ω) : ℝ) =
        (∑ y : Fin m → Ω, g y) / (Fintype.card (Fin m → Ω) : ℝ) := by
      have hsum : ∑ x : Fin (m + 1) → Ω, f x = ∑ y : Fin m → Ω, ∑ a : Ω, f (Fin.cons a y) := by
        rw [← Equiv.sum_comp e.symm]
        rw [Fintype.sum_prod_type_right]
        rfl
      rw [hsum, hcard_prod]
      simp only [g, div_eq_mul_inv, ← Finset.sum_mul]
      field_simp [ne_of_gt hΩ_pos]
    have hglip : ∀ (k : Fin m) (y₁ y₂ : Fin m → Ω), (∀ j ≠ k, y₁ j = y₂ j) → |g y₁ - g y₂| ≤ 1 := by
      intro k y₁ y₂ hy
      simp only [g, ← sub_div, abs_div, abs_of_pos hΩ_pos, div_le_iff₀ hΩ_pos, one_mul,
        ← Finset.sum_sub_distrib]
      calc |∑ a : Ω, (f (Fin.cons a y₁) - f (Fin.cons a y₂))|
          ≤ ∑ a : Ω, |f (Fin.cons a y₁) - f (Fin.cons a y₂)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Ω, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => hlip k.succ (Fin.cons a y₁) (Fin.cons a y₂) ?_
            intro j
            refine Fin.cases ?_ ?_ j
            · intro _; simp
            · intro i hj
              simp only [Fin.cons_succ]
              exact hy i (fun h => hj (congrArg Fin.succ h))
        _ = (Fintype.card Ω : ℝ) := by simp
    set μ := (∑ y : Fin m → Ω, g y) / (Fintype.card (Fin m → Ω) : ℝ)
    rw [hμ_eq]
    have hsum_exp : ∑ x : Fin (m + 1) → Ω, Real.exp (s * (μ - f x)) =
        ∑ y : Fin m → Ω, Real.exp (s * (μ - g y)) *
          ∑ a : Ω, Real.exp (s * (g y - f (Fin.cons a y))) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Real.exp_add]
      congr 1; simp [e]; ring
    have hinner : ∀ y : Fin m → Ω,
        (∑ a : Ω, Real.exp (s * (g y - f (Fin.cons a y)))) / (Fintype.card Ω : ℝ) ≤
          Real.exp (s ^ 2 / 8) := by
      intro y
      let hy : Ω → ℝ := fun a => g y - f (Fin.cons a y)
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ hy Finset.univ_nonempty
      refine hoeffding_finite_avg hy (hy a₀) ?_ (fun a => ha₀ a (Finset.mem_univ a)) ?_ hs
      · simp only [hy, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, g]
        field_simp [ne_of_gt hΩ_pos]; ring
      · intro a
        have hdiff : |f (Fin.cons a₀ y) - f (Fin.cons a y)| ≤ 1 := by
          refine hlip 0 (Fin.cons a₀ y) (Fin.cons a y) ?_
          intro j
          refine Fin.cases ?_ ?_ j
          · intro hj; exact absurd rfl hj
          · intro i _; simp
        have hle := (abs_le.mp hdiff).2
        simp only [hy]; linarith
    have hih := mcdiarmid_mgf m g hglip hs
    rw [hsum_exp, hcard_prod]
    calc (∑ y : Fin m → Ω, Real.exp (s * (μ - g y)) *
            ∑ a : Ω, Real.exp (s * (g y - f (Fin.cons a y)))) /
          ((Fintype.card Ω : ℝ) * (Fintype.card (Fin m → Ω) : ℝ))
        = (∑ y : Fin m → Ω, Real.exp (s * (μ - g y)) *
            ((∑ a : Ω, Real.exp (s * (g y - f (Fin.cons a y)))) / (Fintype.card Ω : ℝ))) /
          (Fintype.card (Fin m → Ω) : ℝ) := by
          rw [div_mul_eq_div_div]
          congr 1
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by rw [div_eq_mul_inv]; ring
      _ ≤ (∑ y : Fin m → Ω, Real.exp (s * (μ - g y)) * Real.exp (s ^ 2 / 8)) /
          (Fintype.card (Fin m → Ω) : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hinner y) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (s ^ 2 / 8) *
          ((∑ y : Fin m → Ω, Real.exp (s * (μ - g y))) / (Fintype.card (Fin m → Ω) : ℝ)) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ Real.exp (s ^ 2 / 8) * Real.exp ((m : ℝ) * s ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hih (le_of_lt (Real.exp_pos _))
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * s ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem minViol_lip {n m : ℕ} (k : Fin m) (x y : Fin m → RepClause n)
    (hxy : ∀ j ≠ k, x j = y j) :
    |(minViol x : ℝ) - (minViol y : ℝ)| ≤ 1 := by
  have h1 : ∀ u v : Fin m → RepClause n, (∀ j ≠ k, u j = v j) → minViol u ≤ minViol v + 1 := by
    intro u v huv
    obtain ⟨σ, hσ⟩ := exists_minViol v
    have hfv : formulaViol u σ ≤ formulaViol v σ + 1 := by
      unfold formulaViol
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ j ∈ Finset.univ.erase k, violRep (u j) σ =
          ∑ j ∈ Finset.univ.erase k, violRep (v j) σ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [huv j (Finset.ne_of_mem_erase hj)]
      rw [hrest]
      have hle1 : violRep (u k) σ ≤ 1 := by unfold violRep; split_ifs <;> omega
      omega
    exact (minViol_le u σ).trans (hfv.trans (by omega))
  have hab : minViol x ≤ minViol y + 1 := h1 x y hxy
  have hba : minViol y ≤ minViol x + 1 := h1 y x (fun j hj => (hxy j hj).symm)
  have hab_r : (minViol x : ℝ) ≤ (minViol y : ℝ) + 1 := by exact_mod_cast hab
  have hba_r : (minViol y : ℝ) ≤ (minViol x : ℝ) + 1 := by exact_mod_cast hba
  rw [abs_le]
  constructor <;> linarith

public theorem repSatProb_le_exp_neg_sq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    repSatProb n m ≤ Real.exp (-2 * (avgMinViol n m) ^ 2 / (m : ℝ)) := by
  have : Nonempty (RepClause n) := ⟨(fun _ => ⟨0, hn⟩, fun _ => false)⟩
  set μ := avgMinViol n m
  have hμ_nn : 0 ≤ μ := by
    unfold μ avgMinViol
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set s : ℝ := 4 * μ / (m : ℝ)
  have hs : 0 ≤ s := by positivity
  have hmgf := mcdiarmid_mgf m (fun F : Fin m → RepClause n => (minViol F : ℝ))
    (fun k x y hxy => minViol_lip k x y hxy) hs
  have hmarkov : repSatProb n m * Real.exp (s * μ) ≤
      (∑ F : Fin m → RepClause n, Real.exp (s * (μ - (minViol F : ℝ)))) /
        (Fintype.card (Fin m → RepClause n) : ℝ) := by
    unfold repSatProb
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ((Finset.univ.filter fun F : Fin m → RepClause n => minViol F = 0).card : ℝ) *
          Real.exp (s * μ)
        = ∑ F ∈ Finset.univ.filter (fun F : Fin m → RepClause n => minViol F = 0),
            Real.exp (s * (μ - (minViol F : ℝ))) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun F hF => ?_
          have h0 : minViol F = 0 := (Finset.mem_filter.mp hF).2
          simp [h0]
      _ ≤ ∑ F : Fin m → RepClause n, Real.exp (s * (μ - (minViol F : ℝ))) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun _ => le_of_lt (Real.exp_pos _)
  have hcomb : repSatProb n m * Real.exp (s * μ) ≤ Real.exp ((m : ℝ) * s ^ 2 / 8) :=
    hmarkov.trans hmgf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc repSatProb n m
      = repSatProb n m * Real.exp (s * μ) * Real.exp (-(s * μ)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp ((m : ℝ) * s ^ 2 / 8) * Real.exp (-(s * μ)) :=
        mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-2 * μ ^ 2 / (m : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        simp only [s]
        field_simp [ne_of_gt hm_pos]
        ring


public noncomputable def optClauseWeight (n : ℕ) (p : ℝ) : Option (RepClause n) → ℝ
  | none => 1 - p
  | some _ => p / (Fintype.card (RepClause n) : ℝ)

public theorem optClauseWeight_none (n : ℕ) (p : ℝ) :
    optClauseWeight n p none = 1 - p := by rfl

public theorem optClauseWeight_some (n : ℕ) (p : ℝ) (c : RepClause n) :
    optClauseWeight n p (some c) = p / (Fintype.card (RepClause n) : ℝ) := by rfl

public def optFormulaViol {n N : ℕ} (ω : Fin N → Option (RepClause n)) (σ : Fin n → Bool) : ℕ :=
  ∑ j : Fin N, match ω j with | none => 0 | some c => violRep c σ

public theorem optFormulaViol_def {n N : ℕ} (ω : Fin N → Option (RepClause n)) (σ : Fin n → Bool) :
    optFormulaViol ω σ = ∑ j : Fin N, match ω j with | none => 0 | some c => violRep c σ := by rfl

public def optMinViol {n N : ℕ} (ω : Fin N → Option (RepClause n)) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (optFormulaViol ω)

public theorem optMinViol_def {n N : ℕ} (ω : Fin N → Option (RepClause n)) :
    optMinViol ω = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (optFormulaViol ω) := by rfl

public noncomputable def optAvgMinViol (n N : ℕ) (p : ℝ) : ℝ :=
  ∑ ω : Fin N → Option (RepClause n),
    (∏ j : Fin N, optClauseWeight n p (ω j)) * (optMinViol ω : ℝ)

public theorem optAvgMinViol_def (n N : ℕ) (p : ℝ) :
    optAvgMinViol n N p = ∑ ω : Fin N → Option (RepClause n),
      (∏ j : Fin N, optClauseWeight n p (ω j)) * (optMinViol ω : ℝ) := by rfl

private theorem avgMinViol_mono_step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    avgMinViol n k ≤ avgMinViol n (k + 1) ∧ avgMinViol n (k + 1) ≤ avgMinViol n k + 1 := by
  have : Nonempty (RepClause n) := ⟨(fun _ => ⟨0, hn⟩, fun _ => false)⟩
  let e : (Fin (k + 1) → RepClause n) ≃ RepClause n × (Fin k → RepClause n) :=
    { toFun := fun F => (F 0, fun j => F j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun F => by funext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨c, F⟩ => by ext <;> simp }
  have hpt : ∀ (c : RepClause n) (F : Fin k → RepClause n),
      minViol F ≤ minViol (Fin.cons c F) ∧ minViol (Fin.cons c F) ≤ minViol F + 1 := by
    intro c F
    constructor
    · obtain ⟨σ, hσ⟩ := exists_minViol (Fin.cons c F)
      have hle : formulaViol F σ ≤ formulaViol (Fin.cons c F) σ := by
        unfold formulaViol
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      exact (minViol_le F σ).trans (hle.trans_eq hσ)
    · obtain ⟨σ, hσ⟩ := exists_minViol F
      have hle : formulaViol (Fin.cons c F) σ ≤ formulaViol F σ + 1 := by
        unfold formulaViol
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have : violRep c σ ≤ 1 := by unfold violRep; split_ifs <;> omega
        omega
      exact (minViol_le (Fin.cons c F) σ).trans (hle.trans (by omega))
  have hcard : (Fintype.card (Fin (k + 1) → RepClause n) : ℝ) =
      (Fintype.card (RepClause n) : ℝ) * (Fintype.card (Fin k → RepClause n) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; rfl
  have hR_pos : (0 : ℝ) < (Fintype.card (RepClause n) : ℝ) := by positivity
  have hF_pos : (0 : ℝ) < (Fintype.card (Fin k → RepClause n) : ℝ) := by positivity
  have hsum : ∑ F : Fin (k + 1) → RepClause n, (minViol F : ℝ) =
      ∑ c : RepClause n, ∑ F : Fin k → RepClause n, (minViol (Fin.cons c F) : ℝ) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]; rfl
  unfold avgMinViol
  rw [hsum, hcard]
  constructor
  · rw [le_div_iff₀ (mul_pos hR_pos hF_pos)]
    calc ((∑ F : Fin k → RepClause n, (minViol F : ℝ)) /
            (Fintype.card (Fin k → RepClause n) : ℝ)) *
          ((Fintype.card (RepClause n) : ℝ) * (Fintype.card (Fin k → RepClause n) : ℝ))
        = ∑ _c : RepClause n, ∑ F : Fin k → RepClause n, (minViol F : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [ne_of_gt hF_pos]
      _ ≤ ∑ c : RepClause n, ∑ F : Fin k → RepClause n, (minViol (Fin.cons c F) : ℝ) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun F _ => by
            exact_mod_cast (hpt c F).1
  · rw [div_le_iff₀ (mul_pos hR_pos hF_pos)]
    calc ∑ c : RepClause n, ∑ F : Fin k → RepClause n, (minViol (Fin.cons c F) : ℝ)
        ≤ ∑ _c : RepClause n, ∑ F : Fin k → RepClause n, ((minViol F : ℝ) + 1) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun F _ => by
            exact_mod_cast (hpt c F).2
      _ = ((∑ F : Fin k → RepClause n, (minViol F : ℝ)) /
            (Fintype.card (Fin k → RepClause n) : ℝ) + 1) *
          ((Fintype.card (RepClause n) : ℝ) * (Fintype.card (Fin k → RepClause n) : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
          field_simp [ne_of_gt hF_pos]

private theorem avgMinViol_le_add_abs {n m : ℕ} (hn : 0 < n) {t : ℝ} (hm : t ≤ (m : ℝ)) (k : ℕ) :
    avgMinViol n k ≤ avgMinViol n m + |(k : ℝ) - t| := by
  have hmono : ∀ a b : ℕ, a ≤ b → avgMinViol n a ≤ avgMinViol n b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (avgMinViol_mono_step hn _).1
  have hlip : ∀ a d : ℕ, avgMinViol n (a + d) ≤ avgMinViol n a + (d : ℝ) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := (avgMinViol_mono_step hn (a + d)).2
      rw [← Nat.add_assoc]
      push_cast; linarith
  by_cases hkm : k ≤ m
  · have := hmono k m hkm
    have := abs_nonneg ((k : ℝ) - t)
    linarith
  · have hmk : m ≤ k := by omega
    have hdiff := hlip m (k - m)
    rw [Nat.add_sub_cancel' hmk] at hdiff
    have hsub : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
    rw [hsub] at hdiff
    have habs : (k : ℝ) - t ≤ |(k : ℝ) - t| := le_abs_self _
    linarith

private theorem bernoulli_abs_dev_le_sqrt (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Fin N → Bool,
      (∏ j : Fin N, if b j then p else 1 - p) *
        |(∑ j : Fin N, if b j then (1 : ℝ) else 0) - (N : ℝ) * p| ≤
      Real.sqrt ((N : ℝ) * p) := by
  let w : (Fin N → Bool) → ℝ := fun b => ∏ j : Fin N, if b j then p else 1 - p
  let K : (Fin N → Bool) → ℝ := fun b => ∑ j : Fin N, if b j then (1 : ℝ) else 0
  have hw_nn : ∀ b, 0 ≤ w b := fun b =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
  have hw_sum : ∑ b : Fin N → Bool, w b = 1 := by
    change ∑ b : Fin N → Bool, ∏ j : Fin N, (if b j then p else 1 - p) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Bool) => if x then p else 1 - p)]
    refine Finset.prod_eq_one fun j _ => ?_
    simp
  have hvar : ∑ b : Fin N → Bool, w b * (K b - (N : ℝ) * p) ^ 2 = (N : ℝ) * p * (1 - p) := by
    let d : Fin N → Bool → ℝ := fun _ x => (if x then (1 : ℝ) else 0) - p
    have hKd : ∀ b, K b - (N : ℝ) * p = ∑ j : Fin N, d j (b j) := by
      intro b
      simp only [K, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hexp : ∀ b, w b * (K b - (N : ℝ) * p) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, w b * (d i (b i) * d j (b j)) := by
      intro b
      rw [hKd b, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hdiag : ∀ i : Fin N,
        ∑ b : Fin N → Bool, ∑ j : Fin N, w b * (d i (b i) * d j (b j)) = p * (1 - p) := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin N,
          ∑ b : Fin N → Bool, w b * (d i (b i) * d j (b j)) =
            if j = i then p * (1 - p) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          have hprod : ∀ b : Fin N → Bool,
              w b * (d j (b j) * d j (b j)) =
                ∏ k : Fin N, if k = j then (if b k then p else 1 - p) * (d j (b k) * d j (b k))
                  else (if b k then p else 1 - p) := by
            intro b
            unfold w
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
            simp only [↓reduceIte]
            have hr : ∏ k ∈ Finset.univ.erase j,
                (if k = j then (if b k then p else 1 - p) * (d j (b k) * d j (b k))
                  else (if b k then p else 1 - p)) =
                ∏ k ∈ Finset.univ.erase j, (if b k then p else 1 - p) := by
              refine Finset.prod_congr rfl fun k hk => ?_
              simp [Finset.ne_of_mem_erase hk]
            rw [hr]; ring
          simp_rw [hprod]
          rw [← Fintype.prod_sum (fun (k : Fin N) (x : Bool) =>
            if k = j then (if x then p else 1 - p) * (d j x * d j x) else (if x then p else 1 - p))]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          have hrest : ∏ k ∈ Finset.univ.erase j,
              ∑ x : Bool, (if k = j then (if x then p else 1 - p) * (d j x * d j x)
                else (if x then p else 1 - p)) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            simp [Finset.ne_of_mem_erase hk]
          rw [hrest, mul_one]
          simp [d]; ring
        · simp only [hji, ↓reduceIte]
          have hprod : ∀ b : Fin N → Bool,
              w b * (d i (b i) * d j (b j)) =
                ∏ k : Fin N,
                  if k = i then (if b k then p else 1 - p) * d i (b k)
                  else if k = j then (if b k then p else 1 - p) * d j (b k)
                  else (if b k then p else 1 - p) := by
            intro b
            unfold w
            have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ hj_mem]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ hj_mem]
            simp only [↓reduceIte, hji]
            have hr : ∏ k ∈ (Finset.univ.erase i).erase j,
                (if k = i then (if b k then p else 1 - p) * d i (b k)
                  else if k = j then (if b k then p else 1 - p) * d j (b k)
                  else (if b k then p else 1 - p)) =
                ∏ k ∈ (Finset.univ.erase i).erase j, (if b k then p else 1 - p) := by
              refine Finset.prod_congr rfl fun k hk => ?_
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              simp [hki, hkj]
            rw [hr]; ring
          simp_rw [hprod]
          rw [← Fintype.prod_sum (fun (k : Fin N) (x : Bool) =>
            if k = i then (if x then p else 1 - p) * d i x
            else if k = j then (if x then p else 1 - p) * d j x
            else (if x then p else 1 - p))]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [d]; ring
      simp_rw [hterm]
      simp
    simp_rw [hdiag]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
    (fun b => Real.sqrt (w b)) (fun b => Real.sqrt (w b) * |K b - (N : ℝ) * p|)
  have h1 : ∑ b : Fin N → Bool, Real.sqrt (w b) * (Real.sqrt (w b) * |K b - (N : ℝ) * p|) =
      ∑ b : Fin N → Bool, w b * |K b - (N : ℝ) * p| := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw_nn b)]
  have h2 : ∑ b : Fin N → Bool, (Real.sqrt (w b)) ^ 2 = 1 := by
    rw [← hw_sum]
    refine Finset.sum_congr rfl fun b _ => Real.sq_sqrt (hw_nn b)
  have h3 : ∑ b : Fin N → Bool, (Real.sqrt (w b) * |K b - (N : ℝ) * p|) ^ 2 =
      (N : ℝ) * p * (1 - p) := by
    rw [← hvar]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw_nn b), sq_abs]
  rw [h1, h2, h3, one_mul] at hcs
  have hle_np : (N : ℝ) * p * (1 - p) ≤ (N : ℝ) * p := by
    have hnp : 0 ≤ (N : ℝ) * p := mul_nonneg (Nat.cast_nonneg N) hp0
    nlinarith
  have hsq : (∑ b : Fin N → Bool, w b * |K b - (N : ℝ) * p|) ^ 2 ≤ (N : ℝ) * p := hcs.trans hle_np
  exact Real.le_sqrt_of_sq_le hsq

public theorem optAvgMinViol_le_avgMinViol_add_sqrt {n N m : ℕ} {p : ℝ}
    (hn : 0 < n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : (N : ℝ) * p ≤ (m : ℝ)) :
    optAvgMinViol n N p ≤ avgMinViol n m + Real.sqrt ((N : ℝ) * p) := by
  have : Nonempty (RepClause n) := ⟨(fun _ => ⟨0, hn⟩, fun _ => false)⟩
  let mask : (Fin N → Option (RepClause n)) → (Fin N → Bool) := fun ω j => (ω j).isSome
  have hpart : optAvgMinViol n N p =
      ∑ b : Fin N → Bool,
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Option (RepClause n) => mask ω = b),
          (∏ j : Fin N, optClauseWeight n p (ω j)) * (optMinViol ω : ℝ) := by
    unfold optAvgMinViol
    rw [← Finset.sum_fiberwise_of_maps_to (g := mask) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  have hfiber : ∀ b : Fin N → Bool,
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Option (RepClause n) => mask ω = b),
        (∏ j : Fin N, optClauseWeight n p (ω j)) * (optMinViol ω : ℝ) =
      (∏ j : Fin N, if b j then p else 1 - p) *
        avgMinViol n (Finset.univ.filter (fun j : Fin N => b j = true)).card := by
    intro b
    set S := Finset.univ.filter (fun j : Fin N => b j = true)
    set k := S.card
    let eS := S.orderIsoOfFin rfl
    let fiberEquiv : (Fin k → RepClause n) ≃
        { ω : Fin N → Option (RepClause n) // mask ω = b } :=
      { toFun := fun F =>
          ⟨fun j => if hj : j ∈ S then some (F (eS.symm ⟨j, hj⟩)) else none, by
            funext j
            by_cases hj : j ∈ S
            · have hb : b j = true := (Finset.mem_filter.mp hj).2
              simp [mask, hj, hb]
            · have hb : b j = false := by
                have := (Finset.mem_filter.not.mp hj)
                simp only [Finset.mem_univ, true_and] at this
                cases hbj : b j <;> simp_all
              simp [mask, hj, hb]⟩
        invFun := fun ω i =>
          match h : ω.1 (eS i).1 with
          | some c => c
          | none =>
            False.elim (by
              have hmem : (eS i).1 ∈ S := (eS i).2
              have hb : b (eS i).1 = true := (Finset.mem_filter.mp hmem).2
              have hm' := congrFun ω.2 (eS i).1
              simp [mask, h, hb] at hm')
        left_inv := fun F => by
          funext i
          have hmem : (eS i).1 ∈ S := (eS i).2
          dsimp only
          split
          · rename_i c hc
            simp only [hmem, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply] at hc
            exact Option.some.inj hc.symm
          · rename_i hnone
            simp only [hmem, ↓reduceDIte] at hnone
            exact absurd hnone (by simp)
        right_inv := fun ω => by
          apply Subtype.ext
          funext j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceDIte]
            have hb : b j = true := (Finset.mem_filter.mp hj).2
            have hm' := congrFun ω.2 j
            simp only [mask, hb] at hm'
            cases hωj : ω.1 j with
            | none => simp [hωj] at hm'
            | some c =>
              have hback : (eS (eS.symm ⟨j, hj⟩)).1 = j :=
                congrArg Subtype.val (eS.apply_symm_apply ⟨j, hj⟩)
              congr 1
              split
              · rename_i c' hc'
                rw [hback, hωj] at hc'
                exact Option.some.inj hc'.symm
              · rename_i hnone
                rw [hback, hωj] at hnone
                exact absurd hnone (by simp)
          · simp only [hj, ↓reduceDIte]
            have hb : b j = false := by
              have := (Finset.mem_filter.not.mp hj)
              simp only [Finset.mem_univ, true_and] at this
              cases hbj : b j <;> simp_all
            have hm' := congrFun ω.2 j
            simp only [mask, hb] at hm'
            cases hωj : ω.1 j with
            | none => rfl
            | some c => simp [hωj] at hm' }
    have hsum_eq :
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Option (RepClause n) => mask ω = b),
          (∏ j : Fin N, optClauseWeight n p (ω j)) * (optMinViol ω : ℝ) =
        ∑ F : Fin k → RepClause n,
          (∏ j : Fin N, optClauseWeight n p ((fiberEquiv F).1 j)) *
            (optMinViol (fiberEquiv F).1 : ℝ) := by
      refine (Finset.sum_bij (fun F _ => (fiberEquiv F).1) ?_ ?_ ?_ ?_).symm
      · intro F _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fiberEquiv F).2⟩
      · intro F₁ _ F₂ _ h; exact fiberEquiv.injective (Subtype.ext h)
      · intro ω hω
        refine ⟨fiberEquiv.symm ⟨ω, (Finset.mem_filter.mp hω).2⟩, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val (fiberEquiv.apply_symm_apply ⟨ω, (Finset.mem_filter.mp hω).2⟩)
      · intro _ _; rfl
    rw [hsum_eq]
    have hwt : ∀ F : Fin k → RepClause n,
        ∏ j : Fin N, optClauseWeight n p ((fiberEquiv F).1 j) =
          (∏ j : Fin N, if b j then p else 1 - p) / (Fintype.card (Fin k → RepClause n) : ℝ) := by
      intro F
      have hprod : ∏ j : Fin N, optClauseWeight n p ((fiberEquiv F).1 j) =
          ∏ j : Fin N, (if b j then p else 1 - p) *
            (if b j then ((Fintype.card (RepClause n) : ℝ)⁻¹) else 1) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S
        · have hb : b j = true := (Finset.mem_filter.mp hj).2
          simp [fiberEquiv, hj, hb, optClauseWeight, div_eq_mul_inv]
        · have hb : b j = false := by
            have := (Finset.mem_filter.not.mp hj)
            simp only [Finset.mem_univ, true_and] at this
            cases hbj : b j <;> simp_all
          simp [fiberEquiv, hj, hb, optClauseWeight]
      rw [hprod, Finset.prod_mul_distrib]
      have hinv : ∏ j : Fin N, (if b j then ((Fintype.card (RepClause n) : ℝ)⁻¹) else 1) =
          ((Fintype.card (Fin k → RepClause n) : ℝ))⁻¹ := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Fintype.card_fun, Fintype.card_fin]
        have hSc : (Finset.univ.filter (fun j : Fin N => b j = true)).card = k := rfl
        rw [hSc]
        push_cast
        rw [inv_pow]
      rw [hinv, div_eq_mul_inv]
    have hmv : ∀ F : Fin k → RepClause n, optMinViol (fiberEquiv F).1 = minViol F := by
      intro F
      unfold optMinViol minViol
      congr 1
      funext σ
      unfold optFormulaViol formulaViol
      have hsplit : ∑ j : Fin N,
          (match (fiberEquiv F).1 j with | none => 0 | some c => violRep c σ) =
          ∑ j ∈ S, (match (fiberEquiv F).1 j with | none => 0 | some c => violRep c σ) := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
        simp [fiberEquiv, hj]
      rw [hsplit, ← Finset.sum_attach S]
      rw [Finset.attach_eq_univ, ← Equiv.sum_comp eS.toEquiv]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : (eS i).1 ∈ S := (eS i).2
      simp [fiberEquiv, hmem]
    simp_rw [hwt, hmv, div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
    unfold avgMinViol
    rw [div_eq_mul_inv]
    ring
  simp_rw [hfiber]
  have hw_nn : ∀ b : Fin N → Bool, 0 ≤ ∏ j : Fin N, (if b j then p else 1 - p) := fun b =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
  have hw_sum : (∑ b : Fin N → Bool, ∏ j : Fin N, (if b j then p else 1 - p)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Bool) => if x then p else 1 - p)]
    refine Finset.prod_eq_one fun _ _ => by simp
  have hcard_eq : ∀ b : Fin N → Bool,
      ((Finset.univ.filter (fun j : Fin N => b j = true)).card : ℝ) =
        ∑ j : Fin N, if b j then (1 : ℝ) else 0 := by
    intro b
    rw [Finset.sum_boole]
  calc ∑ b : Fin N → Bool,
        (∏ j : Fin N, if b j then p else 1 - p) *
          avgMinViol n (Finset.univ.filter (fun j : Fin N => b j = true)).card
      ≤ ∑ b : Fin N → Bool,
        (∏ j : Fin N, if b j then p else 1 - p) *
          (avgMinViol n m +
            |((Finset.univ.filter (fun j : Fin N => b j = true)).card : ℝ) - (N : ℝ) * p|) :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (avgMinViol_le_add_abs hn hm _) (hw_nn b)
    _ = avgMinViol n m * (∑ b : Fin N → Bool, ∏ j : Fin N, if b j then p else 1 - p) +
        ∑ b : Fin N → Bool,
          (∏ j : Fin N, if b j then p else 1 - p) *
            |(∑ j : Fin N, if b j then (1 : ℝ) else 0) - (N : ℝ) * p| := by
        simp_rw [mul_add, hcard_eq]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm]
    _ ≤ avgMinViol n m + Real.sqrt ((N : ℝ) * p) := by
        rw [hw_sum, mul_one]
        linarith [bernoulli_abs_dev_le_sqrt N hp0 hp1]

end Constant52a
