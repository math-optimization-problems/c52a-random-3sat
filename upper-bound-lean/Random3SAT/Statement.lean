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

namespace Constant52a

abbrev Clause3 (n : ℕ) : Type :=
  { c : (Fin 3 → Fin n) × (Fin 3 → Bool) // c.1 0 < c.1 1 ∧ c.1 1 < c.1 2 }

def evalClause3 {n : ℕ} (c : Clause3 n) (σ : Fin n → Bool) : Bool :=
  (σ (c.1.1 0) == c.1.2 0) || (σ (c.1.1 1) == c.1.2 1) || (σ (c.1.1 2) == c.1.2 2)

def isSatisfiable {n m : ℕ} (F : Fin m → Clause3 n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ j : Fin m, evalClause3 (F j) σ = true

instance decidableIsSatisfiable (n m : ℕ) (F : Fin m → Clause3 n) :
    Decidable (isSatisfiable F) :=
  Fintype.decidableExistsFintype

noncomputable def satProb (n m : ℕ) : ℝ :=
  ((Finset.univ.filter fun F : Fin m → Clause3 n => isSatisfiable F).card : ℝ) /
    (Fintype.card (Fin m → Clause3 n) : ℝ)

noncomputable def C52aUpperThreshold : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ Filter.Tendsto (fun n : ℕ => satProb n ⌊r * (n : ℝ)⌋₊) Filter.atTop (nhds 0) }

end Constant52a
