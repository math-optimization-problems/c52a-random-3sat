module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Random3SAT.MomentBound

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum


namespace Constant52a


private def uList : List ℕ := [39, 126, 238, 328, 403, 512, 560, 734, 817, 954]
private def wList : List ℕ := [149, 111, 103, 99, 93, 88, 87, 93, 116, 61]

private def uNat (i : ℕ) : ℕ := uList.getD i 0
private def wNat (i : ℕ) : ℕ := wList.getD i 0

public noncomputable def uCert (a : Fin 10) : ℝ := (uNat a.1 : ℝ) / 1000
public noncomputable def piCert (a : Fin 10) : ℝ := (wNat a.1 : ℝ) / 1000

public theorem uCert_nonneg (a : Fin 10) : 0 ≤ uCert a := by
  unfold uCert; positivity

public theorem uCert_le_one (a : Fin 10) : uCert a ≤ 1 := by
  fin_cases a <;> norm_num [uCert, uNat, uList]

public theorem piCert_nonneg (a : Fin 10) : 0 ≤ piCert a := by
  unfold piCert; positivity

public theorem piCert_sum : ∑ a : Fin 10, piCert a = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [piCert, wNat, wList]


private def B1 : ℕ := 224
private def S1 : ℕ := 1 <<< B1
private def B2 : ℕ := 56
private def S2 : ℕ := 1 <<< B2
private def ALPHA_NUM : ℕ := 426698
private def ALPHA_DEN : ℕ := 100000
private def M_CERT : ℕ := 180

private def divCeil (a b : ℕ) : ℕ := ((b - 1) + a) / b
private def mulLo1 (a b : ℕ) : ℕ := (a * b) >>> B1
private def mulHi1 (a b : ℕ) : ℕ := ((S1 - 1) + a * b) >>> B1
private def mulHi2 (a b : ℕ) : ℕ := ((S2 - 1) + a * b) >>> B2

private def expPairLoop (zLo zHi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, _, tHi, accLo, accHi => (accLo, accHi, tHi)
  | fuel + 1, k, tLo, tHi, accLo, accHi =>
    let k1 := 2 * k + 1
    let k2 := 2 * k + 2
    let t1Lo := (mulLo1 tLo zLo) / k1
    let t1Hi := divCeil (mulHi1 tHi zHi) k1
    let t2Lo := (mulLo1 t1Lo zLo) / k2
    let t2Hi := divCeil (mulHi1 t1Hi zHi) k2
    expPairLoop zLo zHi fuel (k + 1) t2Lo t2Hi (accLo + t2Lo - t1Hi) (accHi + t2Hi - t1Lo)

private def sqIter1 : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi => sqIter1 n (mulLo1 lo lo) (mulHi1 hi hi)

private def expNegIvFinish (zHi : ℕ) (res : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let (lo0, hi, tEnd) := res
  let rem := divCeil (mulHi1 tEnd zHi) 23
  sqIter1 12 (lo0 - rem) hi

private def expNegIv (xLo xHi : ℕ) : ℕ × ℕ :=
  let zLo := xLo >>> 12
  let zHi := (4095 + xHi) >>> 12
  expNegIvFinish zHi (expPairLoop zLo zHi 11 0 S1 S1 S1 S1)

private def symPairsAux : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | a :: rest =>
    let diag :=
      let ua := uNat a; let wa := wNat a; let num := 1000000 - ua * ua
      (wa * wa, (num * S1) / 1000000, divCeil (num * S1) 1000000)
    let off := rest.map fun b =>
      let ua := uNat a; let ub := uNat b; let wa := wNat a; let wb := wNat b
      let num := 1000000 - ua * ub
      (2 * wa * wb, (num * S1) / 1000000, divCeil (num * S1) 1000000)
    diag :: off ++ symPairsAux rest

private def pairsData : List (ℕ × ℕ × ℕ) := symPairsAux (List.range 10)

private def zipDot : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ
  | (w, _, _) :: ps, x :: xs, acc => zipDot ps xs (acc + w * x)
  | _, _, acc => acc

private def zipMulLo : List (ℕ × ℕ × ℕ) → List ℕ → List ℕ → List ℕ
  | (_, bl, _) :: ps, x :: xs, acc => zipMulLo ps xs (mulLo1 x bl :: acc)
  | _, _, acc => acc.reverse

private def zipMulHi : List (ℕ × ℕ × ℕ) → List ℕ → List ℕ → List ℕ
  | (_, _, bh) :: ps, x :: xs, acc => zipMulHi ps xs (mulHi1 x bh :: acc)
  | _, _, acc => acc.reverse

private def buildEpiLoop (ps : List (ℕ × ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, _, accLo, accHi => (accLo.reverse, accHi.reverse)
  | fuel + 1, pLo, pHi, accLo, accHi =>
    let muLo := (zipDot ps pLo 0) / 1000000
    let muHi := divCeil (zipDot ps pHi 0) 1000000
    let xLo := ((S1 - muHi) * 3 * ALPHA_NUM) / (2 * ALPHA_DEN)
    let xHi := divCeil ((S1 - muLo) * 3 * ALPHA_NUM) (2 * ALPHA_DEN)
    let (el, eh) := expNegIv xLo xHi
    buildEpiLoop ps fuel (zipMulLo ps pLo []) (zipMulHi ps pHi []) (el :: accLo) (eh :: accHi)

private def fwdDiffAux : List ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | a :: b :: rs, c :: d :: ts, accLo, accHi =>
    fwdDiffAux (b :: rs) (d :: ts) ((a - d) :: accLo) ((c - b) :: accHi)
  | _, _, accLo, accHi => (accLo.reverse, accHi.reverse)

private def varMagLoop : ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | fuel + 1, m, rLo, rHi, lyLo, acc =>
    let (nLo, nHi) := fwdDiffAux rLo rHi [] []
    let mmLo := match nLo with | x :: _ => x | [] => 0
    let nLyLo := mulLo1 lyLo (S1 - (S1 >>> 34))
    let term := (mulLo1 nLyLo (mulLo1 mmLo mmLo)) / m
    varMagLoop fuel (m + 1) nLo nHi nLyLo (acc + term)

private def varBound56Finish (epi : List ℕ × List ℕ) : ℕ :=
  let (eLo, eHi) := epi
  (varMagLoop M_CERT 1 eLo eHi S1 0) >>> (B1 - B2)

private def varBound56 : ℕ :=
  let ps := pairsData
  let initP := ps.map fun _ => S1
  varBound56Finish (buildEpiLoop ps (M_CERT + 1) initP initP [] [])

private def negLogSmallLoop (sHi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, p, pw, acc =>
    let npw := mulHi2 pw sHi
    negLogSmallLoop sHi fuel (p + 1) npw (acc + divCeil npw p)

private def negLogSmallHi (sHi : ℕ) : ℕ :=
  negLogSmallLoop sHi 40 1 S2 0 + (S2 >>> 40)

private def log2Hi : ℕ := negLogSmallHi (S2 >>> 1)

private def scaleHalveStep (rNum k : ℕ) : ℕ × ℕ :=
  if 2 * rNum ≤ 1000000000 then (2 * rNum, k + 1) else (rNum, k)

private def scaleHalveNext (p : ℕ × ℕ) : ℕ × ℕ :=
  let (r, k) := p
  scaleHalveStep r k

private def negLogOneSubFinish (p : ℕ × ℕ) : ℕ :=
  let (r3, k3) := p
  let sPrimeHi := divCeil ((1000000000 - r3) * S2) 1000000000
  k3 * log2Hi + negLogSmallHi sPrimeHi

private def negLogOneSubHi (u3 : ℕ) : ℕ :=
  let r0 := 1000000000 - u3
  negLogOneSubFinish (scaleHalveNext (scaleHalveNext (scaleHalveStep r0 0)))

private def clWeightedLoopC (ua ub wab : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, c, acc =>
    let term := negLogOneSubHi (ua * ub * uNat c) * (wab * wNat c)
    clWeightedLoopC ua ub wab fuel (c + 1) (term + acc)

private def clWeightedLoopB (ua wa : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, b, acc =>
    let sub := clWeightedLoopC ua (uNat b) (wa * wNat b) 10 0 0
    clWeightedLoopB ua wa fuel (b + 1) (sub + acc)

private def clWeightedLoopA : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, a, acc =>
    let sub := clWeightedLoopB (uNat a) (wNat a) 10 0 0
    clWeightedLoopA fuel (a + 1) (sub + acc)

private def clBound56 : ℕ :=
  divCeil (2 * ALPHA_NUM * clWeightedLoopA 10 0 0) (ALPHA_DEN * 1000000000)

private def checkCert : Bool := decide (clBound56 < varBound56)

private theorem cert_check_true : checkCert = true := by decide +kernel


private theorem S1_eq_pow : S1 = 2 ^ B1 := by
  simp [S1, Nat.shiftLeft_eq]

private theorem S2_eq_pow : S2 = 2 ^ B2 := by
  simp [S2, Nat.shiftLeft_eq]

private theorem S1_pos : (0 : ℝ) < (S1 : ℝ) := by
  rw [S1_eq_pow]; positivity

private theorem S2_pos : (0 : ℝ) < (S2 : ℝ) := by
  rw [S2_eq_pow]; positivity

private theorem natDiv_le_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem div_le_divCeil (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  unfold divCeil
  have h : a ≤ (((b - 1) + a) / b) * b := by
    have hmod := Nat.div_add_mod ((b - 1) + a) b
    have hlt := Nat.mod_lt ((b - 1) + a) hb
    rw [Nat.mul_comm]
    omega
  exact_mod_cast h

private theorem nat_sub_div_le {a b : ℕ} {x S : ℝ} (_hS : 0 < S) (hx : 0 ≤ x)
    (h : (a : ℝ) / S - (b : ℝ) / S ≤ x) :
    ((a - b : ℕ) : ℝ) / S ≤ x := by
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba, sub_div]; exact h
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hba)
    rw [h0, Nat.cast_zero, zero_div]; exact hx

private theorem le_nat_sub_div {a b : ℕ} {x S : ℝ} (hS : 0 < S)
    (h : x ≤ (a : ℝ) / S - (b : ℝ) / S) :
    x ≤ ((a - b : ℕ) : ℝ) / S := by
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba, sub_div]; exact h
  · have hle : (a : ℝ) / S - (b : ℝ) / S ≤ 0 := by
      have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_of_not_ge hba)
      rw [← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hS)
    exact le_trans (h.trans hle) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS))

private theorem mulLo1_sound {a b : ℕ} {x y : ℝ}
    (ha : (a : ℝ) / (S1 : ℝ) ≤ x) (hb : (b : ℝ) / (S1 : ℝ) ≤ y) :
    (mulLo1 a b : ℝ) / (S1 : ℝ) ≤ x * y := by
  have hS := S1_pos
  have hmul : (a : ℝ) / (S1 : ℝ) * ((b : ℝ) / (S1 : ℝ)) ≤ x * y :=
    mul_le_mul ha hb (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS))
      (le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS)) ha)
  refine le_trans ?_ hmul
  unfold mulLo1
  rw [Nat.shiftRight_eq_div_pow, ← S1_eq_pow]
  have h1 := natDiv_le_div (a * b) S1 (by rw [S1_eq_pow]; positivity)
  calc (((a * b) / S1 : ℕ) : ℝ) / (S1 : ℝ)
      ≤ ((a * b : ℕ) : ℝ) / (S1 : ℝ) / (S1 : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hS)
    _ = (a : ℝ) / (S1 : ℝ) * ((b : ℝ) / (S1 : ℝ)) := by push_cast; ring

private theorem mulHi1_sound {a b : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ (a : ℝ) / (S1 : ℝ)) (hb : y ≤ (b : ℝ) / (S1 : ℝ)) :
    x * y ≤ (mulHi1 a b : ℝ) / (S1 : ℝ) := by
  have hS := S1_pos
  have hmul : x * y ≤ (a : ℝ) / (S1 : ℝ) * ((b : ℝ) / (S1 : ℝ)) :=
    mul_le_mul ha hb hy (le_trans hx ha)
  refine le_trans hmul ?_
  unfold mulHi1
  rw [Nat.shiftRight_eq_div_pow, ← S1_eq_pow]
  have h1 := div_le_divCeil (a * b) S1 (by rw [S1_eq_pow]; positivity)
  unfold divCeil at h1
  calc (a : ℝ) / (S1 : ℝ) * ((b : ℝ) / (S1 : ℝ))
      = ((a * b : ℕ) : ℝ) / (S1 : ℝ) / (S1 : ℝ) := by push_cast; ring
    _ ≤ ((((S1 - 1) + a * b) / S1 : ℕ) : ℝ) / (S1 : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hS)

private theorem mulHi2_sound {a b : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ (a : ℝ) / (S2 : ℝ)) (hb : y ≤ (b : ℝ) / (S2 : ℝ)) :
    x * y ≤ (mulHi2 a b : ℝ) / (S2 : ℝ) := by
  have hS := S2_pos
  have hmul : x * y ≤ (a : ℝ) / (S2 : ℝ) * ((b : ℝ) / (S2 : ℝ)) :=
    mul_le_mul ha hb hy (le_trans hx ha)
  refine le_trans hmul ?_
  unfold mulHi2
  rw [Nat.shiftRight_eq_div_pow, ← S2_eq_pow]
  have h1 := div_le_divCeil (a * b) S2 (by rw [S2_eq_pow]; positivity)
  unfold divCeil at h1
  calc (a : ℝ) / (S2 : ℝ) * ((b : ℝ) / (S2 : ℝ))
      = ((a * b : ℕ) : ℝ) / (S2 : ℝ) / (S2 : ℝ) := by push_cast; ring
    _ ≤ ((((S2 - 1) + a * b) / S2 : ℕ) : ℝ) / (S2 : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hS)


private noncomputable def expNegPoly (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-z) ^ k / (Nat.factorial k : ℝ)

private theorem hasDerivAt_expNegPoly (n : ℕ) (z : ℝ) :
    HasDerivAt (expNegPoly (n + 1)) (-expNegPoly n z) z := by
  have hfun : expNegPoly (n + 1) = fun t : ℝ =>
      1 + ∑ k ∈ Finset.range (n + 1), (-t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
    funext t
    unfold expNegPoly
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), (-t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (∑ k ∈ Finset.range (n + 1), -((-z) ^ k / (Nat.factorial k : ℝ))) z := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) z := (hasDerivAt_id z).neg
    have hpow := (hasDerivAt_pow (k + 1) (-z)).comp z hneg
    have hdiv := hpow.div_const (Nat.factorial (k + 1) : ℝ)
    refine hdiv.congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    field_simp [hk, hf]
  simpa [expNegPoly, Finset.sum_neg_distrib] using (hasDerivAt_const z (1 : ℝ)).fun_add hsum

private theorem expNegPoly_bounds :
    ∀ n : ℕ, ∀ z : ℝ, 0 ≤ z →
      (Even n → Real.exp (-z) ≤ expNegPoly n z) ∧
      (Odd n → expNegPoly n z ≤ Real.exp (-z))
  | 0 => fun z hz => by
      constructor
      · intro _; simp only [expNegPoly, Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one]
        exact Real.exp_le_one_iff.mpr (by linarith)
      · rintro ⟨k, hk⟩; omega
  | n + 1 => fun z hz => by
      have hih := expNegPoly_bounds n
      let f : ℝ → ℝ := fun t => expNegPoly (n + 1) t - Real.exp (-t)
      have hf_deriv : ∀ t : ℝ, HasDerivAt f (-(expNegPoly n t - Real.exp (-t))) t := by
        intro t
        have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t :=
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
        refine ((hasDerivAt_expNegPoly n t).fun_sub he).congr_deriv ?_; ring
      have hf0 : f 0 = 0 := by
        simp only [f, expNegPoly, neg_zero, Real.exp_zero]
        rw [Finset.sum_range_succ']
        have hzero : ∑ k ∈ Finset.range (n + 1), (0 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [zero_pow (Nat.succ_ne_zero k)]
        rw [hzero]; simp
      constructor
      · intro heven
        have hodd : Odd n := by rcases heven with ⟨k, hk⟩; refine ⟨k - 1, by omega⟩
        have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
          · exact (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt).continuousOn
          · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hf_deriv t).deriv]
            have := (hih t (interior_subset ht)).2 hodd
            linarith
        have hge := hmono le_rfl hz hz
        rw [hf0] at hge; simp only [f] at hge; linarith
      · intro hodd
        have heven : Even n := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hanti : AntitoneOn f (Set.Ici (0 : ℝ)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
          · exact (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt).continuousOn
          · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hf_deriv t).deriv]
            have := (hih t (interior_subset ht)).1 heven
            linarith
        have hle := hanti le_rfl hz hz
        rw [hf0] at hle; simp only [f] at hle; linarith

private theorem expPairLoop_sound (zLo zHi : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hzLo : (zLo : ℝ) / (S1 : ℝ) ≤ z) (hzHi : z ≤ (zHi : ℝ) / (S1 : ℝ)) :
    ∀ (fuel k tLo tHi accLo accHi : ℕ),
      (tLo : ℝ) / (S1 : ℝ) ≤ z ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) →
      z ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ≤ (tHi : ℝ) / (S1 : ℝ) →
      (accLo : ℝ) / (S1 : ℝ) ≤ expNegPoly (2 * k) z →
      expNegPoly (2 * k) z ≤ (accHi : ℝ) / (S1 : ℝ) →
      ((expPairLoop zLo zHi fuel k tLo tHi accLo accHi).1 : ℝ) / (S1 : ℝ) ≤ expNegPoly (2 * (k + fuel)) z ∧
      expNegPoly (2 * (k + fuel)) z ≤ ((expPairLoop zLo zHi fuel k tLo tHi accLo accHi).2.1 : ℝ) / (S1 : ℝ) ∧
      z ^ (2 * (k + fuel)) / (Nat.factorial (2 * (k + fuel)) : ℝ) ≤
        ((expPairLoop zLo zHi fuel k tLo tHi accLo accHi).2.2 : ℝ) / (S1 : ℝ)
  | 0, k, tLo, tHi, accLo, accHi, _, htHi, haLo, haHi => by
      rw [Nat.add_zero]
      exact ⟨haLo, haHi, htHi⟩
  | fuel + 1, k, tLo, tHi, accLo, accHi, htLo, htHi, haLo, haHi => by
      have hS := S1_pos
      set k1 := 2 * k + 1
      set k2 := 2 * k + 2
      have hk1_pos : 0 < k1 := by omega
      have hk2_pos : 0 < k2 := by omega
      set t1Lo := (mulLo1 tLo zLo) / k1
      set t1Hi := divCeil (mulHi1 tHi zHi) k1
      set t2Lo := (mulLo1 t1Lo zLo) / k2
      set t2Hi := divCeil (mulHi1 t1Hi zHi) k2
      have ht1_eq : z ^ k1 / (Nat.factorial k1 : ℝ) =
          (z ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * z / (k1 : ℝ) := by
        simp only [k1, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      have ht2_eq : z ^ k2 / (Nat.factorial k2 : ℝ) =
          (z ^ k1 / (Nat.factorial k1 : ℝ)) * z / (k2 : ℝ) := by
        have hk2_s : k2 = k1 + 1 := by omega
        rw [hk2_s, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      have ht1Lo_le : (t1Lo : ℝ) / (S1 : ℝ) ≤ z ^ k1 / (Nat.factorial k1 : ℝ) := by
        rw [ht1_eq]
        calc (t1Lo : ℝ) / (S1 : ℝ)
            ≤ ((mulLo1 tLo zLo : ℝ) / (k1 : ℝ)) / (S1 : ℝ) :=
              div_le_div_of_nonneg_right (natDiv_le_div _ _ hk1_pos) (le_of_lt hS)
          _ = ((mulLo1 tLo zLo : ℝ) / (S1 : ℝ)) / (k1 : ℝ) := by ring
          _ ≤ ((z ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * z) / (k1 : ℝ) :=
              div_le_div_of_nonneg_right (mulLo1_sound htLo hzLo) (by positivity)
      have ht1Hi_ge : z ^ k1 / (Nat.factorial k1 : ℝ) ≤ (t1Hi : ℝ) / (S1 : ℝ) := by
        rw [ht1_eq]
        calc (z ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * z / (k1 : ℝ)
            ≤ ((mulHi1 tHi zHi : ℝ) / (S1 : ℝ)) / (k1 : ℝ) :=
              div_le_div_of_nonneg_right (mulHi1_sound (by positivity) hz htHi hzHi) (by positivity)
          _ = ((mulHi1 tHi zHi : ℝ) / (k1 : ℝ)) / (S1 : ℝ) := by ring
          _ ≤ (t1Hi : ℝ) / (S1 : ℝ) :=
              div_le_div_of_nonneg_right (div_le_divCeil _ _ hk1_pos) (le_of_lt hS)
      have ht2Lo_le : (t2Lo : ℝ) / (S1 : ℝ) ≤ z ^ k2 / (Nat.factorial k2 : ℝ) := by
        rw [ht2_eq]
        calc (t2Lo : ℝ) / (S1 : ℝ)
            ≤ ((mulLo1 t1Lo zLo : ℝ) / (k2 : ℝ)) / (S1 : ℝ) :=
              div_le_div_of_nonneg_right (natDiv_le_div _ _ hk2_pos) (le_of_lt hS)
          _ = ((mulLo1 t1Lo zLo : ℝ) / (S1 : ℝ)) / (k2 : ℝ) := by ring
          _ ≤ ((z ^ k1 / (Nat.factorial k1 : ℝ)) * z) / (k2 : ℝ) :=
              div_le_div_of_nonneg_right (mulLo1_sound ht1Lo_le hzLo) (by positivity)
      have ht2Hi_ge : z ^ k2 / (Nat.factorial k2 : ℝ) ≤ (t2Hi : ℝ) / (S1 : ℝ) := by
        rw [ht2_eq]
        calc (z ^ k1 / (Nat.factorial k1 : ℝ)) * z / (k2 : ℝ)
            ≤ ((mulHi1 t1Hi zHi : ℝ) / (S1 : ℝ)) / (k2 : ℝ) :=
              div_le_div_of_nonneg_right (mulHi1_sound (by positivity) hz ht1Hi_ge hzHi) (by positivity)
          _ = ((mulHi1 t1Hi zHi : ℝ) / (k2 : ℝ)) / (S1 : ℝ) := by ring
          _ ≤ (t2Hi : ℝ) / (S1 : ℝ) :=
              div_le_div_of_nonneg_right (div_le_divCeil _ _ hk2_pos) (le_of_lt hS)
      have hpoly_step : expNegPoly (2 * (k + 1)) z =
          expNegPoly (2 * k) z - z ^ k1 / (Nat.factorial k1 : ℝ) + z ^ k2 / (Nat.factorial k2 : ℝ) := by
        unfold expNegPoly
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hodd : (-z) ^ k1 = -(z ^ k1) := by
          rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
        have heven : (-z) ^ k2 = z ^ k2 := by
          rw [neg_eq_neg_one_mul, mul_pow, Even.neg_one_pow ⟨k + 1, by omega⟩]; ring
        change _ + (-z) ^ k1 / (Nat.factorial k1 : ℝ) + (-z) ^ k2 / (Nat.factorial k2 : ℝ) = _
        rw [hodd, heven]; ring
      have hpoly_nn : 0 ≤ expNegPoly (2 * (k + 1)) z :=
        le_trans (le_of_lt (Real.exp_pos (-z))) ((expNegPoly_bounds (2 * (k + 1)) z hz).1 ⟨k + 1, by omega⟩)
      have haccLo' : ((accLo + t2Lo - t1Hi : ℕ) : ℝ) / (S1 : ℝ) ≤ expNegPoly (2 * (k + 1)) z := by
        refine nat_sub_div_le hS hpoly_nn ?_
        push_cast; rw [add_div, hpoly_step]; linarith
      have haccHi' : expNegPoly (2 * (k + 1)) z ≤ ((accHi + t2Hi - t1Lo : ℕ) : ℝ) / (S1 : ℝ) := by
        refine le_nat_sub_div hS ?_
        push_cast; rw [add_div, hpoly_step]; linarith
      have hrec := expPairLoop_sound zLo zHi hz hzLo hzHi fuel (k + 1) t2Lo t2Hi
        (accLo + t2Lo - t1Hi) (accHi + t2Hi - t1Lo)
        (by simpa [k2, Nat.mul_add] using ht2Lo_le)
        (by simpa [k2, Nat.mul_add] using ht2Hi_ge)
        haccLo' haccHi'
      have hidx : 2 * (k + 1 + fuel) = 2 * (k + (fuel + 1)) := by omega
      rw [hidx] at hrec
      exact hrec

private theorem sqIter1_sound (n : ℕ) :
    ∀ (lo hi : ℕ) {v : ℝ}, 0 ≤ v →
      (lo : ℝ) / (S1 : ℝ) ≤ v → v ≤ (hi : ℝ) / (S1 : ℝ) →
      ((sqIter1 n lo hi).1 : ℝ) / (S1 : ℝ) ≤ v ^ (2 ^ n) ∧
        v ^ (2 ^ n) ≤ ((sqIter1 n lo hi).2 : ℝ) / (S1 : ℝ) := by
  induction n with
  | zero =>
    intro lo hi v _ hlo hhi
    rw [pow_zero, pow_one]
    exact ⟨hlo, hhi⟩
  | succ n ih =>
    intro lo hi v hv hlo hhi
    have hsqLo : (mulLo1 lo lo : ℝ) / (S1 : ℝ) ≤ v ^ 2 := by
      rw [sq]; exact mulLo1_sound hlo hlo
    have hsqHi : v ^ 2 ≤ (mulHi1 hi hi : ℝ) / (S1 : ℝ) := by
      rw [sq]; exact mulHi1_sound hv hv hhi hhi
    have hih := ih (mulLo1 lo lo) (mulHi1 hi hi) (sq_nonneg v) hsqLo hsqHi
    have hpow : (v ^ 2) ^ (2 ^ n) = v ^ (2 ^ (n + 1)) := by
      rw [← pow_mul, pow_succ']
    rw [hpow] at hih
    exact hih

private theorem expNegIv_sound {xLo xHi : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hxLo : (xLo : ℝ) / (S1 : ℝ) ≤ x) (hxHi : x ≤ (xHi : ℝ) / (S1 : ℝ)) :
    ((expNegIv xLo xHi).1 : ℝ) / (S1 : ℝ) ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ ((expNegIv xLo xHi).2 : ℝ) / (S1 : ℝ) := by
  have hS := S1_pos
  set z : ℝ := x / 4096
  have hz : 0 ≤ z := by positivity
  set zLo := xLo >>> 12
  set zHi := (4095 + xHi) >>> 12
  have hzLo : (zLo : ℝ) / (S1 : ℝ) ≤ z := by
    have h1 : (zLo : ℝ) ≤ (xLo : ℝ) / 4096 := by
      have : zLo = xLo / 4096 := by simp [zLo, Nat.shiftRight_eq_div_pow]
      rw [this]; exact_mod_cast natDiv_le_div xLo 4096 (by norm_num)
    calc (zLo : ℝ) / (S1 : ℝ)
        ≤ ((xLo : ℝ) / 4096) / (S1 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      _ = ((xLo : ℝ) / (S1 : ℝ)) / 4096 := by ring
      _ ≤ x / 4096 := div_le_div_of_nonneg_right hxLo (by norm_num)
  have hzHi : z ≤ (zHi : ℝ) / (S1 : ℝ) := by
    have h1 : (xHi : ℝ) / 4096 ≤ (zHi : ℝ) := by
      have : zHi = divCeil xHi 4096 := by simp [zHi, divCeil, Nat.shiftRight_eq_div_pow]
      rw [this]; exact_mod_cast div_le_divCeil xHi 4096 (by norm_num)
    calc x / 4096
        ≤ ((xHi : ℝ) / (S1 : ℝ)) / 4096 := div_le_div_of_nonneg_right hxHi (by norm_num)
      _ = ((xHi : ℝ) / 4096) / (S1 : ℝ) := by ring
      _ ≤ (zHi : ℝ) / (S1 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
  have hloop := expPairLoop_sound zLo zHi hz hzLo hzHi 11 0 S1 S1 S1 S1
    (by simp [div_self (ne_of_gt hS)]) (by simp [div_self (ne_of_gt hS)])
    (by simp [expNegPoly, div_self (ne_of_gt hS)]) (by simp [expNegPoly, div_self (ne_of_gt hS)])
  obtain ⟨res, hres_eq⟩ : ∃ r, expPairLoop zLo zHi 11 0 S1 S1 S1 S1 = r := ⟨_, rfl⟩
  rw [hres_eq] at hloop
  have hlo0 : (res.1 : ℝ) / (S1 : ℝ) ≤ expNegPoly 22 z := hloop.1
  have hhi0 : expNegPoly 22 z ≤ (res.2.1 : ℝ) / (S1 : ℝ) := hloop.2.1
  have htEnd : z ^ 22 / (Nat.factorial 22 : ℝ) ≤ (res.2.2 : ℝ) / (S1 : ℝ) := hloop.2.2
  set rem := divCeil (mulHi1 res.2.2 zHi) 23
  have hrem_ge : z ^ 23 / (Nat.factorial 23 : ℝ) ≤ (rem : ℝ) / (S1 : ℝ) := by
    have h23 : z ^ 23 / (Nat.factorial 23 : ℝ) = (z ^ 22 / (Nat.factorial 22 : ℝ)) * z / 23 := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    rw [h23]
    calc (z ^ 22 / (Nat.factorial 22 : ℝ)) * z / 23
        ≤ ((mulHi1 res.2.2 zHi : ℝ) / (S1 : ℝ)) / 23 :=
          div_le_div_of_nonneg_right (mulHi1_sound (by positivity) hz htEnd hzHi) (by norm_num)
      _ = ((mulHi1 res.2.2 zHi : ℝ) / 23) / (S1 : ℝ) := by ring
      _ ≤ (rem : ℝ) / (S1 : ℝ) :=
          div_le_div_of_nonneg_right (div_le_divCeil _ 23 (by norm_num)) (le_of_lt hS)
  have hexp_lo : ((res.1 - rem : ℕ) : ℝ) / (S1 : ℝ) ≤ Real.exp (-z) := by
    refine nat_sub_div_le hS (le_of_lt (Real.exp_pos _)) ?_
    have h23_poly : expNegPoly 23 z = expNegPoly 22 z - z ^ 23 / (Nat.factorial 23 : ℝ) := by
      unfold expNegPoly
      rw [Finset.sum_range_succ]
      have hodd : (-z) ^ 23 = -(z ^ 23) := by ring
      rw [hodd]; ring
    have hodd_le := (expNegPoly_bounds 23 z hz).2 ⟨11, rfl⟩
    linarith
  have hexp_hi : Real.exp (-z) ≤ (res.2.1 : ℝ) / (S1 : ℝ) :=
    ((expNegPoly_bounds 22 z hz).1 ⟨11, rfl⟩).trans hhi0
  have hsq := sqIter1_sound 12 (res.1 - rem) res.2.1 (le_of_lt (Real.exp_pos (-z))) hexp_lo hexp_hi
  have hpow : (Real.exp (-z)) ^ (2 ^ 12) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]; congr 1; simp only [z]; norm_num; ring
  rw [hpow] at hsq
  have hfin : ∀ (zh : ℕ) (r : ℕ × ℕ × ℕ),
      expNegIvFinish zh r = sqIter1 12 (r.1 - divCeil (mulHi1 r.2.2 zh) 23) r.2.1 := by
    rintro zh ⟨lo0, hi, tEnd⟩; rfl
  have hev : expNegIv xLo xHi = sqIter1 12 (res.1 - rem) res.2.1 := by
    change expNegIvFinish zHi (expPairLoop zLo zHi 11 0 S1 S1 S1 S1) = _
    rw [hres_eq, hfin]
  rw [hev]
  exact hsq


private def ListBracket (lo hi : List ℕ) (xs : List ℝ) : Prop :=
  lo.length = xs.length ∧ hi.length = xs.length ∧
    ∀ i (h : i < xs.length), (lo.getD i 0 : ℝ) / (S1 : ℝ) ≤ xs[i] ∧
      xs[i] ≤ (hi.getD i 0 : ℝ) / (S1 : ℝ)

private theorem listBracket_reverse {lo hi : List ℕ} {xs : List ℝ} (hb : ListBracket lo hi xs) :
    ListBracket lo.reverse hi.reverse xs.reverse := by
  have hlo := hb.1
  have hhi := hb.2.1
  refine ⟨by simpa using hlo, by simpa using hhi, fun i hi' => ?_⟩
  have hrev : xs.reverse.length = xs.length := List.length_reverse
  have hi1 : xs.length - 1 - i < xs.length := by omega
  have hget := hb.2.2 (xs.length - 1 - i) hi1
  rw [List.getD_eq_getElem _ _ (by simp [hlo]; omega),
      List.getD_eq_getElem _ _ (by simp [hhi]; omega),
      List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hget
  simpa [hlo, hhi] using hget

private noncomputable def pairsRealAux : List ℕ → List (ℕ × ℝ)
  | [] => []
  | a :: rest =>
    let diag := (wNat a * wNat a, (1000000 - (uNat a : ℝ) * (uNat a : ℝ)) / 1000000)
    let off := rest.map fun b =>
      (2 * wNat a * wNat b, (1000000 - (uNat a : ℝ) * (uNat b : ℝ)) / 1000000)
    diag :: off ++ pairsRealAux rest

private noncomputable def pairsReal : List (ℕ × ℝ) := pairsRealAux (List.range 10)

private theorem pairsData_spec :
    pairsData.length = pairsReal.length ∧
    ∀ i (h : i < pairsReal.length),
      let p := pairsData.getD i (0, 0, 0)
      let r := pairsReal[i]
      p.1 = r.1 ∧ 0 ≤ r.2 ∧ (p.2.1 : ℝ) / (S1 : ℝ) ≤ r.2 ∧ r.2 ≤ (p.2.2 : ℝ) / (S1 : ℝ) := by
  have haux : ∀ L : List ℕ, (∀ a ∈ L, uNat a ≤ 1000) →
      (symPairsAux L).length = (pairsRealAux L).length ∧
      ∀ i (h : i < (pairsRealAux L).length),
        let p := (symPairsAux L).getD i (0, 0, 0)
        let r := (pairsRealAux L)[i]
        p.1 = r.1 ∧ 0 ≤ r.2 ∧ (p.2.1 : ℝ) / (S1 : ℝ) ≤ r.2 ∧ r.2 ≤ (p.2.2 : ℝ) / (S1 : ℝ) := by
    intro L
    induction L with
    | nil => intro _; simp [symPairsAux, pairsRealAux]
    | cons a rest ih =>
      intro hL
      have ha : uNat a ≤ 1000 := hL a (by simp)
      have hrest : ∀ b ∈ rest, uNat b ≤ 1000 := fun b hb => hL b (by simp [hb])
      obtain ⟨hlen_ih, hspec_ih⟩ := ih hrest
      have hS := S1_pos
      have hitem : ∀ x y : ℕ, uNat x ≤ 1000 → uNat y ≤ 1000 →
          let num := 1000000 - uNat x * uNat y
          let r := (1000000 - (uNat x : ℝ) * (uNat y : ℝ)) / 1000000
          0 ≤ r ∧ (((num * S1) / 1000000 : ℕ) : ℝ) / (S1 : ℝ) ≤ r ∧
            r ≤ (divCeil (num * S1) 1000000 : ℝ) / (S1 : ℝ) := by
        intro x y hx hy
        have hxy : uNat x * uNat y ≤ 1000000 := by nlinarith
        have hnum_r : ((1000000 - uNat x * uNat y : ℕ) : ℝ) =
            1000000 - (uNat x : ℝ) * (uNat y : ℝ) := by
          rw [Nat.cast_sub hxy]; push_cast; rfl
        refine ⟨by rw [← hnum_r]; positivity, ?_, ?_⟩
        · have h1 := natDiv_le_div ((1000000 - uNat x * uNat y) * S1) 1000000 (by norm_num)
          calc ((((1000000 - uNat x * uNat y) * S1) / 1000000 : ℕ) : ℝ) / (S1 : ℝ)
              ≤ ((((1000000 - uNat x * uNat y) * S1 : ℕ) : ℝ) / 1000000) / (S1 : ℝ) :=
                div_le_div_of_nonneg_right h1 (le_of_lt hS)
            _ = (1000000 - (uNat x : ℝ) * (uNat y : ℝ)) / 1000000 := by
                push_cast; rw [hnum_r]; field_simp [ne_of_gt hS]
        · have h1 := div_le_divCeil ((1000000 - uNat x * uNat y) * S1) 1000000 (by norm_num)
          calc (1000000 - (uNat x : ℝ) * (uNat y : ℝ)) / 1000000
              = ((((1000000 - uNat x * uNat y) * S1 : ℕ) : ℝ) / 1000000) / (S1 : ℝ) := by
                push_cast; rw [hnum_r]; field_simp [ne_of_gt hS]
            _ ≤ (divCeil ((1000000 - uNat x * uNat y) * S1) 1000000 : ℝ) / (S1 : ℝ) :=
                div_le_div_of_nonneg_right h1 (le_of_lt hS)
      constructor
      · simp [symPairsAux, pairsRealAux, hlen_ih]
      · intro i hi
        cases i with
        | zero =>
          simp only [symPairsAux, pairsRealAux, List.cons_append, List.getD_cons_zero,
            List.getElem_cons_zero]
          exact ⟨trivial, hitem a a ha ha⟩
        | succ i =>
          have hi_tail : i < ((rest.map fun b => (2 * wNat a * wNat b,
              (1000000 - (uNat a : ℝ) * (uNat b : ℝ)) / 1000000)) ++ pairsRealAux rest).length := by
            simpa [pairsRealAux] using hi
          have hsym_eq : (symPairsAux (a :: rest)).getD (i + 1) (0, 0, 0) =
              ((rest.map fun b => (2 * wNat a * wNat b,
                (1000000 - uNat a * uNat b) * S1 / 1000000,
                divCeil ((1000000 - uNat a * uNat b) * S1) 1000000)) ++ symPairsAux rest).getD i (0, 0, 0) := rfl
          have hreal_eq : (pairsRealAux (a :: rest))[i + 1]'hi =
              ((rest.map fun b => (2 * wNat a * wNat b,
                (1000000 - (uNat a : ℝ) * (uNat b : ℝ)) / 1000000)) ++ pairsRealAux rest)[i]'hi_tail := rfl
          dsimp only
          rw [hsym_eq, hreal_eq]
          by_cases hlt : i < rest.length
          · have h1 : i < (rest.map fun b => (2 * wNat a * wNat b,
                (1000000 - uNat a * uNat b) * S1 / 1000000,
                divCeil ((1000000 - uNat a * uNat b) * S1) 1000000)).length := by simpa using hlt
            have h2 : i < (rest.map fun b => (2 * wNat a * wNat b,
                (1000000 - (uNat a : ℝ) * (uNat b : ℝ)) / 1000000)).length := by simpa using hlt
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h1,
                List.getElem_append_left h2, List.getElem_map, List.getElem_map]
            exact ⟨rfl, hitem a rest[i] ha (hrest _ (List.getElem_mem hlt))⟩
          · have hge : rest.length ≤ i := le_of_not_gt hlt
            have h1 : (rest.map fun b => (2 * wNat a * wNat b,
                (1000000 - uNat a * uNat b) * S1 / 1000000,
                divCeil ((1000000 - uNat a * uNat b) * S1) 1000000)).length ≤ i := by simpa using hge
            have h2 : (rest.map fun b => (2 * wNat a * wNat b,
                (1000000 - (uNat a : ℝ) * (uNat b : ℝ)) / 1000000)).length ≤ i := by simpa using hge
            have hi' : i - rest.length < (pairsRealAux rest).length := by
              simp only [List.length_append, List.length_map] at hi_tail
              omega
            rw [List.getD_eq_getElem _ _ (by simp [hlen_ih]; omega), List.getElem_append_right h1,
                List.getElem_append_right h2]
            simp only [List.length_map]
            have hsp := hspec_ih (i - rest.length) hi'
            rwa [List.getD_eq_getElem _ _ (by omega)] at hsp
  refine haux (List.range 10) fun a ha => ?_
  have ha10 : a < 10 := List.mem_range.mp ha
  interval_cases a <;> norm_num [uNat, uList]

private noncomputable def upperTriSum (f : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: rest => (rest.map fun b => f a b).sum + upperTriSum f rest

private theorem pairsReal_sum_eq_muVal (j : ℕ) :
    ((pairsReal.map fun r => (r.1 : ℝ) * r.2 ^ j).sum) / 1000000 = muVal uCert piCert j := by
  let f : ℕ → ℕ → ℝ := fun a b =>
    (wNat a * wNat b : ℝ) * ((1000000 - (uNat a : ℝ) * (uNat b : ℝ)) / 1000000) ^ j
  have hfsym : ∀ a b, f a b = f b a := fun a b => by simp only [f]; ring
  have hlist_sum : ∀ L : List ℕ,
      (pairsRealAux L |>.map fun r => (r.1 : ℝ) * r.2 ^ j).sum =
        (L.map fun a => f a a).sum + 2 * upperTriSum f L := by
    intro L
    induction L with
    | nil => simp [pairsRealAux, upperTriSum]
    | cons a rest ih =>
      simp only [pairsRealAux, upperTriSum, List.cons_append, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append, List.map_map, Function.comp_def, ih]
      have h2 : ∀ bs : List ℕ,
          (bs.map fun b => ((2 * wNat a * wNat b : ℕ) : ℝ) *
            ((1000000 - (uNat a : ℝ) * (uNat b : ℝ)) / 1000000) ^ j).sum =
          2 * (bs.map fun b => f a b).sum := by
        intro bs
        induction bs with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons, ihb, f]
          push_cast; ring
      rw [h2 rest]; simp only [f]; push_cast; ring
  have hsym : ∀ L : List ℕ,
      (L.map fun a => (L.map fun b => f a b).sum).sum =
        (L.map fun a => f a a).sum + 2 * upperTriSum f L := by
    intro L
    induction L with
    | nil => simp [upperTriSum]
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, upperTriSum]
      have hrow : ∀ xs : List ℕ,
          (xs.map fun x => f x a + (rest.map fun b => f x b).sum).sum =
          (xs.map fun x => f a x).sum + (xs.map fun x => (rest.map fun b => f x b).sum).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, ihx, hfsym x a]; ring
      rw [hrow rest, ih]; ring
  have heq := (hlist_sum (List.range 10)).trans (hsym (List.range 10)).symm
  unfold pairsReal
  rw [heq, muVal_def]
  have hfin : (∑ a : Fin 10, ∑ b : Fin 10, piCert a * piCert b * (1 - uCert a * uCert b) ^ j) =
      ((List.range 10).map fun a => ((List.range 10).map fun b => f a b).sum).sum / 1000000 := by
    have hterm : ∀ a b : Fin 10,
        piCert a * piCert b * (1 - uCert a * uCert b) ^ j = f a.1 b.1 / 1000000 := by
      intro a b
      simp only [piCert, uCert, f]
      have h1 : 1 - (uNat a.1 : ℝ) / 1000 * ((uNat b.1 : ℝ) / 1000) =
          (1000000 - (uNat a.1 : ℝ) * (uNat b.1 : ℝ)) / 1000000 := by ring
      rw [h1]; ring
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    congr 1
  exact hfin.symm

private theorem zipDot_sound :
    ∀ (ps : List (ℕ × ℕ × ℕ)) (lo hi : List ℕ) (rs : List (ℕ × ℝ)) (xs : List ℝ) (accLo accHi : ℕ),
      ps.length = rs.length →
      (∀ i (h : i < rs.length), (ps.getD i (0, 0, 0)).1 = rs[i].1) →
      ListBracket lo hi xs →
      xs.length = rs.length →
      ((zipDot ps lo accLo : ℝ) - (accLo : ℝ)) / (S1 : ℝ) ≤
        ((rs.zip xs).map fun (r, x) => (r.1 : ℝ) * x).sum ∧
      ((rs.zip xs).map fun (r, x) => (r.1 : ℝ) * x).sum ≤
        ((zipDot ps hi accHi : ℝ) - (accHi : ℝ)) / (S1 : ℝ) := by
  intro ps
  induction ps with
  | nil =>
    intro lo hi rs xs accLo accHi hpr _ hbr hxr
    have hrs : rs = [] := List.eq_nil_of_length_eq_zero hpr.symm
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (hxr.trans hpr.symm)
    subst hrs hxs
    simp [zipDot]
  | cons p ps ih =>
    intro lo hi rs xs accLo accHi hpr hw hbr hxr
    cases rs with
    | nil => simp at hpr
    | cons r rs =>
      cases xs with
      | nil => simp at hxr
      | cons x xs =>
        cases lo with
        | nil => have := hbr.1; simp at this
        | cons l lo =>
          cases hi with
          | nil => have := hbr.2.1; simp at this
          | cons h hi =>
            have hS := S1_pos
            have hw0 : p.1 = r.1 := hw 0 (by simp)
            have hx0 := hbr.2.2 0 (by simp)
            simp only [List.getD_cons_zero, List.getElem_cons_zero] at hx0
            have hbr' : ListBracket lo hi xs := by
              refine ⟨by simpa using hbr.1, by simpa using hbr.2.1, fun i hi' => ?_⟩
              simpa using hbr.2.2 (i + 1) (Nat.succ_lt_succ hi')
            have hih := ih lo hi rs xs (accLo + p.1 * l) (accHi + p.1 * h)
              (by simpa using hpr)
              (fun i hi' => by simpa using hw (i + 1) (Nat.succ_lt_succ hi'))
              hbr' (by simpa using hxr)
            have hzip : ((r :: rs).zip (x :: xs)).map (fun (r, x) => (r.1 : ℝ) * x) =
                ((r.1 : ℝ) * x) :: (rs.zip xs).map (fun (r, x) => (r.1 : ℝ) * x) := rfl
            rw [hzip, List.sum_cons]
            change ((zipDot ps lo (accLo + p.1 * l) : ℝ) - (accLo : ℝ)) / (S1 : ℝ) ≤ _ ∧
              _ ≤ ((zipDot ps hi (accHi + p.1 * h) : ℝ) - (accHi : ℝ)) / (S1 : ℝ)
            have hl_le : (p.1 : ℝ) * ((l : ℝ) / (S1 : ℝ)) ≤ (r.1 : ℝ) * x := by
              rw [hw0]; exact mul_le_mul_of_nonneg_left hx0.1 (Nat.cast_nonneg _)
            have hh_ge : (r.1 : ℝ) * x ≤ (p.1 : ℝ) * ((h : ℝ) / (S1 : ℝ)) := by
              rw [hw0]; exact mul_le_mul_of_nonneg_left hx0.2 (Nat.cast_nonneg _)
            constructor
            · have h1 := hih.1
              push_cast at h1
              have : ((zipDot ps lo (accLo + p.1 * l) : ℝ) - (accLo : ℝ)) / (S1 : ℝ) =
                  ((zipDot ps lo (accLo + p.1 * l) : ℝ) - ((accLo : ℝ) + (p.1 : ℝ) * (l : ℝ))) / (S1 : ℝ) +
                  (p.1 : ℝ) * ((l : ℝ) / (S1 : ℝ)) := by ring
              rw [this]; linarith
            · have h2 := hih.2
              push_cast at h2
              have : ((zipDot ps hi (accHi + p.1 * h) : ℝ) - (accHi : ℝ)) / (S1 : ℝ) =
                  ((zipDot ps hi (accHi + p.1 * h) : ℝ) - ((accHi : ℝ) + (p.1 : ℝ) * (h : ℝ))) / (S1 : ℝ) +
                  (p.1 : ℝ) * ((h : ℝ) / (S1 : ℝ)) := by ring
              rw [this]; linarith

private theorem zipMul_sound (j : ℕ) {lo hi : List ℕ}
    (hbr : ListBracket lo hi (pairsReal.map fun r => r.2 ^ j)) :
    ListBracket (zipMulLo pairsData lo []) (zipMulHi pairsData hi [])
      (pairsReal.map fun r => r.2 ^ (j + 1)) := by
  have hgen : ∀ (ps : List (ℕ × ℕ × ℕ)) (lo hi : List ℕ) (rs : List (ℕ × ℝ))
      (accLo accHi : List ℕ) (accX : List ℝ),
      ps.length = rs.length →
      (∀ i (h : i < rs.length),
        let p := ps.getD i (0, 0, 0); let r := rs[i]
        0 ≤ r.2 ∧ (p.2.1 : ℝ) / (S1 : ℝ) ≤ r.2 ∧ r.2 ≤ (p.2.2 : ℝ) / (S1 : ℝ)) →
      ListBracket lo hi (rs.map fun r => r.2 ^ j) →
      ListBracket accLo accHi accX →
      ListBracket (zipMulLo ps lo accLo) (zipMulHi ps hi accHi)
        (accX.reverse ++ rs.map fun r => r.2 ^ (j + 1)) := by
    intro ps
    induction ps with
    | nil =>
      intro lo hi rs accLo accHi accX hpr _ _ hacc
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero hpr.symm
      subst hrs
      simp only [zipMulLo, zipMulHi, List.map_nil, List.append_nil]
      exact listBracket_reverse hacc
    | cons p ps ih =>
      intro lo hi rs accLo accHi accX hpr hspec hbr hacc
      cases rs with
      | nil => simp at hpr
      | cons r rs =>
        cases lo with
        | nil => have := hbr.1; simp at this
        | cons l lo =>
          cases hi with
          | nil => have := hbr.2.1; simp at this
          | cons h hi =>
            have hs0 := hspec 0 (by simp)
            simp only [List.getD_cons_zero, List.getElem_cons_zero] at hs0
            have hx0 := hbr.2.2 0 (by simp)
            simp only [List.getD_cons_zero] at hx0
            have hstepLo : (mulLo1 l p.2.1 : ℝ) / (S1 : ℝ) ≤ r.2 ^ (j + 1) := by
              rw [pow_succ]; exact mulLo1_sound hx0.1 hs0.2.1
            have hstepHi : r.2 ^ (j + 1) ≤ (mulHi1 h p.2.2 : ℝ) / (S1 : ℝ) := by
              rw [pow_succ]; exact mulHi1_sound (pow_nonneg hs0.1 j) hs0.1 hx0.2 hs0.2.2
            have hbr' : ListBracket lo hi (rs.map fun r => r.2 ^ j) :=
              ⟨by simpa using hbr.1, by simpa using hbr.2.1, fun i hi' => by
                simpa using hbr.2.2 (i + 1) (by simpa using Nat.succ_lt_succ hi')⟩
            have hacc' : ListBracket (mulLo1 l p.2.1 :: accLo) (mulHi1 h p.2.2 :: accHi)
                (r.2 ^ (j + 1) :: accX) := by
              refine ⟨by simpa using hacc.1, by simpa using hacc.2.1, fun i hi' => ?_⟩
              cases i with
              | zero => simp [hstepLo, hstepHi]
              | succ i => simpa using hacc.2.2 i (by simp at hi'; omega)
            have hih := ih lo hi rs (mulLo1 l p.2.1 :: accLo) (mulHi1 h p.2.2 :: accHi)
              (r.2 ^ (j + 1) :: accX) (by simpa using hpr)
              (fun i hi' => by simpa using hspec (i + 1) (Nat.succ_lt_succ hi')) hbr' hacc'
            have hlist : (r.2 ^ (j + 1) :: accX).reverse ++ rs.map (fun r => r.2 ^ (j + 1)) =
                accX.reverse ++ (r :: rs).map (fun r => r.2 ^ (j + 1)) := by
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
            rw [hlist] at hih
            exact hih
  have hsp := pairsData_spec
  simpa using hgen pairsData lo hi pairsReal [] [] [] hsp.1
    (fun i hi => let h := hsp.2 i hi; ⟨h.2.1, h.2.2.1, h.2.2.2⟩) hbr
    ⟨rfl, rfl, fun i hi => by simp at hi⟩

private theorem buildEpiLoop_sound :
    ∀ (fuel j : ℕ) (pLo pHi accLo accHi : List ℕ),
      ListBracket pLo pHi (pairsReal.map fun r => r.2 ^ j) →
      ListBracket accLo accHi ((List.range j).reverse.map (diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) 0)) →
      let res := buildEpiLoop pairsData fuel pLo pHi accLo accHi
      ListBracket res.1 res.2 ((List.range (j + fuel)).map (diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) 0))
  | 0, j, _, _, accLo, accHi, _, hacc => by
      simp only [buildEpiLoop, Nat.add_zero]
      have := listBracket_reverse hacc
      simpa [List.map_reverse] using this
  | fuel + 1, j, pLo, pHi, accLo, accHi, hpbr, hacc => by
      have hS := S1_pos
      have hsp := pairsData_spec
      have hdot := zipDot_sound pairsData pLo pHi pairsReal (pairsReal.map fun r => r.2 ^ j) 0 0
        hsp.1 (fun i hi => (hsp.2 i hi).1) hpbr (by simp)
      have hzip_eq : ((pairsReal.zip (pairsReal.map fun r => r.2 ^ j)).map fun (r, x) => (r.1 : ℝ) * x).sum =
          (pairsReal.map fun r => (r.1 : ℝ) * r.2 ^ j).sum := by
        have : ∀ L : List (ℕ × ℝ),
            ((L.zip (L.map fun r => r.2 ^ j)).map fun (r, x) => (r.1 : ℝ) * x).sum =
            (L.map fun r => (r.1 : ℝ) * r.2 ^ j).sum := by
          intro L; induction L with
          | nil => simp
          | cons r rs ihr => simp [ihr]
        exact this pairsReal
      rw [hzip_eq] at hdot
      have hmu_eq := pairsReal_sum_eq_muVal j
      set muLo := (zipDot pairsData pLo 0) / 1000000
      set muHi := divCeil (zipDot pairsData pHi 0) 1000000
      have hmuLo_le : (muLo : ℝ) / (S1 : ℝ) ≤ muVal uCert piCert j := by
        rw [← hmu_eq]
        have h1 := natDiv_le_div (zipDot pairsData pLo 0) 1000000 (by norm_num)
        calc (muLo : ℝ) / (S1 : ℝ)
            ≤ ((zipDot pairsData pLo 0 : ℝ) / 1000000) / (S1 : ℝ) :=
              div_le_div_of_nonneg_right h1 (le_of_lt hS)
          _ = ((zipDot pairsData pLo 0 : ℝ) / (S1 : ℝ)) / 1000000 := by ring
          _ ≤ (pairsReal.map fun r => (r.1 : ℝ) * r.2 ^ j).sum / 1000000 :=
              div_le_div_of_nonneg_right (by simpa using hdot.1) (by norm_num)
      have hmuHi_ge : muVal uCert piCert j ≤ (muHi : ℝ) / (S1 : ℝ) := by
        rw [← hmu_eq]
        have h1 := div_le_divCeil (zipDot pairsData pHi 0) 1000000 (by norm_num)
        calc (pairsReal.map fun r => (r.1 : ℝ) * r.2 ^ j).sum / 1000000
            ≤ ((zipDot pairsData pHi 0 : ℝ) / (S1 : ℝ)) / 1000000 :=
              div_le_div_of_nonneg_right (by simpa using hdot.2) (by norm_num)
          _ = ((zipDot pairsData pHi 0 : ℝ) / 1000000) / (S1 : ℝ) := by ring
          _ ≤ (muHi : ℝ) / (S1 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      have hmu_le1 : muVal uCert piCert j ≤ 1 := by
        rw [muVal_def]
        have hπsq : ∑ a : Fin 10, ∑ b : Fin 10, piCert a * piCert b = 1 := by
          simp_rw [← Finset.mul_sum, piCert_sum, mul_one, piCert_sum]
        calc _ ≤ ∑ a : Fin 10, ∑ b : Fin 10, piCert a * piCert b * 1 := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left
                  (pow_le_one₀ (by linarith [(mul_le_mul (uCert_le_one a) (uCert_le_one b) (uCert_nonneg b) (by norm_num))])
                    (by linarith [mul_nonneg (uCert_nonneg a) (uCert_nonneg b)]))
                  (mul_nonneg (piCert_nonneg a) (piCert_nonneg b))
          _ = 1 := by simp [hπsq]
      set x := (3 * (ALPHA_NUM / ALPHA_DEN : ℝ) / 2) * (1 - muVal uCert piCert j)
      have hx_nn : 0 ≤ x := mul_nonneg (by norm_num [ALPHA_NUM, ALPHA_DEN]) (by linarith)
      have homLo : ((S1 - muHi : ℕ) : ℝ) / (S1 : ℝ) ≤ 1 - muVal uCert piCert j := by
        refine nat_sub_div_le hS (by linarith) ?_
        rw [div_self (ne_of_gt hS)]; linarith
      have homHi : 1 - muVal uCert piCert j ≤ ((S1 - muLo : ℕ) : ℝ) / (S1 : ℝ) := by
        refine le_nat_sub_div hS ?_
        rw [div_self (ne_of_gt hS)]; linarith
      set xLo := ((S1 - muHi) * 3 * ALPHA_NUM) / (2 * ALPHA_DEN)
      set xHi := divCeil ((S1 - muLo) * 3 * ALPHA_NUM) (2 * ALPHA_DEN)
      have hxLo : (xLo : ℝ) / (S1 : ℝ) ≤ x := by
        have h1 := natDiv_le_div ((S1 - muHi) * 3 * ALPHA_NUM) (2 * ALPHA_DEN) (by norm_num [ALPHA_DEN])
        calc (xLo : ℝ) / (S1 : ℝ)
            ≤ ((((S1 - muHi) * 3 * ALPHA_NUM : ℕ) : ℝ) / ((2 * ALPHA_DEN : ℕ) : ℝ)) / (S1 : ℝ) :=
              div_le_div_of_nonneg_right h1 (le_of_lt hS)
          _ = (3 * (ALPHA_NUM / ALPHA_DEN : ℝ) / 2) * (((S1 - muHi : ℕ) : ℝ) / (S1 : ℝ)) := by
              push_cast; ring
          _ ≤ x := mul_le_mul_of_nonneg_left homLo (by norm_num [ALPHA_NUM, ALPHA_DEN])
      have hxHi : x ≤ (xHi : ℝ) / (S1 : ℝ) := by
        have h1 := div_le_divCeil ((S1 - muLo) * 3 * ALPHA_NUM) (2 * ALPHA_DEN) (by norm_num [ALPHA_DEN])
        calc x ≤ (3 * (ALPHA_NUM / ALPHA_DEN : ℝ) / 2) * (((S1 - muLo : ℕ) : ℝ) / (S1 : ℝ)) :=
              mul_le_mul_of_nonneg_left homHi (by norm_num [ALPHA_NUM, ALPHA_DEN])
          _ = ((((S1 - muLo) * 3 * ALPHA_NUM : ℕ) : ℝ) / ((2 * ALPHA_DEN : ℕ) : ℝ)) / (S1 : ℝ) := by
              push_cast; ring
          _ ≤ (xHi : ℝ) / (S1 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      have hexp := expNegIv_sound hx_nn hxLo hxHi
      have hdiff0 : diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) 0 j = Real.exp (-x) := by
        rw [diffTable_zero]; congr 1; simp only [x]; ring
      rw [← hdiff0] at hexp
      have hacc' : ListBracket ((expNegIv xLo xHi).1 :: accLo) ((expNegIv xLo xHi).2 :: accHi)
          ((List.range (j + 1)).reverse.map (diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) 0)) := by
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons]
        refine ⟨by simpa using hacc.1, by simpa using hacc.2.1, fun i hi' => ?_⟩
        cases i with
        | zero => simp [hexp.1, hexp.2]
        | succ i => simpa using hacc.2.2 i (by simp at hi' ⊢; omega)
      have hih := buildEpiLoop_sound fuel (j + 1) (zipMulLo pairsData pLo []) (zipMulHi pairsData pHi [])
        ((expNegIv xLo xHi).1 :: accLo) ((expNegIv xLo xHi).2 :: accHi)
        (zipMul_sound j hpbr) hacc'
      have hstep_eq : buildEpiLoop pairsData (fuel + 1) pLo pHi accLo accHi =
          buildEpiLoop pairsData fuel (zipMulLo pairsData pLo []) (zipMulHi pairsData pHi [])
            ((expNegIv xLo xHi).1 :: accLo) ((expNegIv xLo xHi).2 :: accHi) := by
        conv_lhs => unfold buildEpiLoop
      rw [hstep_eq]
      simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using hih

private theorem fwdDiffAux_sound (m : ℕ) :
    ∀ (L j : ℕ) (rLo rHi accLo accHi : List ℕ) (accX : List ℝ),
      ListBracket rLo rHi ((List.range (L + 1)).map (fun k => diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m (j + k))) →
      ListBracket accLo accHi accX →
      let res := fwdDiffAux rLo rHi accLo accHi
      ListBracket res.1 res.2
        (accX.reverse ++ (List.range L).map (fun k => diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) (j + k)))
  | 0, j, rLo, rHi, accLo, accHi, accX, hbr, hacc => by
      cases rLo with
      | nil => have := hbr.1; simp at this
      | cons a rs =>
        cases rs with
        | cons _ _ => have := hbr.1; simp at this
        | nil =>
          cases rHi with
          | nil => have := hbr.2.1; simp at this
          | cons c ts =>
            cases ts with
            | cons _ _ => have := hbr.2.1; simp at this
            | nil =>
              simp only [fwdDiffAux, List.range_zero, List.map_nil, List.append_nil]
              exact listBracket_reverse hacc
  | L + 1, j, rLo, rHi, accLo, accHi, accX, hbr, hacc => by
      have hS := S1_pos
      cases rLo with
      | nil => have := hbr.1; simp at this
      | cons a rs =>
        cases rs with
        | nil => have := hbr.1; simp at this
        | cons b rs =>
          cases rHi with
          | nil => have := hbr.2.1; simp at this
          | cons c ts =>
            cases ts with
            | nil => have := hbr.2.1; simp at this
            | cons d ts =>
              have h0 := hbr.2.2 0 (by simp)
              have h1 := hbr.2.2 1 (by simp)
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.getElem_map,
                List.getElem_range, Nat.add_zero] at h0 h1
              have hsucc := diffTable_succ uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m j
              have hnn := diffTable_nonneg (by norm_num [ALPHA_NUM, ALPHA_DEN] : (0 : ℝ) ≤ ALPHA_NUM / ALPHA_DEN)
                uCert_nonneg uCert_le_one piCert_nonneg piCert_sum (m + 1) j
              have hstepLo : ((a - d : ℕ) : ℝ) / (S1 : ℝ) ≤
                  diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) j := by
                refine nat_sub_div_le hS hnn ?_; linarith
              have hstepHi : diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) j ≤
                  ((c - b : ℕ) : ℝ) / (S1 : ℝ) := by
                refine le_nat_sub_div hS ?_; linarith
              have hbr' : ListBracket (b :: rs) (d :: ts)
                  ((List.range (L + 1)).map (fun k => diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m ((j + 1) + k))) := by
                refine ⟨by simpa using hbr.1, by simpa using hbr.2.1, fun i hi' => ?_⟩
                have hget := hbr.2.2 (i + 1) (by simp at hi' ⊢; omega)
                simp only [List.getD_cons_succ, List.getElem_map, List.getElem_range] at hget ⊢
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using hget
              have hacc' : ListBracket ((a - d) :: accLo) ((c - b) :: accHi)
                  (diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) j :: accX) := by
                refine ⟨by simpa using hacc.1, by simpa using hacc.2.1, fun i hi' => ?_⟩
                cases i with
                | zero => simp [hstepLo, hstepHi]
                | succ i => simpa using hacc.2.2 i (by simp at hi'; omega)
              have hih := fwdDiffAux_sound m L (j + 1) (b :: rs) (d :: ts)
                ((a - d) :: accLo) ((c - b) :: accHi)
                (diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) j :: accX) hbr' hacc'
              have hrange_eq :
                  (diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) j :: accX).reverse ++
                    (List.range L).map (fun k => diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) ((j + 1) + k)) =
                  accX.reverse ++
                    (List.range (L + 1)).map (fun k => diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1) (j + k)) := by
                rw [List.reverse_cons, List.append_assoc, List.singleton_append]
                congr 1
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                simp only [Nat.add_zero, Function.comp_def]
                congr 1; apply List.map_congr_left
                intro k _; congr 1; omega
              rw [hrange_eq] at hih
              exact hih

private theorem exp_neg24_le : Real.exp (-24 : ℝ) ≤ (1 / 2 : ℝ) ^ 34 := by
  have h1 : Real.exp (-(1 / 4 : ℝ)) ≤ 25 / 32 := by
    have h := (expNegPoly_bounds 2 (1 / 4 : ℝ) (by norm_num)).1 ⟨1, rfl⟩
    have hval : expNegPoly 2 (1 / 4 : ℝ) = 25 / 32 := by
      simp only [expNegPoly, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial]
    linarith
  have h2 : Real.exp (-24 : ℝ) = (Real.exp (-(1 / 4 : ℝ))) ^ 96 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h2]
  calc (Real.exp (-(1 / 4 : ℝ))) ^ 96
      ≤ (25 / 32 : ℝ) ^ 96 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 96
    _ ≤ (1 / 2 : ℝ) ^ 34 := by norm_num

private theorem lyFactor_sound :
    ((S1 - (S1 >>> 34) : ℕ) : ℝ) / (S1 : ℝ) ≤ 1 - Real.exp (-24 : ℝ) := by
  have hS := S1_pos
  have hsh : ((S1 >>> 34 : ℕ) : ℝ) / (S1 : ℝ) = (1 / 2 : ℝ) ^ 34 := by
    have hdiv : S1 >>> 34 = 2 ^ (B1 - 34) := by
      rw [S1_eq_pow, Nat.shiftRight_eq_div_pow, Nat.pow_div (by norm_num [B1]) (by norm_num)]
    rw [hdiv, S1_eq_pow]
    have hpow : (2 : ℝ) ^ B1 = (2 : ℝ) ^ (B1 - 34) * (2 : ℝ) ^ 34 := by
      rw [← pow_add]; congr 1
    push_cast
    rw [hpow, one_div, inv_pow, div_eq_mul_inv, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (B1 - 34) ≠ 0), one_mul]
  have hle : S1 >>> 34 ≤ S1 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt hS), hsh]
  linarith [exp_neg24_le]

private theorem varMagLoop_sound :
    ∀ (fuel m : ℕ) (rLo rHi : List ℕ) (lyLo acc : ℕ),
      0 < m →
      ListBracket rLo rHi ((List.range (fuel + 1)).map (diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m - 1))) →
      (lyLo : ℝ) / (S1 : ℝ) ≤ (1 - Real.exp (-24 : ℝ)) ^ (m - 1) →
      (varMagLoop fuel m rLo rHi lyLo acc : ℝ) / (S1 : ℝ) ≤
        (acc : ℝ) / (S1 : ℝ) + ∑ k ∈ Finset.range fuel,
          ((1 - Real.exp (-24 : ℝ)) ^ (m + k) / ((m + k : ℕ) : ℝ)) *
            (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + k)) ^ 2
  | 0, _, _, _, _, acc, _, _, _ => by
      change (acc : ℝ) / (S1 : ℝ) ≤ (acc : ℝ) / (S1 : ℝ) + ∑ _k ∈ Finset.range 0, _
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, le_refl]
  | fuel + 1, m, rLo, rHi, lyLo, acc, hm, hbr, hly => by
      have hS := S1_pos
      have hm1 : m - 1 + 1 = m := by omega
      have hbr0 : ListBracket rLo rHi ((List.range ((fuel + 1) + 1)).map
          (fun k => diffTable uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m - 1) (0 + k))) := by
        simpa using hbr
      have hfwd := fwdDiffAux_sound (m - 1) (fuel + 1) 0 rLo rHi [] [] [] hbr0
        ⟨rfl, rfl, fun i hi => by simp at hi⟩
      simp only [List.reverse_nil, List.nil_append, Nat.zero_add, hm1] at hfwd
      set nxt := fwdDiffAux rLo rHi [] []
      set mmLo := match nxt.1 with | x :: _ => x | [] => 0
      have hmmLo_le : (mmLo : ℝ) / (S1 : ℝ) ≤ momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m := by
        have h0 := hfwd.2.2 0 (by simp)
        simp only [List.getElem_map, List.getElem_range, diffTable_col_zero] at h0
        have hhead : mmLo = nxt.1.getD 0 0 := by dsimp only [mmLo]; cases nxt.1 <;> rfl
        rw [hhead]; exact h0.1
      have hly_step : (mulLo1 lyLo (S1 - (S1 >>> 34)) : ℝ) / (S1 : ℝ) ≤ (1 - Real.exp (-24 : ℝ)) ^ m := by
        have hpow : (1 - Real.exp (-24 : ℝ)) ^ m = (1 - Real.exp (-24 : ℝ)) ^ (m - 1) * (1 - Real.exp (-24 : ℝ)) := by
          rw [← pow_succ, hm1]
        rw [hpow]
        exact mulLo1_sound hly lyFactor_sound
      set nLyLo := mulLo1 lyLo (S1 - (S1 >>> 34))
      set term := (mulLo1 nLyLo (mulLo1 mmLo mmLo)) / m
      have hterm_le : (term : ℝ) / (S1 : ℝ) ≤
          ((1 - Real.exp (-24 : ℝ)) ^ m / (m : ℝ)) *
            (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m) ^ 2 := by
        have hsq : (mulLo1 mmLo mmLo : ℝ) / (S1 : ℝ) ≤
            (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m) ^ 2 := by
          rw [sq]; exact mulLo1_sound hmmLo_le hmmLo_le
        have hprod : (mulLo1 nLyLo (mulLo1 mmLo mmLo) : ℝ) / (S1 : ℝ) ≤
            (1 - Real.exp (-24 : ℝ)) ^ m * (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m) ^ 2 :=
          mulLo1_sound hly_step hsq
        calc (term : ℝ) / (S1 : ℝ)
            ≤ ((mulLo1 nLyLo (mulLo1 mmLo mmLo) : ℝ) / (m : ℝ)) / (S1 : ℝ) :=
              div_le_div_of_nonneg_right (natDiv_le_div _ m hm) (le_of_lt hS)
          _ = ((mulLo1 nLyLo (mulLo1 mmLo mmLo) : ℝ) / (S1 : ℝ)) / (m : ℝ) := by ring
          _ ≤ ((1 - Real.exp (-24 : ℝ)) ^ m *
                (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m) ^ 2) / (m : ℝ) :=
              div_le_div_of_nonneg_right hprod (by positivity)
          _ = _ := by ring
      have hih := varMagLoop_sound fuel (m + 1) nxt.1 nxt.2 nLyLo (acc + term) (by omega)
        (by simpa using hfwd) (by simpa using hly_step)
      have hsum_split : ∑ k ∈ Finset.range (fuel + 1),
          ((1 - Real.exp (-24 : ℝ)) ^ (m + k) / ((m + k : ℕ) : ℝ)) *
            (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + k)) ^ 2 =
          ((1 - Real.exp (-24 : ℝ)) ^ m / (m : ℝ)) *
            (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) m) ^ 2 +
          ∑ k ∈ Finset.range fuel,
            ((1 - Real.exp (-24 : ℝ)) ^ (m + 1 + k) / ((m + 1 + k : ℕ) : ℝ)) *
              (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1 + k)) ^ 2 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show m + (k + 1) = m + 1 + k by omega]
      rw [hsum_split]
      have hvar_eq : varMagLoop (fuel + 1) m rLo rHi lyLo acc =
          varMagLoop fuel (m + 1) nxt.1 nxt.2 nLyLo (acc + term) := by
        conv_lhs => unfold varMagLoop
      rw [hvar_eq]
      have hcast : ((acc + term : ℕ) : ℝ) / (S1 : ℝ) = (acc : ℝ) / (S1 : ℝ) + (term : ℝ) / (S1 : ℝ) := by
        push_cast; rw [add_div]
      linarith

private theorem varBound56_sound :
    (varBound56 : ℝ) / (S2 : ℝ) ≤
      ∑ m ∈ Finset.range M_CERT,
        ((1 - Real.exp (-24 : ℝ)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1)) ^ 2 := by
  have hinit : ListBracket (pairsData.map fun _ => S1) (pairsData.map fun _ => S1)
      (pairsReal.map fun r => r.2 ^ 0) := by
    have hS := S1_pos
    refine ⟨by simp [pairsData_spec.1], by simp [pairsData_spec.1], fun i hi => ?_⟩
    have hget : (pairsData.map fun _ => S1).getD i 0 = S1 := by
      rw [List.getD_eq_getElem _ _ (by simp [pairsData_spec.1] at hi ⊢; exact hi), List.getElem_map]
    rw [hget, div_self (ne_of_gt hS), List.getElem_map]
    simp
  have hepi := buildEpiLoop_sound (M_CERT + 1) 0 (pairsData.map fun _ => S1)
    (pairsData.map fun _ => S1) [] [] hinit ⟨rfl, rfl, fun i hi => by simp at hi⟩
  obtain ⟨epi, hepi_eq⟩ : ∃ e, buildEpiLoop pairsData (M_CERT + 1)
      (pairsData.map fun _ => S1) (pairsData.map fun _ => S1) [] [] = e := ⟨_, rfl⟩
  rw [hepi_eq] at hepi
  simp only [Nat.zero_add] at hepi
  have hvar := varMagLoop_sound M_CERT 1 epi.1 epi.2 S1 0
    (by norm_num) hepi (by simp [div_self (ne_of_gt S1_pos)])
  obtain ⟨V, hV_eq⟩ : ∃ v, varMagLoop M_CERT 1 epi.1 epi.2 S1 0 = v := ⟨_, rfl⟩
  rw [hV_eq] at hvar
  simp only [Nat.cast_zero, zero_div, zero_add] at hvar
  have hsum_eq : ∑ k ∈ Finset.range M_CERT,
      ((1 - Real.exp (-24 : ℝ)) ^ (1 + k) / ((1 + k : ℕ) : ℝ)) *
        (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (1 + k)) ^ 2 =
      ∑ m ∈ Finset.range M_CERT,
        ((1 - Real.exp (-24 : ℝ)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
          (momentVal uCert piCert (ALPHA_NUM / ALPHA_DEN : ℝ) (m + 1)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
  rw [hsum_eq] at hvar
  refine le_trans ?_ hvar
  have hfin : ∀ e : List ℕ × List ℕ, varBound56Finish e = (varMagLoop M_CERT 1 e.1 e.2 S1 0) >>> (B1 - B2) := by
    rintro ⟨eLo, eHi⟩; rfl
  have hvb : varBound56 = V >>> (B1 - B2) := by
    change varBound56Finish (buildEpiLoop pairsData (M_CERT + 1)
      (pairsData.map fun _ => S1) (pairsData.map fun _ => S1) [] []) = _
    rw [hepi_eq, hfin, hV_eq]
  rw [hvb]
  have hsh : ((V >>> (B1 - B2) : ℕ) : ℝ) / (S2 : ℝ) ≤ (V : ℝ) / (S1 : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]
    have h1 := natDiv_le_div V (2 ^ (B1 - B2)) (by positivity)
    have hS12 : (S1 : ℝ) = (S2 : ℝ) * ((2 ^ (B1 - B2) : ℕ) : ℝ) := by
      rw [S1_eq_pow, S2_eq_pow]; push_cast; rw [← pow_add]; congr 1
    calc ((V / 2 ^ (B1 - B2) : ℕ) : ℝ) / (S2 : ℝ)
        ≤ ((V : ℝ) / ((2 ^ (B1 - B2) : ℕ) : ℝ)) / (S2 : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt S2_pos)
      _ = (V : ℝ) / (S1 : ℝ) := by rw [hS12]; ring
  exact hsh


private theorem negLogSmallLoop_sound (sHi : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsHi : s ≤ (sHi : ℝ) / (S2 : ℝ)) :
    ∀ (fuel p pw acc : ℕ), 0 < p →
      s ^ (p - 1) ≤ (pw : ℝ) / (S2 : ℝ) →
      (acc : ℝ) / (S2 : ℝ) + ∑ k ∈ Finset.range fuel, s ^ (p + k) / ((p + k : ℕ) : ℝ) ≤
        (negLogSmallLoop sHi fuel p pw acc : ℝ) / (S2 : ℝ)
  | 0, _, _, acc, _, _ => by
      change (acc : ℝ) / (S2 : ℝ) + ∑ _k ∈ Finset.range 0, _ ≤ (acc : ℝ) / (S2 : ℝ)
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, le_refl]
  | fuel + 1, p, pw, acc, hp, hpw => by
      have hS := S2_pos
      have hp1 : p - 1 + 1 = p := by omega
      have hnpw : s ^ p ≤ (mulHi2 pw sHi : ℝ) / (S2 : ℝ) := by
        have : s ^ p = s ^ (p - 1) * s := by rw [← pow_succ, hp1]
        rw [this]; exact mulHi2_sound (pow_nonneg hs0 _) hs0 hpw hsHi
      have hterm : s ^ p / (p : ℝ) ≤ (divCeil (mulHi2 pw sHi) p : ℝ) / (S2 : ℝ) := by
        calc s ^ p / (p : ℝ)
            ≤ ((mulHi2 pw sHi : ℝ) / (S2 : ℝ)) / (p : ℝ) :=
              div_le_div_of_nonneg_right hnpw (by positivity)
          _ = ((mulHi2 pw sHi : ℝ) / (p : ℝ)) / (S2 : ℝ) := by ring
          _ ≤ (divCeil (mulHi2 pw sHi) p : ℝ) / (S2 : ℝ) :=
              div_le_div_of_nonneg_right (div_le_divCeil _ p hp) (le_of_lt hS)
      have hih := negLogSmallLoop_sound sHi hs0 hsHi fuel (p + 1) (mulHi2 pw sHi)
        (acc + divCeil (mulHi2 pw sHi) p) (by omega) (by simpa using hnpw)
      have hsum : ∑ k ∈ Finset.range (fuel + 1), s ^ (p + k) / ((p + k : ℕ) : ℝ) =
          s ^ p / (p : ℝ) + ∑ k ∈ Finset.range fuel, s ^ (p + 1 + k) / ((p + 1 + k : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ', add_comm]; simp only [Nat.add_zero]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [show p + (k + 1) = p + 1 + k by omega]
      have hcast : ((acc + divCeil (mulHi2 pw sHi) p : ℕ) : ℝ) / (S2 : ℝ) =
          (acc : ℝ) / (S2 : ℝ) + (divCeil (mulHi2 pw sHi) p : ℝ) / (S2 : ℝ) := by
        push_cast; rw [add_div]
      change _ ≤ (negLogSmallLoop sHi fuel (p + 1) (mulHi2 pw sHi) (acc + divCeil (mulHi2 pw sHi) p) : ℝ) / (S2 : ℝ)
      linarith

private theorem negLogSmallHi_sound {sHi : ℕ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs12 : s ≤ 1 / 2) (hsHi : s ≤ (sHi : ℝ) / (S2 : ℝ)) :
    -Real.log (1 - s) ≤ (negLogSmallHi sHi : ℝ) / (S2 : ℝ) := by
  have htay := neg_taylor_sub_rem_le_log_one_sub 40 hs0 hs12 (by norm_num : (1 / 2 : ℝ) < 1)
  have hloop := negLogSmallLoop_sound sHi hs0 hsHi 40 1 S2 0 (by norm_num)
    (by simp [div_self (ne_of_gt S2_pos)])
  obtain ⟨L, hL_eq⟩ : ∃ l, negLogSmallLoop sHi 40 1 S2 0 = l := ⟨_, rfl⟩
  rw [hL_eq] at hloop
  simp only [Nat.cast_zero, zero_div, zero_add] at hloop
  have hsum_eq : ∑ k ∈ Finset.range 40, s ^ (1 + k) / ((1 + k : ℕ) : ℝ) =
      ∑ p ∈ Finset.range 40, s ^ (p + 1) / ((p + 1 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
  rw [hsum_eq] at hloop
  have hrem : (1 / 2 : ℝ) ^ (40 + 1) / (1 - 1 / 2) = ((S2 >>> 40 : ℕ) : ℝ) / (S2 : ℝ) := by
    have hdiv : S2 >>> 40 = 2 ^ (B2 - 40) := by
      rw [S2_eq_pow, Nat.shiftRight_eq_div_pow, Nat.pow_div (by norm_num [B2]) (by norm_num)]
    rw [hdiv, S2_eq_pow]
    push_cast
    have : (2 : ℝ) ^ B2 = (2 : ℝ) ^ (B2 - 40) * (2 : ℝ) ^ 40 := by rw [← pow_add]; congr 1
    rw [this]; field_simp [show (2 : ℝ) ^ (B2 - 40) ≠ 0 by positivity]; ring
  have hns : negLogSmallHi sHi = L + (S2 >>> 40) := by
    unfold negLogSmallHi; rw [hL_eq]
  rw [hns]
  push_cast; rw [add_div]
  linarith

private theorem log2Hi_sound : Real.log 2 ≤ (log2Hi : ℝ) / (S2 : ℝ) := by
  have h1 : Real.log 2 = -Real.log (1 - (1 / 2 : ℝ)) := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [h1]
  refine negLogSmallHi_sound (by norm_num) le_rfl ?_
  have hdiv : S2 >>> 1 = 2 ^ (B2 - 1) := by
    rw [S2_eq_pow, Nat.shiftRight_eq_div_pow, Nat.pow_div (by norm_num [B2]) (by norm_num)]
  rw [hdiv, S2_eq_pow]; push_cast
  have : (2 : ℝ) ^ B2 = (2 : ℝ) ^ (B2 - 1) * 2 := by rw [← pow_succ]; congr 1
  rw [this]; field_simp [show (2 : ℝ) ^ (B2 - 1) ≠ 0 by positivity]; exact le_rfl

private theorem negLogOneSubHi_sound {u3 : ℕ} (hu3 : u3 ≤ 874999999) :
    -Real.log (1 - (u3 : ℝ) / 1000000000) ≤ (negLogOneSubHi u3 : ℝ) / (S2 : ℝ) := by
  set r0 := 1000000000 - u3
  have hr0_pos : 125000001 ≤ r0 := by omega
  have hr0_le : r0 ≤ 1000000000 := by omega
  have hstep : ∀ r k : ℕ, r ≤ 1000000000 →
      let p := scaleHalveStep r k
      p.1 ≤ 1000000000 ∧ (p.1 : ℝ) = (r : ℝ) * (2 : ℝ) ^ (p.2 - k) ∧ k ≤ p.2 := by
    intro r k hr
    unfold scaleHalveStep
    split_ifs with h
    · refine ⟨h, ?_, by omega⟩
      simp only [Nat.add_sub_cancel_left, pow_one]; push_cast; ring
    · refine ⟨hr, ?_, le_rfl⟩
      simp
  set p1 := scaleHalveStep r0 0
  set p2 := scaleHalveStep p1.1 p1.2
  set p3 := scaleHalveStep p2.1 p2.2
  have h1 := hstep r0 0 hr0_le
  have h2 := hstep p1.1 p1.2 h1.1
  have h3 := hstep p2.1 p2.2 h2.1
  have hr3_ge : 500000000 ≤ p3.1 := by
    simp only [p3, p2, p1, scaleHalveStep]
    split_ifs <;> omega
  have hr3_eq : (p3.1 : ℝ) = (r0 : ℝ) * (2 : ℝ) ^ p3.2 := by
    have hpow : (2 : ℝ) ^ p3.2 = (2 : ℝ) ^ (p1.2 - 0) * (2 : ℝ) ^ (p2.2 - p1.2) * (2 : ℝ) ^ (p3.2 - p2.2) := by
      rw [← pow_add, ← pow_add]; congr 1
      have h01 : 0 ≤ p1.2 := h1.2.2
      have h12 : p1.2 ≤ p2.2 := h2.2.2
      have h23 : p2.2 ≤ p3.2 := h3.2.2
      omega
    rw [h3.2.1, h2.2.1, h1.2.1, hpow]; ring
  have hr0_r : (r0 : ℝ) / 1000000000 = 1 - (u3 : ℝ) / 1000000000 := by
    have : (r0 : ℝ) = 1000000000 - (u3 : ℝ) := by
      simpa using Nat.cast_sub (R := ℝ) (show u3 ≤ 1000000000 by omega)
    rw [this]; ring
  set s' : ℝ := 1 - (p3.1 : ℝ) / 1000000000
  have hs'_nn : 0 ≤ s' := by
    have : (p3.1 : ℝ) ≤ 1000000000 := by exact_mod_cast h3.1
    simp only [s']; linarith
  have hs'_le12 : s' ≤ 1 / 2 := by
    have : (500000000 : ℝ) ≤ (p3.1 : ℝ) := by exact_mod_cast hr3_ge
    simp only [s']; linarith
  have hlog_eq : -Real.log (1 - (u3 : ℝ) / 1000000000) = (p3.2 : ℝ) * Real.log 2 + (-Real.log (1 - s')) := by
    have hr0_pos_r : (0 : ℝ) < (r0 : ℝ) / 1000000000 := by positivity
    have h1ms' : 1 - s' = ((r0 : ℝ) / 1000000000) * (2 : ℝ) ^ p3.2 := by
      simp only [s']; rw [hr3_eq]; ring
    rw [← hr0_r, h1ms', Real.log_mul (ne_of_gt hr0_pos_r) (by positivity), Real.log_pow]
    ring
  set sPrimeHi := divCeil ((1000000000 - p3.1) * S2) 1000000000
  have hs'_hi : s' ≤ (sPrimeHi : ℝ) / (S2 : ℝ) := by
    have hS := S2_pos
    have hsub : ((1000000000 - p3.1 : ℕ) : ℝ) = 1000000000 - (p3.1 : ℝ) := by
      simpa using Nat.cast_sub (R := ℝ) h3.1
    have h1 := div_le_divCeil ((1000000000 - p3.1) * S2) 1000000000 (by norm_num)
    calc s' = (((1000000000 - p3.1) * S2 : ℕ) : ℝ) / 1000000000 / (S2 : ℝ) := by
          simp only [s']; push_cast; rw [hsub]; field_simp [ne_of_gt hS]
      _ ≤ (sPrimeHi : ℝ) / (S2 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
  have hsmall := negLogSmallHi_sound hs'_nn hs'_le12 hs'_hi
  have hk2 := mul_le_mul_of_nonneg_left log2Hi_sound (Nat.cast_nonneg p3.2)
  have hnxt : ∀ p : ℕ × ℕ, scaleHalveNext p = scaleHalveStep p.1 p.2 := by rintro ⟨r, k⟩; rfl
  have hfin : ∀ p : ℕ × ℕ, negLogOneSubFinish p =
      p.2 * log2Hi + negLogSmallHi (divCeil ((1000000000 - p.1) * S2) 1000000000) := by
    rintro ⟨r3, k3⟩; rfl
  have heval : negLogOneSubHi u3 = p3.2 * log2Hi + negLogSmallHi sPrimeHi := by
    change negLogOneSubFinish (scaleHalveNext (scaleHalveNext p1)) = _
    rw [hnxt, hnxt, hfin]
  rw [heval, hlog_eq]
  push_cast; rw [add_div, mul_div_assoc]
  linarith

private theorem clWeightedLoopC_succ (ua ub wab fuel c acc : ℕ) :
    clWeightedLoopC ua ub wab (fuel + 1) c acc =
      clWeightedLoopC ua ub wab fuel (c + 1) (negLogOneSubHi (ua * ub * uNat c) * (wab * wNat c) + acc) := rfl

private theorem clWeightedLoopB_succ (ua wa fuel b acc : ℕ) :
    clWeightedLoopB ua wa (fuel + 1) b acc =
      clWeightedLoopB ua wa fuel (b + 1) (clWeightedLoopC ua (uNat b) (wa * wNat b) 10 0 0 + acc) := rfl

private theorem clWeightedLoopA_succ (fuel a acc : ℕ) :
    clWeightedLoopA (fuel + 1) a acc =
      clWeightedLoopA fuel (a + 1) (clWeightedLoopB (uNat a) (wNat a) 10 0 0 + acc) := rfl

private theorem huNat_le_954 (i : ℕ) (hi : i < 10) : uNat i ≤ 954 := by
  interval_cases i <;> norm_num [uNat, uList]

private theorem clLoopC_sound (a b : ℕ) (ha : a < 10) (hb : b < 10) (fuel : ℕ) :
    ∀ (c acc : ℕ), c + fuel ≤ 10 →
      (acc : ℝ) / (S2 : ℝ) + ∑ k ∈ Finset.range fuel,
        (wNat a * wNat b * wNat (c + k) : ℝ) *
          (-Real.log (1 - (uNat a * uNat b * uNat (c + k) : ℝ) / 1000000000)) ≤
      (clWeightedLoopC (uNat a) (uNat b) (wNat a * wNat b) fuel c acc : ℝ) / (S2 : ℝ) := by
  induction fuel with
  | zero => intro _ _ _; simp only [Finset.range_zero, Finset.sum_empty, add_zero]; exact le_rfl
  | succ fuel ih =>
    intro c acc hcf
    have hc : c < 10 := by omega
    have hu3 : uNat a * uNat b * uNat c ≤ 874999999 := by
      have h12 : uNat a * uNat b ≤ 954 * 954 := Nat.mul_le_mul (huNat_le_954 a ha) (huNat_le_954 b hb)
      have h123 : uNat a * uNat b * uNat c ≤ 954 * 954 * 954 := Nat.mul_le_mul h12 (huNat_le_954 c hc)
      omega
    have hlog := negLogOneSubHi_sound hu3
    obtain ⟨t, ht_eq⟩ : ∃ t, negLogOneSubHi (uNat a * uNat b * uNat c) = t := ⟨_, rfl⟩
    rw [ht_eq] at hlog
    have hlog' : -Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000) ≤ (t : ℝ) / (S2 : ℝ) := by
      simpa only [Nat.cast_mul] using hlog
    have hterm : (wNat a * wNat b * wNat c : ℝ) *
        (-Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000)) ≤
        ((t * (wNat a * wNat b * wNat c) : ℕ) : ℝ) / (S2 : ℝ) := by
      calc (wNat a * wNat b * wNat c : ℝ) *
            (-Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000))
          ≤ (wNat a * wNat b * wNat c : ℝ) * ((t : ℝ) / (S2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog' (by positivity)
        _ = ((t * (wNat a * wNat b * wNat c) : ℕ) : ℝ) / (S2 : ℝ) := by
            push_cast; ring
    have hih := ih (c + 1) (t * (wNat a * wNat b * wNat c) + acc) (by omega)
    have hsum : ∑ k ∈ Finset.range (fuel + 1),
        (wNat a * wNat b * wNat (c + k) : ℝ) *
          (-Real.log (1 - (uNat a * uNat b * uNat (c + k) : ℝ) / 1000000000)) =
        (wNat a * wNat b * wNat c : ℝ) *
          (-Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000)) +
        ∑ k ∈ Finset.range fuel,
          (wNat a * wNat b * wNat (c + 1 + k) : ℝ) *
            (-Real.log (1 - (uNat a * uNat b * uNat (c + 1 + k) : ℝ) / 1000000000)) := by
      rw [Finset.sum_range_succ', add_comm]; simp only [Nat.add_zero]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => by rw [show c + (k + 1) = c + 1 + k by omega])
    rw [clWeightedLoopC_succ, ht_eq]
    have hcast : ((t * (wNat a * wNat b * wNat c) + acc : ℕ) : ℝ) / (S2 : ℝ) =
        ((t * (wNat a * wNat b * wNat c) : ℕ) : ℝ) / (S2 : ℝ) + (acc : ℝ) / (S2 : ℝ) := by
      push_cast; rw [add_div]
    linarith

private theorem clLoopB_sound (a : ℕ) (ha : a < 10) (fuel : ℕ) :
    ∀ (b acc : ℕ), b + fuel ≤ 10 →
      (acc : ℝ) / (S2 : ℝ) + ∑ j ∈ Finset.range fuel, ∑ c ∈ Finset.range 10,
        (wNat a * wNat (b + j) * wNat c : ℝ) *
          (-Real.log (1 - (uNat a * uNat (b + j) * uNat c : ℝ) / 1000000000)) ≤
      (clWeightedLoopB (uNat a) (wNat a) fuel b acc : ℝ) / (S2 : ℝ) := by
  induction fuel with
  | zero => intro _ _ _; simp only [Finset.range_zero, Finset.sum_empty, add_zero]; exact le_rfl
  | succ fuel ih =>
    intro b acc hbf
    have hsub := clLoopC_sound a b ha (by omega) 10 0 0 (by omega)
    obtain ⟨sub, hsub_eq⟩ : ∃ s, clWeightedLoopC (uNat a) (uNat b) (wNat a * wNat b) 10 0 0 = s := ⟨_, rfl⟩
    rw [hsub_eq] at hsub
    simp only [Nat.cast_zero, zero_div, zero_add] at hsub
    have hih := ih (b + 1) (sub + acc) (by omega)
    have hsum : ∑ j ∈ Finset.range (fuel + 1), ∑ c ∈ Finset.range 10,
        (wNat a * wNat (b + j) * wNat c : ℝ) *
          (-Real.log (1 - (uNat a * uNat (b + j) * uNat c : ℝ) / 1000000000)) =
        (∑ c ∈ Finset.range 10, (wNat a * wNat b * wNat c : ℝ) *
          (-Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000))) +
        ∑ j ∈ Finset.range fuel, ∑ c ∈ Finset.range 10,
          (wNat a * wNat (b + 1 + j) * wNat c : ℝ) *
            (-Real.log (1 - (uNat a * uNat (b + 1 + j) * uNat c : ℝ) / 1000000000)) := by
      rw [Finset.sum_range_succ', add_comm]; simp only [Nat.add_zero]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by rw [show b + (j + 1) = b + 1 + j by omega])
    rw [clWeightedLoopB_succ, hsub_eq]
    have hcast : ((sub + acc : ℕ) : ℝ) / (S2 : ℝ) = (sub : ℝ) / (S2 : ℝ) + (acc : ℝ) / (S2 : ℝ) := by
      push_cast; rw [add_div]
    linarith

private theorem clLoopA_sound (fuel : ℕ) :
    ∀ (a acc : ℕ), a + fuel ≤ 10 →
      (acc : ℝ) / (S2 : ℝ) + ∑ i ∈ Finset.range fuel, ∑ b ∈ Finset.range 10, ∑ c ∈ Finset.range 10,
        (wNat (a + i) * wNat b * wNat c : ℝ) *
          (-Real.log (1 - (uNat (a + i) * uNat b * uNat c : ℝ) / 1000000000)) ≤
      (clWeightedLoopA fuel a acc : ℝ) / (S2 : ℝ) := by
  induction fuel with
  | zero => intro _ _ _; simp only [Finset.range_zero, Finset.sum_empty, add_zero]; exact le_rfl
  | succ fuel ih =>
    intro a acc haf
    have hsub := clLoopB_sound a (by omega) 10 0 0 (by omega)
    obtain ⟨sub, hsub_eq⟩ : ∃ s, clWeightedLoopB (uNat a) (wNat a) 10 0 0 = s := ⟨_, rfl⟩
    rw [hsub_eq] at hsub
    simp only [Nat.cast_zero, zero_div, zero_add] at hsub
    have hih := ih (a + 1) (sub + acc) (by omega)
    have hsum : ∑ i ∈ Finset.range (fuel + 1), ∑ b ∈ Finset.range 10, ∑ c ∈ Finset.range 10,
        (wNat (a + i) * wNat b * wNat c : ℝ) *
          (-Real.log (1 - (uNat (a + i) * uNat b * uNat c : ℝ) / 1000000000)) =
        (∑ b ∈ Finset.range 10, ∑ c ∈ Finset.range 10, (wNat a * wNat b * wNat c : ℝ) *
          (-Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000))) +
        ∑ i ∈ Finset.range fuel, ∑ b ∈ Finset.range 10, ∑ c ∈ Finset.range 10,
          (wNat (a + 1 + i) * wNat b * wNat c : ℝ) *
            (-Real.log (1 - (uNat (a + 1 + i) * uNat b * uNat c : ℝ) / 1000000000)) := by
      rw [Finset.sum_range_succ', add_comm]; simp only [Nat.add_zero]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [show a + (i + 1) = a + 1 + i by omega])
    rw [clWeightedLoopA_succ, hsub_eq]
    have hcast : ((sub + acc : ℕ) : ℝ) / (S2 : ℝ) = (sub : ℝ) / (S2 : ℝ) + (acc : ℝ) / (S2 : ℝ) := by
      push_cast; rw [add_div]
    linarith

private theorem clBound56_sound :
    -2 * (ALPHA_NUM / ALPHA_DEN : ℝ) * clauseLogTerm uCert piCert 24 ≤
      (clBound56 : ℝ) / (S2 : ℝ) := by
  have hS := S2_pos
  have huNat_le : ∀ i < 10, uNat i ≤ 954 := huNat_le_954
  have htot := clLoopA_sound 10 0 0 (by norm_num)
  obtain ⟨A, hA_eq⟩ : ∃ a, clWeightedLoopA 10 0 0 = a := ⟨_, rfl⟩
  rw [hA_eq] at htot
  simp only [Nat.cast_zero, zero_div, zero_add] at htot
  have hcl_le : -clauseLogTerm uCert piCert 24 ≤
      (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10, ∑ c ∈ Finset.range 10,
        (wNat a * wNat b * wNat c : ℝ) *
          (-Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000))) / 1000000000 := by
    rw [clauseLogTerm_def]
    have hneg : -(∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10,
        piCert a * piCert b * piCert c *
          Real.log (1 - (1 - Real.exp (-24 : ℝ)) * (uCert a * uCert b * uCert c))) =
        ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10,
          piCert a * piCert b * piCert c *
            (-Real.log (1 - (1 - Real.exp (-24 : ℝ)) * (uCert a * uCert b * uCert c))) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    rw [hneg]
    have hterm_le : ∀ a b c : Fin 10,
        piCert a * piCert b * piCert c *
          (-Real.log (1 - (1 - Real.exp (-24 : ℝ)) * (uCert a * uCert b * uCert c))) ≤
        ((wNat a.1 * wNat b.1 * wNat c.1 : ℝ) *
          (-Real.log (1 - (uNat a.1 * uNat b.1 * uNat c.1 : ℝ) / 1000000000))) / 1000000000 := by
      intro a b c
      have hu3 : uCert a * uCert b * uCert c = (uNat a.1 * uNat b.1 * uNat c.1 : ℝ) / 1000000000 := by
        simp only [uCert]; ring
      have hu3_lt1 : uCert a * uCert b * uCert c < 1 := by
        have h1 : uNat a.1 ≤ 954 := huNat_le a.1 a.2
        have h2 : uNat b.1 ≤ 954 := huNat_le b.1 b.2
        have h3 : uNat c.1 ≤ 954 := huNat_le c.1 c.2
        have h1r : (uNat a.1 : ℝ) ≤ 954 := by exact_mod_cast h1
        have h2r : (uNat b.1 : ℝ) ≤ 954 := by exact_mod_cast h2
        have h3r : (uNat c.1 : ℝ) ≤ 954 := by exact_mod_cast h3
        rw [hu3]
        have : (uNat a.1 : ℝ) * (uNat b.1 : ℝ) * (uNat c.1 : ℝ) ≤ 954 * 954 * 954 := by
          have : (uNat a.1 : ℝ) * (uNat b.1 : ℝ) ≤ 954 * 954 :=
            mul_le_mul h1r h2r (Nat.cast_nonneg _) (by norm_num)
          exact mul_le_mul this h3r (Nat.cast_nonneg _) (by norm_num)
        linarith
      have hlog_le : -Real.log (1 - (1 - Real.exp (-24 : ℝ)) * (uCert a * uCert b * uCert c)) ≤
          -Real.log (1 - uCert a * uCert b * uCert c) := by
        have harg : 1 - uCert a * uCert b * uCert c ≤
            1 - (1 - Real.exp (-24 : ℝ)) * (uCert a * uCert b * uCert c) := by
          have hnn : 0 ≤ uCert a * uCert b * uCert c :=
            mul_nonneg (mul_nonneg (uCert_nonneg a) (uCert_nonneg b)) (uCert_nonneg c)
          nlinarith [Real.exp_pos (-24 : ℝ)]
        have := Real.log_le_log (by linarith) harg
        linarith
      have hw3 : piCert a * piCert b * piCert c = (wNat a.1 * wNat b.1 * wNat c.1 : ℝ) / 1000000000 := by
        simp only [piCert]; ring
      rw [hw3, ← hu3, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (by norm_num)
    calc ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10,
          piCert a * piCert b * piCert c *
            (-Real.log (1 - (1 - Real.exp (-24 : ℝ)) * (uCert a * uCert b * uCert c)))
        ≤ ∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10,
          ((wNat a.1 * wNat b.1 * wNat c.1 : ℝ) *
            (-Real.log (1 - (uNat a.1 * uNat b.1 * uNat c.1 : ℝ) / 1000000000))) / 1000000000 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => hterm_le a b c
      _ = (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10, ∑ c ∈ Finset.range 10,
            (wNat a * wNat b * wNat c : ℝ) *
              (-Real.log (1 - (uNat a * uNat b * uNat c : ℝ) / 1000000000))) / 1000000000 := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          refine congrArg (· * (1000000000 : ℝ)⁻¹) ?_
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun b _ => ?_
          exact Fin.sum_univ_eq_sum_range
            (fun c => (wNat a.1 * wNat b.1 * wNat c : ℝ) *
              (-Real.log (1 - (uNat a.1 * uNat b.1 * uNat c : ℝ) * 1000000000⁻¹))) 10
  have h1 : -2 * (ALPHA_NUM / ALPHA_DEN : ℝ) * clauseLogTerm uCert piCert 24 ≤
      2 * (ALPHA_NUM / ALPHA_DEN : ℝ) * (((A : ℝ) / (S2 : ℝ)) / 1000000000) := by
    have hmul := mul_le_mul_of_nonneg_left (hcl_le.trans (div_le_div_of_nonneg_right htot (by norm_num)))
      (by norm_num [ALPHA_NUM, ALPHA_DEN] : (0 : ℝ) ≤ 2 * (ALPHA_NUM / ALPHA_DEN : ℝ))
    linarith
  have h2 := div_le_divCeil (2 * ALPHA_NUM * A) (ALPHA_DEN * 1000000000) (by norm_num [ALPHA_DEN])
  have hcb : clBound56 = divCeil (2 * ALPHA_NUM * A) (ALPHA_DEN * 1000000000) := by
    unfold clBound56; rw [hA_eq]
  rw [hcb]
  calc -2 * (ALPHA_NUM / ALPHA_DEN : ℝ) * clauseLogTerm uCert piCert 24
      ≤ 2 * (ALPHA_NUM / ALPHA_DEN : ℝ) * (((A : ℝ) / (S2 : ℝ)) / 1000000000) := h1
    _ = (((2 * ALPHA_NUM * A : ℕ) : ℝ) /
          ((ALPHA_DEN * 1000000000 : ℕ) : ℝ)) / (S2 : ℝ) := by
        push_cast; ring
    _ ≤ (divCeil (2 * ALPHA_NUM * A) (ALPHA_DEN * 1000000000) : ℝ) / (S2 : ℝ) :=
        div_le_div_of_nonneg_right h2 (le_of_lt hS)


public theorem phiBound_cert_neg :
    phiBound uCert piCert (426698 / 100000 : ℝ) (24 : ℝ) 180 < 0 := by
  have hlt_nat : clBound56 < varBound56 := of_decide_eq_true cert_check_true
  have hlt_r : (clBound56 : ℝ) / (S2 : ℝ) < (varBound56 : ℝ) / (S2 : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt_nat) S2_pos
  have hvar := varBound56_sound
  have hcl := clBound56_sound
  rw [phiBound_def]
  have hα : (ALPHA_NUM / ALPHA_DEN : ℝ) = (426698 / 100000 : ℝ) := by
    simp [ALPHA_NUM, ALPHA_DEN]
  have hM : M_CERT = 180 := rfl
  rw [hα, hM] at hvar
  rw [hα] at hcl
  linarith

end Constant52a
