# Random 3-SAT Satisfiability Threshold Upper Bound ($C_{52a} \le 4267/1000 < 4.490$)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of the satisfiability threshold upper bound $C_{52a} \le 4267/1000 = 4.267$ for random 3-SAT formulas of $\lfloor r n \rfloor$ proper clauses on $n$ Boolean variables (`teorth/optimizationproblems` constant `52a`, maintained by Damek Davis, Paata Ivanisvili, and Terence Tao: [constants/52a.html](https://teorth.github.io/optimizationproblems/constants/52a.html)).

In the proper-clause model (`Constant52a.Clause3 n`, of cardinality $8\binom{n}{3}$), $m$ clauses are drawn independently and uniformly with replacement from the set of clauses on three strictly increasing variable indices with arbitrary literal polarities. For every density $r \ge 4267/1000$, the package proves that the satisfiability probability `Constant52a.satProb n ⌊r * n⌋₊` tends to $0$ as $n \to \infty$, yielding `Constant52a.C52aUpperThreshold ≤ 4267 / 1000` and `Constant52a.C52aUpperThreshold < 449 / 100`.

This improves the prior unstarred catalog upper bound $4.490$ of J. Díaz, L. Kirousis, D. Mitsche, and X. Pérez-Giménez (*Theoretical Computer Science* 410 (2009), 2920–2934; `[DKMP2009]`) by $0.223$, and improves the starred catalog upper bound $4.268^*$ of F. Vorobyev (arXiv:2610.10599, 2026; `[Vor2026]`). Sharper entries marked `*` in the catalog reach $4.2667842940288^*$ (`[AV2026]`, D. Achlioptas and F. Vorobyev, arXiv:2611.40512, 2026) and $4.26678429402444381061325^*$ (`[AV2026b]`, D. Achlioptas and F. Vorobyev, arXiv:2612.21251v2, 2026; accompanied by a reported Lean 4 archive at `doi:10.5281/zenodo.25277249`), so this package's $4.267$ bound is weaker than `[AV2026]` and `[AV2026b]`. The present formalization is `unreviewed`.

## Main Statements

The target specification in `Challenge.lean` and the proved theorems in `Solution.lean` match four declarations in namespace `Constant52a`:

- `Constant52a.c52a_card_clause3 : ∀ n : ℕ, Fintype.card (Constant52a.Clause3 n) = 8 * Nat.choose n 3`
- `Constant52a.c52a_unsat_whp : ∀ r : ℝ, (4267 / 1000 : ℝ) ≤ r → Filter.Tendsto (fun n : ℕ => Constant52a.satProb n ⌊r * (n : ℝ)⌋₊) Filter.atTop (nhds 0)`
- `Constant52a.c52a_upper_bound : Constant52a.C52aUpperThreshold ≤ 4267 / 1000`
- `Constant52a.c52a_lt_dkmp2009 : Constant52a.C52aUpperThreshold < 449 / 100`

`Solution.lean` and all imported `Random3SAT` modules contain zero `sorry`, `native_decide`, or `set_option`, and depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `Challenge.lean` intentionally retains four `sorry` placeholders for Comparator signature matching; `comparator.json` supplies the Comparator configuration and is not executed by `lake build`.

## Proof Architecture

The formalization adapts the 1-RSB energetic interpolation framework of S. Franz and M. Leone (*J. Stat. Phys.* 111 (2003), 535–564; `doi:10.1023/a:1022885828956`) and D. Panchenko and M. Talagrand (*Probab. Theory Related Fields* 130 (2004), 319–336; `doi:10.1007/s00440-004-0342-2`) using finite-slot independent `Option`-valued coupling:

1. **`Random3SAT/Statement.lean`**: Defines `Constant52a.Clause3`, `Constant52a.evalClause3`, `Constant52a.isSatisfiable`, `Constant52a.decidableIsSatisfiable`, `Constant52a.satProb`, and `Constant52a.C52aUpperThreshold` matching `Challenge.lean`.
2. **`Random3SAT/ModelTransfer.lean`**: Proves the exact proper-clause count (`Constant52a.c52a_card_clause3_proof`), monotonicity (`Constant52a.satProb_antitone`), transfer from proper clauses `Clause3 n` to ordered with-replacement 3-clauses `Constant52a.RepClause n` of size $8 n^3$ with factor $\exp(6m/n)$ for $n \ge 6$ (`Constant52a.satProb_le_exp_mul_repSatProb`), elementary finite-sum McDiarmid/Hoeffding concentration for the minimum number of violated clauses `Constant52a.minViol` (`Constant52a.repSatProb_le_exp_neg_sq`), and $N$-slot independent Bernoulli-gated coupling (`Constant52a.optAvgMinViol_le_avgMinViol_add_sqrt`) with error at most $\sqrt{Np}$ whenever $Np \le m$.
3. **`Random3SAT/Interpolation.lean`**: Defines the $N$-slot interpolating free energy `Constant52a.Psi` on $t \in [0, 1]$ with inverse temperature $y > 0$ and discrete cavity distribution $(u, \pi)$ on `Fin K`, establishes the endpoint identity at $t = 1$ (`Constant52a.Psi_at_one`), proves finite-order Taylor inequalities for $\log(1 - z)$ (`Constant52a.log_one_sub_le_neg_taylor` and `Constant52a.neg_taylor_sub_rem_le_log_one_sub`), and proves the 1-RSB interpolation inequality (`Constant52a.Psi_one_le_Psi_zero`) using the elementary nonnegativity $(Q_p - B_p)^2 (Q_p + 2 B_p) \ge 0$ with explicit $O(n/N)$ and $O(\lambda_y^{R+1})$ remainder bounds.
4. **`Random3SAT/MomentBound.lean`**: Factorizes `Psi` at $t = 0$ across coordinates into a zero-rounding truncated moment upper bound up to order $M$ (`Constant52a.Psi_at_zero_le_finite_moments`), proves nonnegativity of the forward-difference table `Constant52a.diffTable_nonneg` (avoiding alternating sign cancellation in finite-precision lower bounds), defines the limiting finite-sum bound `Constant52a.phiBound`, and proves the master theorem `Constant52a.unsat_of_phi_neg`: if `phiBound u π α_cert y M < 0` for some $0 < \alpha_{\mathrm{cert}} < \alpha_0$, then `satProb n ⌊α₀ * n⌋₊ → 0` as $n \to \infty$.
5. **`Random3SAT/Certificate.lean`**: Exhibits a 10-point rational distribution `(uCert, piCert)` on `[0, 1)` (`uCert a = uNat a / 1000`, `piCert a = wNat a / 1000`, with $u \in \{39, 126, 238, 328, 403, 512, 560, 734, 817, 954\}/1000$ and weights $w = \{149, 111, 103, 99, 93, 88, 87, 93, 116, 61\}/1000$) at $\alpha_{\mathrm{cert}} = 426698/100000$, $y = 24$, and truncation $M = 180$. Using 224-bit `Nat` fixed-point enclosures for $\exp(-z)$ via alternating Taylor bounds and 12 squarings, exact forward-difference nonnegativity (`diffTable_nonneg`), 56-bit range-reduced upper bounds for $-\log(1 - s)$, and a single `decide +kernel` check, proves `Constant52a.phiBound_cert_neg : phiBound uCert piCert (426698 / 100000) 24 180 < 0`.
6. **`Random3SAT/Main.lean`** and **`Solution.lean`**: Combine `Constant52a.unsat_of_phi_neg`, `Constant52a.phiBound_cert_neg`, and `Constant52a.satProb_antitone` to establish `Random3SAT.c52a_card_clause3_proof`, `Random3SAT.c52a_unsat_whp_proof`, `Random3SAT.c52a_upper_bound_proof`, and `Random3SAT.c52a_lt_dkmp2009_proof`, exported under `Constant52a` in `Solution.lean`.

## Scope & Limitations

- The package establishes the upper satisfiability threshold bound `Constant52a.C52aUpperThreshold ≤ 4267 / 1000`; it does not prove the existence of a sharp threshold constant, nor any lower bound on $C_{52a}$.
- The numerical margin is anchored at $\alpha_{\mathrm{cert}} = 426698/100000 < 4267/1000$ with $K = 10$, $y = 24$, and $M = 180$, yielding $4.267$ rather than the finer 1-RSB survey-propagation value near $4.266784$.

## Building

```bash
lake exe cache get
lake build
```

`SHA256SUMS.txt` records SHA-256 digests (LF line endings) for all tracked files in this directory other than `SHA256SUMS.txt` itself.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This package is released under the root [MIT License](../LICENSE).
