# Random 3-SAT Satisfiability Threshold Upper Bound ($C_{52a} \le 4267/1000 < 4.490$)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of the upper bound $C_{52a} \le 4267/1000 = 4.267$ on the random 3-SAT satisfiability threshold for proper 3-clauses sampled i.i.d. with replacement ([`teorth/optimizationproblems` constant `52a`](https://teorth.github.io/optimizationproblems/constants/52a.html), maintained by Damek Davis, Paata Ivanisvili, and Terence Tao).

## Contents

| Directory | Bound | Main Theorems | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{52a} \le 4267/1000 < 449/100$ | `Constant52a.c52a_card_clause3`, `Constant52a.c52a_unsat_whp`, `Constant52a.c52a_upper_bound`, `Constant52a.c52a_lt_dkmp2009` | `upper-bound-lean/comparator.json` |

This improves the prior unstarred catalog upper bound $4.490$ (`[DKMP2009]`, Díaz–Kirousis–Mitsche–Pérez-Giménez 2009) by $0.223$ and the starred bound $4.268^*$ (`[Vor2026]`, arXiv:2610.10599). Sharper starred bounds $4.2667842940288^*$ (`[AV2026]`) and $4.26678429402444381061325^*$ (`[AV2026b]`, which includes a Lean 4 archive at `doi:10.5281/zenodo.25277249`) remain below $4.267$; see [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for full references and provenance. This package is `unreviewed`.

## Verification & Checksums

- `upper-bound-lean/Solution.lean` and all imported `Random3SAT` modules contain zero `sorry`, `native_decide`, or `set_option`, and depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `upper-bound-lean/Challenge.lean` retains four intentional `sorry` placeholders for Comparator matching, and `upper-bound-lean/comparator.json` supplies the Comparator configuration.
- `SHA256SUMS.txt` lists SHA-256 digests (LF bytes) for tracked files at the repository root and under `upper-bound-lean/`.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under the [MIT License](LICENSE).
