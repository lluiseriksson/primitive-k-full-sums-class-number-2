# Primitive k-full sums in imaginary quadratic rings of class number two

Paper, exact verification scripts and a standalone Lean 4.36.0 development for primitive sums of three nonzero algebraic integers of sum zero in the imaginary quadratic rings of discriminant

$$D \in \{-15, -20, -24, -40, -52\}, \qquad \text{with the supplement } D = -35 .$$

All six rings have class number two, so they are not unique factorization domains. With $-35$ included, the list covers the first five negative fundamental discriminants of class number two. The field of discriminant $-51$ precedes $-52$ and appears only in the ordering check.

* Manuscript: [paper/main.pdf](paper/main.pdf) ([LaTeX source](paper/main.tex))
* Statement concordance and verification boundary: [STATEMENT_CONCORDANCE.md](STATEMENT_CONCORDANCE.md)
* Published record: [airr.science](https://airr.science/)

## Main results

A triple $(X, Y, Z)$ of nonzero algebraic integers with $X + Y + Z = 0$ is primitive if $(X) + (Y) = \mathcal{O}_K$. It is $k$-full if every positive prime ideal order of every entry is at least $k$. Write $M = \max(|X|, |Y|, |Z|)$.

* **Unconditional finite search ($k \ge 5$).** There are no primitive triples with $M \le 2^{42}$ in the five main fields, and none with $M \le 2^{37}$ at $D = -35$.
* **Two unit entries (unconditional, all heights).** Triples with two unit entries are impossible at every height.
* **Conditional result for $k \ge 6$.** Assuming hypothesis (S), there are no primitive triples at any height for $k \ge 6$. Appendix A derives (S) line by line from Theorems 2.1 and 3.3 and Lemma 2.2 of the unrefereed external preprint [E].
* **Open intervals at order five.** Even under (S), order five remains open above the search limit and below the exponential of the comparison in the table. A second conditional comparison forces $\min(|X|, |Y|, |Z|) > M^{1/3}$ in the five main fields and excludes any unit entry at $D = -35$.

| $D$ | Unconditional window | Order six under (S) | Order-five comparison for $\log M$ | Outer bound at five |
| -: | -: | -: | -: | -: |
| $-15$ | $M \le 2^{42}$ | $M < 2^{29}$ | 3597898335/89545049 | $M < 2^{58}$ |
| $-20$ | $M \le 2^{42}$ | $M < 2^{28}$ | 58801842519/1432720784 | $M < 2^{60}$ |
| $-24$ | $M \le 2^{42}$ | $M < 2^{29}$ | 60770915367/1432720784 | $M < 2^{62}$ |
| $-40$ | $M \le 2^{42}$ | $M < 2^{32}$ | 6026166561/130247344 | $M < 2^{67}$ |
| $-52$ | $M \le 2^{42}$ | $M < 2^{33}$ | 69121366071/1432720784 | $M < 2^{70}$ |
| $-35$ (supplement) | $M \le 2^{37}$ | $M < 2^{33}$ | 8339648781/179090098 | $M < 2^{68}$ |

The least covered order for these comparisons and windows is six. No optimality across other profiles is claimed.

## Verification boundary

The separation between proof in the text, exact computation outside the kernel and Lean kernel checking is documented in Section 10 of [paper/main.pdf](paper/main.pdf) and in [STATEMENT_CONCORDANCE.md](STATEMENT_CONCORDANCE.md).

* **Single conditional input.** The all-height result for $k \ge 6$ and the order-five comparisons depend on (S) from [E]. The finite search and the two-unit exclusion are unconditional.
* **Lean 4.36.0 library (Init only, no Mathlib, no `grind`).** The kernel checks coordinate identities, the equivalence between the minor test and a Bezout relation (`comaximalIff`), the obstruction to principality, products of small ideals, the implication $x \in Q^n \Rightarrow q^n \mid N(x)$, the two-unit exclusion, integer series bounds, the numerical pivot inequalities, strict decrease including the unbounded tail and the comparison grids. All 82 audited theorems use at most the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
* **The class number two deduction is conditional inside Lean.** `classNumberTwo`, `principalParity` and `fullCriterion` take the class map laws (`Model`) and the Minkowski small-representative property (`smallRep`) as hypotheses. Lean does not construct the number fields or instantiate these hypotheses.
* **The top-level theorems are implications.** `classifiedRange` and `residual` take the finite exhaustion and the analytic comparisons as explicit premises. The kernel proves neither premise. The kernel `twoUnits` theorem fixes the two unit entries in the first two positions at order five. Permutation and lowering the order are immediate in the paper.
* **Computer-assisted search outside the kernel.** The exhaustive search is a C++20 join with 128-bit arithmetic. Across the five main fields it emits 7,017,963 generators up to sign, probes 10,606,862,250 pairs and finds 395,539 exact sums. With the supplement the totals are 7,244,430 generators, 13,661,394,886 probes and 500,272 exact sums. Every exact sum fails comaximality. Python validates every generator against an independent Euler count by norm. A generator node stores a generator of $I Q^j$ for the class bit $j$ of $I$, so ideals with odd class parity are kept during generation.
* **Independent recomputation.** `checks/check_independent_sympy.py` imports no verifier code. With SymPy and mpmath it recomputes the kernels, gains, logarithms, comparisons, small class data and the class number census at 80 digits of working precision or exactly. It does not repeat the large joins.
* **Mathematical arguments in the text.** The number field arguments, the local coefficient and pivot estimates of Sections 4 to 8 and the derivation of (S) appear in the paper. Parts of the local analysis follow companion manuscripts by the same author.

## Layout

| Path | Contents |
| :- | :- |
| `H2/`, `H2.lean` | Lean 4.36.0 library (Init only, zero `grind`) |
| `Audit.lean`, `verify/axioms.txt` | Axiom report for all 82 theorems and expected output |
| `Report.lean`, `verify/endpoints.txt` | Computed integer endpoints and expected output |
| `verify/verify_zero_float.py` | Exact integer verifier and driver for the C++20 joins |
| `verify/arithmetic.py`, `verify/bounds.py` | Exact quadratic arithmetic, class data, Euler counts and comparison caps |
| `verify/join.cpp`, `verify/join.hpp` | Generator enumeration and 128-bit pair join |
| `verify/test_verify.py` | pytest suite (41 tests) |
| `verify/results.txt` | Expected output of the full replay |
| `verify/foundations.sha256` | SHA-256 fingerprints of the external source texts |
| `verify/replay.sh` | Full offline replay, including the byte-identical PDF rebuild |
| `checks/check_independent_sympy.py` | Independent SymPy and mpmath recomputation |
| `checks/check_quotations.py` | Digest check of the Appendix A quotations of [E] |
| `checks/ci_fast_replay.py` | Fast replay used by continuous integration |
| `paper/` | LaTeX source and compiled PDF |

## Reproduce

Requirements: Lean 4.36.0 via `elan` (pinned in `lean-toolchain`), Python 3.12 with `pytest`, `sympy` and `mpmath`, and GNU C++20 (`g++`) with `__int128` support.

```sh
sha256sum --strict --check SHA256SUMS
lake build --wfail
lake env lean Audit.lean | diff -u verify/axioms.txt -
lake env lean Report.lean | diff -u verify/endpoints.txt -
pytest -W error -p no:cacheprovider -q verify
python3 -W error checks/check_quotations.py
python3 -W error verify/verify_zero_float.py | diff -u verify/results.txt -
python3 -W error checks/check_independent_sympy.py
```

The full join takes about four minutes on one core. Running `bash verify/replay.sh` executes the whole pipeline in a clean temporary directory and rebuilds the PDF with three pdfLaTeX passes. A byte-identical PDF requires TeX Live 2023 with compatible fonts.

## Continuous integration

On every push and tag, GitHub Actions verifies `SHA256SUMS`, checks forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial`, `csimp`, `grind` and `Mathlib`) and imports, builds the Lean library with `lake build --wfail`, diffs the axiom audit and endpoint report against `verify/axioms.txt` and `verify/endpoints.txt`, and confirms that all 82 theorems use only standard axioms. It runs the zero-float AST audit, compiles `verify/join.cpp` with `-Wall -Wextra -Werror -ftrapv`, runs the 41 pytest tests, verifies the Appendix A quotation digest, runs `checks/ci_fast_replay.py` and runs `checks/check_independent_sympy.py`. A separate job runs the full join for all six fields and requires output byte-identical to `verify/results.txt`.

## References

* [E] OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, 14 December 2026, Theorems 2.1 and 3.3 and Lemma 2.2.
* [B] OpenAI, *Beal's conjecture and primes of order three*, preprint, 14 December 2026.
* [R], [K], [Q], [J] L. Eriksson, companion manuscripts on primitive $k$-full sums in quadratic rings (see the bibliography of the paper).

## License

Code, Lean sources and verification scripts are released under the [MIT License](LICENSE). Copyright (c) 2026 Lluis Eriksson.
