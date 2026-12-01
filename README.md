# Disproof of the 2-Hyperperfect Characterization in Lean 4

A complete, sorry-free, self-contained Lean 4 / Mathlib formalization of `HyperperfectNumber.two_hyperperfect_characterization` from `google-deepmind/formal-conjectures`. The compared `Challenge` declaration asserts the negation below; the internal proof constructs and certifies Alexander Violette's (June 29, 2026, [OEIS A007593](https://oeis.org/A007593) comment) four-prime-factor $2$-hyperperfect counterexample witness:

$$N = 3^{16} \cdot 129140227 \cdot 256572153302107 \cdot 225205396855537107298933866373.$$

## Main Result

- `HyperperfectNumber.two_hyperperfect_characterization`:
  $$\neg \forall n : \mathbb{N},\ \operatorname{IsHyperperfect}(2, n) \to \exists m \ge 1,\ \operatorname{Prime}(3^{m+1} - 2) \land n = 3^m (3^{m+1} - 2).$$

## Proof Overview

1. **Kernel-checked Pocklington primality certificates (zero `native_decide`):** Self-contained Pocklington tests (`pocklington_dvd_pred`, `prime_of_pocklington_one`, `prime_of_pocklington_two`) paired with explicit binary square-and-multiply chains (`checkChain`) certify the primality of $p_1 = 129140227$, $p_2 = 256572153302107$, and $p_3 = 225205396855537107298933866373$ (via auxiliary primes $q_0 = 894301$, $q_{2,\mathrm{sub}} = 22346131$, $q_{3,\mathrm{sub}} = 137002507849$) directly in the Lean kernel.
2. **Multiplicative verification of `IsHyperperfect 2 N`:** Using multiplicativity of `ArithmeticFunction.sigma 1` on pairwise coprime factors and $\sigma_1(3^{16}) = 64570081$, we verify $N = 1 + 2((\sigma_1(N) - N) - 1)$.
3. **Exclusion of $3^m q$:** Any equality $N = 3^m q$ with prime $q$ forces both $p_1 = q$ and $p_2 = q$, contradicting $p_1 \ne p_2$.

## Verification

- Lean toolchain: `leanprover/lean4:v4.35.0-rc2`
- Axioms: `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`, no custom axioms)
- Verified with `lake build`, `lake env leanchecker Solution`, and Palomar Comparator.

## License

Apache-2.0. Statement definitions are derived from `google-deepmind/formal-conjectures` (Apache-2.0).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
