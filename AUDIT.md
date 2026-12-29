# Verification notes

## Scope

The proof starts with the three hyperbolic tangents in `Trimodal.T`. The hypotheses in `Valid` are positivity of the inverse temperature and field magnitude and strict inclusion of the central mass in the unit interval. The set `solutions` uses equality of real numbers. Theorem `bound` proves finiteness separately from the cardinality bound.

The proof derives the derivative cubic, applies Rolle's theorem and proves the parameter constructions by strict sign perturbations. The one-sided definitions `Attracts` and `Repels` concern iterates of the original map. The theorem `spectrum` quantifies over all admissible triples with a prescribed product of inverse temperature and field strength.

## Environment and result

- Lean 4.19.0, release commit `6caaee842e94`.
- Mathlib v4.19.0, pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- Source SHA-256 `9dcee535c6045c0b92035e3c1ba9b028395a17e16d69a6efaf286314318a6f91`.
- A clean single-thread check used the standalone source in an empty build directory with precompiled Mathlib and its dependencies. The compiler returned exit code zero. The README gives the portable Lake commands. The local check used the compiler directly, without a network rebuild of dependencies.

The file contains thirteen `#print axioms` commands. Each printed exactly `[propext, Classical.choice, Quot.sound]` for the following declarations in `Trimodal`.

```text
main
F_der
bound
seven_critical
projection
open_seven
classification
seven_stability
multiplier_positive
T_der
spectrum
box
neutral_nonzero
```

There are no proof placeholders or additional axiom declarations. The literature discussion and the interpretation of the potential are outside the formal theorems.
