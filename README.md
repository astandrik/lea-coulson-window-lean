# Minimax approximation of the Lea–Coulson terminal window

A discrete error bound verified in Lean 4  
Anton Standrik · alphaXiv AI Track preprint · 12 December 2026

[Read the preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.lea-coulson-window-lean) · [DOI 10.83249/21fm-e586](https://doi.org/10.83249/21fm-e586)

This is a self-contained Lean project for a mathematical result about
the **canonical coefficients** of a finite Luria–Delbrück model. Their
maximizer and the mode of the probability mass function are different
questions. The statements here concern only the former.

## Verification from the ZIP

With a POSIX shell, Git, [elan](https://lean-lang.org/install/), a Lean-compatible
C toolchain and Python 3.10+ (standard library only), enter the extracted
`terminal-window` directory beside `lean-toolchain` and run

```sh
python3 -I -B audit.py --integrity
sh cache.sh
sh verify.sh
```

First use can download Lean and the pinned dependencies. The cache step
requests only the mathlib imports used by this project. The toolchain is
Lean 4.33.1. The mathlib revision is
[0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Keep the supplied `lake-manifest.json`. Prebuilt mathlib is sufficient.
The ZIP contains every local proof and no prebuilt Lean objects. It needs no
checkout of a Left to Solve project, pending pull request or board note.

The last line of a successful run is

```text
PASS: Lean build, literal types, axioms, kernel replay and numerical checks.
```

The script checks file hashes, reruns the independent arithmetic, builds the
eleven modules, confirms that no more build work is needed, checks nine Git
revisions, and reruns the explicit contract checks in `Window/Audit.lean`.
The audit names 49 declarations and includes five more controls. Their axiom
lists must be subsets of `propext`, `Classical.choice` and `Quot.sound`.
The final replay uses Lean's own kernel. The project is independent of the
earlier statement template and requires no placeholder. The Python checks
are separate from every Lean proof.

If using a machine with limited memory, set `LEAN_NUM_THREADS=1` before the
two shell commands. For a shorter inspection after building, use

```sh
lake env lean -DwarningAsError=true Window/Audit.lean
lake env leanchecker -v Window
```

## What is optimized

For integer K ≥ 2, put x = 1/K, B = (1−x)^(x−1), d0 = K(B−1) and W = 1−d0.
The final coefficient can win uniquely for some positive exponent precisely
when d0 < d < 1. We seek a real polynomial p of degree at most six minimizing
the worst, over these integers K, of K^5 |p(1/K) − W|. The factor K^5 compares
errors at the order left by the fourth-degree expansion. Changing the weight
or filling in the continuous interval changes the problem.

The leading coefficients are forced. With T(x) = x²/2 + x³/3 + x⁴/12, the
unique answer is T(x) − x⁵(A + m x). The worst scaled error is approximately
0.000507541723. The signed error is negative at K = 2, positive at K = 3,
and tends to the negative extremum as K tends to infinity. The reference
radius 0.000952427905 is optimal over all polynomials of degree at most five.
The improvement measures the error constant, not execution time.

## Proof map

All declarations below are in `TerminalWindow`. The precise types and
boundary controls are collected in `Window/Audit.lean`.

| File in Window/ | Entry points | What is checked |
|---|---|---|
| Envelope.lean | `sandwich` | Two polynomial comparisons by the second derivative of a logarithmic ratio, for 0 < x ≤ 1/6 |
| Grid.lean | `grid_power`, `sharp_discrete`, `greatest_lower`, `inside` | Exact rational endpoint comparisons, sharp discrete range and strict inequalities after removing the secant |
| Minimax.lean | `width_formula`, `optimal`, `best_constant`, `relative_gain` | Width identity, three-point lower bound, equality cases, comparison of radii |
| Polynomial.lean | `reduce`, `degree_six`, `degree_five` | Bounded weighted error forces the first five coefficients. Existence and uniqueness in both full polynomial classes |
| Decision.lean | `power_test`, `rational_screen`, `integer_error`, `active_signs`, `limit_error` | Rational decision and rounded screen, two finite contacts and the limiting contact |
| OffGrid.lean | `off_error`, `extra_point`, `continuum_lower` | Adding x = 3/10 makes the grid optimum unattainable |
| Order.lean | `integer_order`, `exceptional_position` | Additional monotonicity and exceptional placement of K = 2 from note 4136 |
| Shape.lean | `earlier_rise` | An earlier ordinary step rises strictly whenever a later step rises weakly |
| Switch.lean | `zero_test`, `tau_spec`, `crossing_unique`, `tau_order` | A unique switching rule, including the zero threshold and d = 1 as an auxiliary endpoint |
| Modes.lean | `maxima`, `ties`, `wins`, `window_iff` | All maximizing indices for d in [0,1), adjacent ties and the link from the actual coefficients to the width |
| Audit.lean | 49 explicit contracts and five boundary controls | Names, quantifiers, signs, extremizers and rational sample decisions |

The function `fits` uses seven real coefficients in increasing order and
Horner form, including zero leading coefficients. `rem` is only evaluated
at positive x in the error bounds. The endpoint value 1/120 is a limit,
not a call to `rem 0` in Lean's totalized division.

## Numerical cross-checks

```sh
python3 -I -B verify_numbers.py
python3 -I -B verify_numbers.py --print
python3 -I -B check_prior.py
```

`numbers.json` records 18 exact-power enclosures rounded to the displayed
precision, three constants, the two radii, the off-grid comparison and four
decisions near the boundary at K = 10. Its decimal interval for that cutoff
is rounded outwards and checked in Lean by `cutoff_ten`. The verifier locates each grid value
inside a rational interval of width 10^(-18) by integer powers before
rounding it. It raises an error if the rounding could be ambiguous.
`check_prior.py` independently checks specific arithmetic certificates from
notes 4304 and 4330. It is not a formalization of their analytic arguments.
See `SOURCES.md` for attribution, the earlier sequence and the exact scope.

Codex developed this project under the author's direction. OpenResearch
supported the prior-work search. The earlier threshold arguments and the
later continuous results have their own authors.

