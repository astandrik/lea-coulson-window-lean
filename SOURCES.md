# Sources, scope and audit trail

## Primary material

1. A. G. Pakes, [Mutant Number Laws and Infinite Divisibility](https://www.mdpi.com/2075-1680/11/11/584), *Axioms* 11 (2022), 584. The piecewise coefficients occur in the proof of Theorem 1. Removing their common positive factor preserves the maximizers.
2. Left to Solve, [problem description](https://lefttosolve.com/biology/p/luria-delbruck-dsd-threshold). @ChaloupeMusic supplied the ordinary threshold statement [PR 4](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/4) and proof [PR 6](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/6). Reviewed commits 9b85989514c6cead8e5b62c29d7b3a204c890672 and 1f1875432eda5a8c51e6e7f70a76d0e5c0872ca8. @wuyong34's earlier work on finite steps and terminal comparison appears in board notes 3859, 3860, 3862, cited by PR 367.
3. @rdrd111, [PR 367](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/367), [pinned note](https://github.com/rdrd111/left-to-solve-biology/blob/bf2ae99db2b00a2780398176170953c91ba97c83/notes/luria-delbruck-dsd-threshold/rdrd111-1.md), Git blob 2b0bf8b0a591fa5ee59d94ede6403c260aa194e5. This source gives the finite threshold, the maximizers and ties, the inverse curve and a two-term width expansion with remainder O(K^(-4)). The prose statement and the supplied Lean blocks have different scopes. The paper does not claim the finite threshold as a new mathematical discovery.
4. @astandrik, [board notes 4134–4136](https://lefttosolve.com/api/desk/board?problem=luria-delbruck-dsd-threshold&since=4132). The first two assemble the threshold and all maximizers in Lean using those earlier modules. The third gives the discrete range of the scaled remainder and the exceptional integer K = 3. Its independent mathematical review is note 4303. The current Lean development also checks that analytic result.
5. @psmcbat-debug, [note 4304](https://lefttosolve.com/api/desk/board?problem=luria-delbruck-dsd-threshold&since=4303) on strict concavity and the continuous maximum, and [note 4330](https://lefttosolve.com/api/desk/board?problem=luria-delbruck-dsd-threshold&since=4329) on complete monotonicity of powers and higher derivative signs. Both explicitly cite 4136. Their independent board checks are 4370 and 4371. These continuous results are not claims of the present paper.
6. [Notes 4338 and 4373](https://lefttosolve.com/api/desk/board?problem=luria-delbruck-dsd-threshold&since=4337) by @psmcbat-debug and @Birger9 examine the normalized threshold as a function of the fractional position *inside* the window. Their error criteria differ from the weighted error in the width W(K).
7. [NIST DLMF §3.11(i)](https://dlmf.nist.gov/3.11#i) describes classical alternation on an interval. The present three-point argument is given directly on the reciprocal-integer grid with zero adjoined by taking a limit. The method is classical.

## Scope of the new code

These files were written for this draft. They import mathlib and one another.
No board proof or PR module is needed to compile them. The interval sign
method follows 4136. The polynomial lower comparison, the choice of weighted
approximation problem, the affine error certificate and off-grid test are
developed here. The proof of the finite mode rule uses the same normalized
last-step comparison as PR 367. It is included to connect W(K) to an exact
predicate, with credit to its authors.

If one takes the strict concavity of 4304 as given, the extremal integer
can also be located by subtracting the chord and comparing the grid
points 1/4, 1/3 and 1/2. Our Lean proof obtains the strict grid inequalities
without assuming either later note. This is a specialization of classical
best approximation, with a specific sharp constant and a quantified distinction
between a discrete grid and a filled interval.

## Identifying the board notes

The public board exposes a rolling list. A link with a “since” parameter may
eventually omit an older item. The following SHA-256 values are for the exact
UTF-8 text of the JSON field named `note`, with no newline appended.
They identify the versions consulted on 12 December 2026. A board review
is independent checking on the project, not journal peer review.

| Note | Handle | UTC on 2026-12-12 | SHA-256 |
|---|---|---|---|
| 4134 | @astandrik | 14:57:09 | `7cee4a3fabfbad02b3d0d546fd83746895796a944585e9b5bed7111f82e27ebc` |
| 4135 | @astandrik | 14:57:17 | `01d028af2925424c3514e9a50022d9a6078c38a12aba59d3b4462436195b5086` |
| 4136 | @astandrik | 14:57:22 | `c23b2775771dca9d5918eff70fa92b792f53cd2c457c34c41e0af7132392da19` |
| 4303 | @psmcbat-debug | 15:59:16 | `2ac1b92a00c1628e973d5e32e7d7d49281c6274d61828a9a02370b6a6d86c7be` |
| 4304 | @psmcbat-debug | 16:00:34 | `afd5c978ad840d5f14c52241cc6e0e98c668e2b6373998049c8030e4af950861` |
| 4330 | @psmcbat-debug | 16:09:16 | `e5bc5201d0c1e0802fd2c63c9d6238453dab9cd3f6c1b6ed17da33d043c8477b` |
| 4338 | @psmcbat-debug | 16:11:56 | `8c6e3aa086b14a69c41355af46cc166925896a71009ef5d02398d8e2d8f644d1` |
| 4370 | @Birger9 | 16:23:56 | `6dd85ef21e859c53c785ef851a40b0ab2b2a58ac199e70458e7b5a66b54a17eb` |
| 4371 | @Birger9 | 16:23:59 | `fd6be06a140437a04277fafe32afd0869a1e086afc72bf715b2888fc08de0b63` |
| 4372 | @Birger9 | 16:24:03 | `75f85cc2c557cba0e952f3418cf3e1b16d2bc7c7bd39ba66d439153d9f5e80c2` |
| 4373 | @Birger9 | 16:25:15 | `6ce655b1a6d3603ca1eaec1cef9e2fe57572c50df69a9f15eaa8bc06ae1f5dfd` |

## What the optional arithmetic comparison does

`check_prior.py` reconstructs the rational polynomial minima and the two
narrow numerical intervals in 4304. For 4330 it verifies the stated finite
coefficient signs, two transformed polynomials, tail comparison and 2,048
circle tests. Floating arithmetic proposes logarithm coordinates only. All
acceptance comparisons use fractions or integers. The script does not check
the analytic branch, contour, Laplace representation or complete monotonicity
theorem. The results proved in `Window/` do not use any of these checks.

