# Lean 4.19.0 coverage

**PROVED for the four main cases in the integral-equation model.** [`Latch.continuousBenchmark`](lean/ContinuousRead.lean) constructs continuous solutions and gives the result for every such solution. The [paper](paper.pdf) is unchanged. Its final note about reliance on calculus and program arithmetic predates the proofs of comparison, persistence, the six-start sample and the capped-link bound by uniform left sums. The secondary experiments remain outside Lean.

## Claims and theorems

At 1 V, x and z = 1−y start at zero. Hold means both are ≤ 0.2 V and flip means both are ≥ 0.8 V, including equality. Each node has **2 fF total** including its links. The full timing box in ps is [0,24] × [4,28] × [8,32] for the 12 ps rises and [2,26] × [6,30] × [10,34] for the 2 ps falls. Full threshold magnitudes in paper order (left n, left p, right n, right p) are independently in [320,380] mV. Unqualified names below are in `Latch`.

| Claim | Theorem | Status |
|---|---|---|
| For each input in the next four rows, a continuous solution exists. Every such solution gives the stated verdict at 100 ps and all later represented times. | `continuousBenchmark`, `Analysis.conclude`, `Analysis.anytime` | PROVED |
| 413 aF, every timing mask 0–63 and every full threshold vector, including all 1,024 joint vertices, hold | `Analysis.allCorners`, `corners`, `stayCorner` | PROVED |
| 413 aF, timing vectors 0–9,999 of the specified seeded six-start stream and every full threshold vector, hold | `Draws.series`, `Draws.allDraws`, `Draws.safeRead`, `staySample` | PROVED |
| 413 aF, each rise at 16 ± 0.025 ps and each fall at 19 ± 0.025 ps independently, thresholds in [379,380] × [320,321] × [320,321] × [379,380] mV, flip | `Analysis.allJitter`, `interior`, `stayInterior` | PROVED |
| Six independently chosen links in [0,401] aF, including zero and unequal links, all full-box timings and thresholds, hold | `Energy.wholeBox401`, `Energy.entireBox`, `capped`, `stayCapped` | PROVED |
| Same four decisions for `Solution` arrays at 100 ps, with uniform bounds from 44, 88.651, 86.025 and 88.651 ps respectively, inclusive, on every bounded horizon | `mainTheorem`, `persistence` | PROVED |
| Continuous witnesses at mask 63 and sample 0 with adverse thresholds, the midpoint upset, and all links 401 aF at window midpoints with adverse thresholds | `continuousExamples`, `halfOffsets`, `halfLevels`, `peak` | PROVED |
| Exact 16 and 19 ps launches at 413 aF, y−x ≥ 36.580159 mV at 28 ps for all full thresholds on the aligned grids. At (380,320,320,380) mV the same `Solution` also flips at 100 ps. | `lead413`, `aligned28`, `groupedEq`, `leadThenFlip` | PROVED |
| Integer step and replay implications given `ODEstep`, nonnegativity and starting band, with zero start for the Boolean endpoint test | `step_sound`, `replay_sound`, `check_sound` | PROVED |
| Three fixed replays at 413 aF, and their knot bounds on supplied sequences under the preceding hypotheses | `tables`, `corner_hold`, `jitter_flip`, `order_at_28` | PROVED |
| Field comparisons, rail signs, ramp gaps and the escape implication for outward samples of a `Motion` | `gateMono`, `ownMono`, `rails`, `injectionGap`, `substep`, `slab`, `odeStep`, `sampleData` | PROVED |
| Physical progress bounds after compensation at every fine step from the corner and jitter deadlines, with rational-time results for the corresponding limits | `Input.compensated`, `holdAt`, `flipAt`, `rationalTime413` | PROVED |
| 9,360 strips and four rate corners per strip, budget and integer settling sum. The older contact theorem assumes `EnergyODE`. | `Energy.strips`, `Energy.barrier`, `Energy.hold_401` | PROVED |
| Capped-link loss, barrier exclusion and decay for the constructed circuits, without assuming the two `EnergyODE` implications | `Energy.physicalLoss`, `Energy.rates`, `Energy.below`, `Energy.path401`, `Energy.Sources.holds` | PROVED |
| Integral equation, existence by grid selection, agreement to vanishing error on the same grids and transfer of reads | `Analysis.solves`, `Draws.solves`, `Energy.solves401`, `Analysis.unique`, `Analysis.transfer`, `Analysis.existsContinuous` | PROVED |
| Uniqueness of the limiting voltage curve. The estimate compares arrays on the same system sequence. | `Analysis.System.gronwall`, `Analysis.unique` | PARTLY PROVED |
| Translation to a classical ODE solution, convergence of the entire refinement sequence, uniqueness across unrelated selections or convergence to an equilibrium | — | NOT covered |
| 411 aF witness, common threshold cubes, synchronized corners, continuous lag bands, mesh claims, restricted windows and their two-start draws | — | NOT covered |
| Sensitivity grid, intermediate read, normalized counts, and equivalence to the C++ or Python programs or a library generator | — | NOT covered |

## The equation and its solutions

The equation is d(t) = A(t) + ∫₀ᵗ F(d(s),g(s)) ds. Here d is one progress coordinate, g the other and A the cumulative injection from the three clipped linear ramps on that side. The square-law field uses drive and restore weights (42,56) for x and (56,42) for z, with thresholds (left p, left n) and (right n, right p) respectively. The fixed input parameters in [Fractions.lean](lean/Fractions.lean) and [FixedInputs.lean](lean/FixedInputs.lean) use a `Fraction` for each position in a closed interval. At denominator m > 0 its digit lies between 0 and m and the intervals [digit/m,(digit+1)/m] overlap pairwise. `Four` and `Six` give independent choices. Timings and links are scaled to the appropriate windows and caps.

[System.Good](lean/Stability.lean) uses **uniform left sums**. With U integer units per volt, M steps per ps and W = 240000 U M, let S(t) sum 1200 times the integer field at indices 0 through t−1. [`Solution`](lean/IntegralEquation.lean) requires 0 ≤ d ≤ 2U at every grid index and, for each natural horizon H and positive integer k, eventually

```
|S(t) − W (d(t) − A(t))| ≤ W U / k     for every t ≤ H M and both coordinates.
```

This includes the initial condition in the limit. Candidates need no specified rounding rule or step inequality. When M(n) ≥ n, `Analysis.unique` shows that any two such arrays for the same system sequence differ uniformly by a vanishing fraction of U on each bounded interval. This is the sense of uniqueness used to transfer a decision.

[`ContinuousSolution`](lean/ContinuousSolution.lean) takes indices u(n) ≥ n and requires `Solution` on those grids together with `Uniform`. For each natural H and positive integer k, values on any two sufficiently fine selected grids within the same two adjacent cells of width 1/(96k) ps agree within 1/k V. `Analysis.extract` supplies a selection from a bounded solution on grids M(n) ≥ n if U = D M for a positive integer D on each grid and each coordinate changes by at most 6D units per step. `Analysis.evaluations` gives uniform Cauchy estimates at H times any represented fraction r for H > 0. In `Verdict` the read times are 100 ps and 100 + H r ps. `Read` allows arbitrarily small normalized error, so the endpoints 0.2 and 0.8 are included. The stronger deadline statement `Stays` quantifies over bounded horizons and all grid times from the deadline. The separate aligned result uses `Solution` on its specified grids. The lead alone gives no prediction of the final state.

## Reading the comparisons

A pair holds integers for x and z = 1−y in units of 10⁻¹¹ V. Supply upper-rounded samples for upper tests and lower-rounded samples for lower ones. `Band` compares both coordinates in that direction. `ODEstep` quantifies over **every** index and legal pair of lines. If the starting band holds and the ending band fails, at least one signed slope margin must be nonpositive. This is a discrete implication about a supplied sequence. No differential equation is encoded in it. The original `corner_hold`, `jitter_flip` and `order_at_28` implications also require a zero initial pair and nonnegativity at every index.

With B = 10¹¹, `channel(a,d)` subtracts the positive-part squares at a and a−d. `rhs` uses minimum own and maximum other endpoints for upper bounds. For lower bounds it uses maximum own and minimum other reduced by the other injection gap, floored at zero. The drive and restore widths are B−d and d. Their weights are (42,56) for x and (56,42) for z. Thresholds are grouped as (left p, right n) and (left n, right p). Signed slack compares 24000 L B m times the increment with 120 S times this weighted difference plus rate times B². L = S = 10 in the tables. Upper endpoints lie in [0,B], lower in [−B,B]. Both final margins must be strictly positive. Joins take coordinatewise maxima with zero.

The proposal loop uses division toward zero, one outward unit and a repair pad. It makes up to twelve passes, then the final pair is tested independently. It can try different endpoints from the C++ loop, which skips idle time, checks intermediate ranges, requires an unchanged pass and can stop early. There is no assertion that either search must succeed in general.

* `vertex` uses the six bits in the paper's order to add 0 or 24 ps to (0,4,8,2,6,10). Rates count each 12 ps rise as 4,130 and each 2 ps fall as 24,780. At 5 ticks/ps all 64 upper replays reach ≤B/5 in both coordinates at tick 220. The table uses only the adverse threshold tuple.
* `jitter` uses the **lower** test with boost 321 and restore 379 mV. At 320 ticks/ps the earliest launches are 8 ticks before 16 and 19 ps. The cumulative gap per link is rounded up from 413 B/(40000 T) for T = 12 or 2, active through the extra 16 ticks of uncertainty. The sequence here represents corrected progress D. Tick 27,528 reaches ≥4B/5 in both coordinates.
* `aligned` uses the adverse upper test with no gap and launches at 16 and 19 ps. At 1,280 ticks/ps, tick 35,840 gives B minus the sum of the two upper coordinates ≥3,658,015,900.

The earlier [Faces.lean](lean/Faces.lean) theorems keep their conditional statements. `Motion` adds explicit bounds on thresholds, progress, injection gaps and one-sided step errors. `odeStep` proves the escape implication for its samples. The gate comparison uses own progress in [0,1], while the own-voltage estimate permits [0,2]. Ramps give the rate and gap bounds. The rounded Euler construction and the cumulative-current construction are separate. The latter controls the total rounding residual and supplies the integral solutions. Once the jitter shift vanishes, `flipAt` applies to physical progress. Slab and step counts describe the mathematical checks. They give no measure of elapsed computation time.

## Six-start sample

[`Draws.initial`](lean/Generator.lean) starts the encoded MT19937 recurrence at seed 8706. `Draws.series` chains 500 batches of 20 draws. [`draw`](lean/Sampled.lean) skips four threshold words and uses the next six tempered words of each group of ten. The time offset is 24 ps times the word divided by 2³², rounded down to a fine tick at each resolution. The thresholds are quantified independently over their entire box. Each timing has a checked scalar bound through 44 ps, followed by decay. This proof covers the first sampling experiment only.

## Reading the barrier

`loss` divides the range into 9,360 strips of width 1/N with N = 10,000. `piece` splits the upper-edge expression at hinge roots, tests endpoints and rounds any interior concave maximum upward. The lower-edge correction is 98 max(6201−i,0)². The loss is floored at zero through i = 3200. Units are 1/(200 N²). `slope` takes the limiting positive-denominator corner ratio rounded down in billionths. `add` checks nonnegative loss, strict loss above .2, positive slope and all four rate inequalities. The slow and fast integer bounds are 3·4010·N² and six times that, with loss multiplied by 1200. The fold adds slopes and rounds each settling contribution above .2 upward to whole fs.

The sum divided by 10¹³ is .8554343055774, above the budget .85413. Settling contributions total 44,651 fs, added to 44,000 fs. `EnergyODE` assumes that a hit would force the opposite budget inequality after a successful audit, and that no hit would give the stated decay bound. The event is an arbitrary proposition and settling an integer. The newer proof bounds the field sum for nonnegative progress in each closed strip at positive integer scale, uses the rate inequalities and accounts for a possible overshoot on a fine step. `Energy.wholeBox401` bounds the constructed progress sum strictly below 0.936 V at every step and each coordinate by 0.2 V from 88,651 fs. `Energy.entireBox` gives the hold read at rational times a/b ps with b > 0 and 1000a ≥ 88651b for any sequence of admissible sources with at least n ticks per fs and precision factor G ≥ n at index n. The fixed input and continuous theorems use this circuit construction.

## Recheck and trust

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. The script builds every module in a fresh temporary directory, respecting imports. `JOBS` defaults to 1. It compares all 394 reports byte for byte with [lean/AXIOMS.txt](lean/AXIOMS.txt). Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The face, draw and strip computations no longer require native evaluation.

Proofs, programs and text were written with heavy use of AI systems. No human expert or journal has reviewed this work.
