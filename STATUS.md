# Partial Lean proof

The continuous comparison step `Latch.ODEstep` and both implications of `Energy.EnergyODE` are **hypotheses**. The files [Faces.lean](lean/Faces.lean) and [Energy.lean](lean/Energy.lean) check the following parts of the [paper](paper.pdf).

| Claim | Coverage |
|---|---|
| Integer slab acceptance and repeated comparisons (p. 3) | **PROVED in full** as implications. Given escape implies a failed face, nonnegativity and a starting band, `step_sound` and `replay_sound` preserve the band at the next knot and after any successful run. `check_sound` starts at zero and returns a bounding endpoint satisfying the chosen Boolean test. |
| Three fixed computations at 413 aF (pp. 1, 3) | **PROVED in full** by `Latch.tables` for the inputs below. Both face inequalities pass throughout the three replays. |
| Retention of all 1,024 joint vertices and of intermediate thresholds at the 64 timing vertices | **PROVED in part**. `corner_hold` gives both upper bounds at 44 ps for each mask below 64 under the trajectory assumptions. Threshold domination and retention to 100 ps are outside Lean. |
| Interior upset with six independent timing errors and four threshold intervals | **PROVED in part**. `jitter_flip` gives both lower bounds at 86.025 ps for a sequence satisfying the shifted comparison hypotheses. The connection to every physical input, removal of the shift and subsequent trapping require the paper. |
| Order at 28 ps at aligned launches | **PROVED in part**. `order_at_28` gives a conditional lower bound of 36.580159 mV, sufficient for 36.58 mV. It does not prove later inversion from the sign. |
| Strip and rate computations at 401 aF (p. 4) | **PROVED in full** for the stated integer formulas by `Energy.strips` and `Energy.barrier`. |
| Whole-box guarantee for links ≤401 aF, possibly unequal, with 2 fF fixed | **PROVED in part**. `Energy.hold_401` excludes contact and bounds settling by 88,651 fs **if** the integrated budget and decay implications hold. Neither links nor real trajectories are quantified in this theorem. |
| Dynamics, existence, uniqueness, field comparison, nonnegativity, trapping, convergence, real strip bounds and integration | **NOT covered**. |
| Both sampling experiments, 411 aF, common threshold cubes, synchronized corners and lag bands, mesh claims, restricted windows, sensitivity table, intermediate read and normalized counts | **NOT covered**. No equivalence proof for the C++ or Python implementations. |

## Reading the comparisons

A pair holds integers for x and z = 1−y in units of 10⁻¹¹ V. Supply upper-rounded samples for upper tests and lower-rounded samples for lower ones. `Band` compares both coordinates in that direction. `ODEstep` quantifies over **every** index and legal pair of lines. If the starting band holds and the ending band fails, at least one signed slope margin must be nonpositive. This is a discrete implication about a supplied sequence. No differential equation is encoded in it. The concrete trajectory theorems also require a zero initial pair and nonnegativity at every index.

With B = 10¹¹, `channel(a,d)` subtracts the positive-part squares at a and a−d. `rhs` uses minimum own and maximum other endpoints for upper bounds. For lower bounds it uses maximum own and minimum other reduced by the other injection gap, floored at zero. The drive and restore widths are B−d and d. Their weights are (42,56) for x and (56,42) for z. Thresholds are grouped as (left p, right n) and (left n, right p). Signed slack compares 24000 L B m times the increment with 120 S times this weighted difference plus rate times B². L = S = 10 in the tables. Upper endpoints lie in [0,B], lower in [−B,B]. Both final margins must be strictly positive. Joins take coordinatewise maxima with zero.

The proposal loop uses division toward zero, one outward unit and a repair pad. It makes up to twelve passes, then the final pair is tested independently. It can try different endpoints from the C++ loop, which skips idle time, checks intermediate ranges, requires an unchanged pass and can stop early. There is no assertion that either search must succeed in general.

* `vertex` uses the six bits in the paper's order to add 0 or 24 ps to (0,4,8,2,6,10). Rates count each 12 ps rise as 4,130 and each 2 ps fall as 24,780. At 5 ticks/ps all 64 upper replays reach ≤B/5 in both coordinates at tick 220. The table uses only the adverse threshold tuple.
* `jitter` uses the **lower** test with boost 321 and restore 379 mV. At 320 ticks/ps the earliest launches are 8 ticks before 16 and 19 ps. The cumulative gap per link is rounded up from 413 B/(40000 T) for T = 12 or 2, active through the extra 16 ticks of uncertainty. The sequence here represents corrected progress D. Tick 27,528 reaches ≥4B/5 in both coordinates.
* `aligned` uses the adverse upper test with no gap and launches at 16 and 19 ps. At 1,280 ticks/ps, tick 35,840 gives B minus the sum of the two upper coordinates ≥3,658,015,900.

## Reading the barrier

`loss` divides the range into 9,360 strips of width 1/N with N = 10,000. `piece` splits the upper-edge expression at hinge roots, tests endpoints and rounds any interior concave maximum upward. The lower-edge correction is 98 max(6201−i,0)². The loss is floored at zero through i = 3200. Units are 1/(200 N²). `slope` takes the limiting positive-denominator corner ratio rounded down in billionths. `add` checks nonnegative loss, strict loss above .2, positive slope and all four rate inequalities. The slow and fast integer bounds are 3·4010·N² and six times that, with loss multiplied by 1200. The fold adds slopes and rounds each settling contribution above .2 upward to whole fs.

The sum divided by 10¹³ is .8554343055774, above the budget .85413. Settling contributions total 44,651 fs, added to 44,000 fs. `EnergyODE` assumes that a hit would force the opposite budget inequality after a successful audit, and that no hit would give the stated decay bound. The event is an arbitrary proposition and settling an integer. Their physical interpretation, including why the computed losses apply, is external.

## Recheck and trust

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. The script builds from source in a temporary directory and compares every theorem's dependencies with [AXIOMS.txt](AXIOMS.txt). The ordinary dependencies are drawn from `propext`, `Classical.choice` and `Quot.sound`.

`native_decide` occurs directly in **Latch.tables** and **Energy.strips**. It also makes **Latch.corner_hold**, **Latch.jitter_flip**, **Latch.order_at_28**, **Energy.barrier** and **Energy.hold_401** depend on **Lean.ofReduceBool**. These seven results trust the compiler and runtime for the computations. The three general comparison proofs have no such dependency. The example evaluations are diagnostic.

