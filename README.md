# A latch benchmark with six independent start times

[Interior alignment of aggressor transitions](https://cecs.uci.edu/~papers/compendium94-03/papers/2000/ispd00/pdffiles/3_2.pdf) and [crosstalk that changes a latch’s state](https://www.mpedram.com/Papers/csm-comb-seq-circuits-tvlsi.pdf) (Fig. 20) are known effects. In this benchmark **six independent start times and four independent thresholds** define a box. At 413 aF per link and 2 fF total per node, **all 1,024 vertices and all 10,000 seeded random draws hold, yet an interior point flips**. Limiting each link to **401 aF or less** guarantees retention throughout the box with that **2 fF total per node held fixed**.

**Finer sweeps find the flip.** With the three rises together and the three falls together at adverse threshold mismatch, lag steps of 3 or 4 ps from zero catch it. A 5 ps step misses. Synchronization also changes the corners. At the same mismatch, **two of the four timing corners flip** in the full synchronized windows.

The contribution is a reproducible circuit-verification test with integer certificates for both an upset and a sufficient coupling limit. Earlier work covers [delay optimization](https://www.cecs.uci.edu/~papers/compendium94-03/papers/1998/iccad98/pdffiles/05a_1.pdf), [latch noise stability](https://bioee.ee.columbia.edu/wp-content/uploads/2017/04/48.pdf), [basin boundaries under mismatch](https://www.cecs.uci.edu/~papers/iccad08/PDFs/Papers/05C.1.pdf) and [SRAM reachability](https://mason.gmu.edu/~spudukot/Files/TCAD14.pdf). See the [four-page paper](paper.pdf) for the model and proofs. GitHub author **dIHlHIb**.

## Replay

Run from this directory on a POSIX system with Python 3.9+ and a 64-bit C++17 compiler supporting signed `__int128` and `-ftrapv` (Clang or GCC).

```sh
sh reproduce.sh
```

No network, simulator, TeX installation or Python packages are needed for the checks. The script compiles in a temporary directory, runs serially, checks the two sampling experiments, reconstructs all sensitivity rows and compares them with [grid.csv](grid.csv). It exits nonzero on failure. Allow under five minutes. To rebuild the paper separately, run `tectonic paper.tex` with Latin Modern available. The [TeX source](paper.tex) contains the references.

## What to reproduce

The 1 V holding pair starts at (0, 1). Read at 100 ps. A hold has x at most 0.2 V and y at least 0.8 V. A flip has x at least 0.8 V and y at most 0.2 V. Each decision is proved to persist with inputs held. A temporary pulse or order reversal alone would be insufficient.

Three independent rising neighbors couple to x and three falling neighbors to y. All six linear ramps end by 44 ps. Links are 413 aF each unless indicated. Each node has 2 fF total, including its three links. Rise times are 12 ps, fall times 2 ps. The start windows in ps, in sampling order, are [0,24], [4,28], [8,32] for rises and [2,26], [6,30], [10,34] for falls.

| Test | Checked result |
|---|---|
| 64 timing vertices × 16 threshold vertices | All 1,024 hold. The proof covers every intermediate threshold at those timings too. |
| 10,000 sampled six-start vectors | All hold for every allowed threshold vector. |
| All four thresholds inside the same one of six consecutive 10 mV bins from 320 to 380 mV | Hold for all starts. This includes every common setting and both common endpoints (SS/FF here). |
| Rises at 16 ps, falls at 19 ps, each start independently ±0.025 ps | Flip for every threshold in the 1 mV box below. |
| Exactly 16 and 19 ps | At 28 ps, y still leads x by at least 36.58 mV at every threshold. At adverse mismatch the latch then inverts. |
| 411 aF per link | Flip at exact 16 and 19 ps with adverse mismatch. |
| At most 401 aF per link | Hold for the entire box by 88.651 ps with the total capacitance preserved. |

Threshold magnitudes in mV are ordered left n, left p, right n, right p. The adverse vertex is (380, 320, 320, 380). The upset box is [379,380] × [320,321] × [320,321] × [379,380]. An explicit point strictly inside all ten intervals has rises at 16 ps, falls at 19 ps and thresholds (379.5, 320.5, 320.5, 379.5) mV.

## What changes when each side shares a start

With three rises together at 16 ps and three falls together at 16 + lag, the **adverse vertex** flips throughout [1.875, 4.5] ps. Every threshold vector gives retention throughout [0, 1.625] and [4.75, 10] ps. The two intervening gaps have no interval verdict. The other 15 threshold vertices hold throughout [0, 10] ps.

- Sampling 0, 5 and 10 ps misses. From zero, steps of 4 ps or 3 ps catch it immediately. Any mesh including both endpoints with gaps at most 2.625 ps must hit. At larger spacings phase matters.
- Synchronizing each side gives two common start windows [8,24] and [10,26] ps. **Two of their four timing vertices flip** at adverse mismatch, (8,10) and (24,26). The other two retain for every threshold vector. Neither flipping corner is a vertex of the six-dimensional timing box.
- Restrict the two windows to [11,16] and [16,21] ps instead. The corner lags are 5, 10, 0 and 5 ps. All four timing vertices hold for every threshold, including all 64 joint vertices. A separate sample catches an inversion on draw **4,728**. The other 9,999 hold. Of the 10,000 timings, 3,342 lie in the flip band when paired with the adverse vertex.

Each sampling experiment restarts MT19937 at seed 8706. Map consecutive words q to the lower endpoint plus the width times q/2^32. Use four thresholds then six starts in paper order, or four thresholds then two starts for the restricted experiment. Draw numbers start at one. The restricted draw 4,728 uses words 4182164893, 116367831, 209949039, 4126349037, 2460245500, 1316554684.

## Sensitivity to load, strength, link capacitance and window width

We tested the full product of seven settings for each of four quantities. Each row below changes one at a time. Strength multiplies both current coefficients. Width scales each 24 ps interval with the left endpoint fixed. Changing load or links adjusts ground shunt.

| Factor varied | 70% | 80% | 90% | 100% | 110% | 120% | 130% |
|---|---|---|---|---|---|---|---|
| Total load | coarse | coarse | coarse | miss | safe | safe | safe |
| Strength | coarse | coarse | coarse | miss | open | safe | safe |
| Link | safe | safe | safe | miss | coarse | coarse | vertex |
| Window width | miss | miss | miss | miss | miss | miss | miss |

| Class | Cases | Meaning |
|---|---:|---|
| safe | 1,064 | A whole-box retention proof passed. |
| vertex | 329 | At least one timing vertex flips at adverse mismatch. |
| coarse | 700 | All timing vertices hold for all thresholds. Lag 3 flips and at least one of 0, 5 or 10 also flips at the adverse vertex. |
| miss | 63 | All timing vertices and all three coarse probes hold for all thresholds. Lag 3 flips at the adverse vertex. |
| open | 98 | Vertices and all eleven probes hold. The rest of the timing box remains unresolved. |

Vertex testing misses an upset in at least **763 of 2,254** feasible cases (33.9%). Of those, **63** also pass the coarse sweep (2.8% of all cases). The grid excludes 147 combinations that would require negative shunt capacitance. All seven widths give identical classifications. Scaling load, strength and link by the same factor leaves the equations unchanged. Removing width repeats and proportional copies leaves 316 distinct normalized circuits. Only three are certified in the **miss** class. Their load, strength and link ratios relative to baseline are proportional to (1,1,1), (12,8,11) or (13,9,12).

In [grid.csv](grid.csv) the first four fields are factors in tenths. A mask other than −1 selects a flipping vertex. Read the bits in start order, least significant first. A set bit selects the later endpoint. The eleven probe characters run from lag 0 to lag 10 ps. The grouped rises start at 10.2 ps for lags 0–8 and 8.4 ps for 9–10, so all probes fit even the shortest windows. Only the baseline has continuous lag covers.

- **H** proves retention for every threshold vector.
- **F** proves inversion at the adverse vector.
- **I** proves that both node voltages are strictly between 0.2 and 0.8 V at 100 ps at the adverse vector. This occurs at lag 7 ps for (load, strength, link) = (13, 7, 12) in tenths, at every width. It gives no eventual-state verdict.

## What the checks establish

- [faces.cpp](faces.cpp) constructs one-sided lines. Each accepted step passes strict integer inequalities over the full time slab. It also tests reversed verdicts at known points. The reported deadlines vary with slack and bound the time to reach a decision in the circuit. Step counts do not measure program runtime.
- [energy.py](energy.py) maximizes piecewise quadratics and tests every potential slope at four rate corners. At 401 aF the barrier value 0.8554343055774 exceeds the available 0.85413. Settling takes at most 44,651 fs after 44 ps. The same test at 413 aF fails to exclude contact. The flip there has its own proof.
- [tabulate.py](tabulate.py) checks coverage, labels, proportional copies, totals and the saved data. These integer programs run separately from the Lean proofs.

## Lean proof of the four main cases

[`Latch.continuousBenchmark`](lean/ContinuousRead.lean) proves existence and the decision for **every continuous solution in the integral-equation model**, at 100 ps and at every later represented real time. The progress coordinates are x and z = 1−y. Each equals its cumulative ramp injection plus the integral of the square-law field, defined by **uniform left sums** on refining time grids. A solution here is a uniformly Cauchy sequence of grid arrays with both progress values in [0,2] V, a range that is part of the definition. The proof uses the fixed 2 fF total at each node.

- At 413 aF per link, all 64 six-start timing masks and all 10,000 seeded six-start vectors hold for **every** threshold vector in [320,380]⁴ mV.
- At 413 aF, the independent ±0.025 ps timing box and the four closed threshold intervals specified above give a flip, including the interior example.
- With each of the six links independently in [0,401] aF, all starts and thresholds in the full box hold. The settling bound is 88.651 ps.

The paper leaves calculus and model transcription to the reader. Lean now derives comparison, trapping and the strip argument for these integral-equation results. A separate result on the aligned grids proves the 28 ps lead and, at adverse mismatch, inversion at 100 ps on the same solution. Equivalence to the classical differential equation, uniqueness across unrelated grid selections, and equivalence to the replay programs remain open. **The secondary experiments are outside the proof**, including 411 aF, the common threshold bins, synchronized corners and lag sweeps, restricted windows and sampling, and the sensitivity grid. See [STATUS.md](STATUS.md) for the theorem names, deadlines and assumptions.

Run `sh check.sh` with Python 3 and Lean 4.19.0 (Std). Put `lean` on PATH or set `LEAN` to the executable. This builds all 200 modules from scratch in a temporary directory and compares 394 reports with [lean/AXIOMS.txt](lean/AXIOMS.txt). No proof uses native evaluation.

One full clean build at the default `JOBS=1` took about **21 minutes 24 seconds** of wall time and reached **1.49 GiB** maximum resident set size. Set `JOBS` to a positive integer to build independent modules concurrently, for example `JOBS=2 sh check.sh`. Concurrent builds can use more memory.

## Limits

This is a deliberately tuned square-law model with high coupling, ideal prescribed ramps, independent thresholds and no layout or switching correlations. Reducing each link from 413 to 401 aF moves **36 aF per node to shunt**. The sufficient limit need not be optimal. Recheck the model if the total changes. The counts imply no manufacturing failure rate or commercial tool failure.

Proofs, programs and text were written with heavy use of AI systems. For the original paper, independent AI reviews re-derived the proofs and used separate code to check the main results, perturbations, restricted-window experiment and retention bound. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

Code is under MIT. Text and data are under CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
