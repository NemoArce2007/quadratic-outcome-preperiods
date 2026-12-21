# Quadratic outcome preperiods with a fixed 14-cycle in subtraction games

**Hecheng Xu** · Beijing Normal-Hong Kong Baptist University · MSC 2020 91A46

Research preprint · 20 December 2026 · [MIT license for code](#license)

[Paper (PDF)](main.pdf) · [ai.viXra](https://ai.vixra.org/abs/2612.0051) · [LaTeX source](main.tex) · [Lean statements](Mean.lean#L84) · [Verification log](verification.txt) · [中文 OI 交互题解](guide.html)

Fix the moves $4,6,10$ in a normal-play subtraction game and allow one additional move $c>10$. **How long does it take for the win/loss pattern to repeat?**

For $c=14k+1$ with $k\ge 1$, the first heap of the repeating tail is $14k^2+47k+10$. The Sprague–Grundy sequence starts its cycle **exactly eight heaps later**. Both least periods stay at 14. The paper gives the exact periods and preperiods of both sequences for every $c>10$.

For example, when $c=15$, the win/loss sequence repeats from heap 71 and the Sprague–Grundy sequence from heap 79. When $c=141$, the two starting points are 1880 and 1888. Both games have least period 14 for both sequences.

## Results

Write $c=14k+r>10$ with $0\le r<14$, and put $d=14k^2+47k+10$.
Here $w_c$ is the win/loss sequence and $g_c$ is the Sprague–Grundy sequence. The preperiod $\ell$ is the earliest heap from which any positive period works.

| $r$ | Least period of both sequences | $\ell(w_c)$ | $\ell(g_c)$ |
|:---|---:|---:|---:|
| $0,11,12,13$ | $c+4$ | $0$ | $0$ |
| $1$ | $14$ | $d$ | $d+8$ |
| $2$ | $c+18$ | $0$ | $c+10$ |
| $3$ | $7$ | $c+5$ | $c+9$ |
| $4,\ldots,10$ | $14$ | $0$ | $0$ |

Only the row $r=1$ contributes quadratic growth. Averaged over $11\le c\le N$, the outcome preperiod differs from $N^2/588$ by at most $2N$ for $N\ge14$.

## Relation to earlier work

[Zhang's Remark 2](https://doi.org/10.1016/j.tcs.2023.114350) asks about outcomes when a single move is added to a fixed set. [Zhao, Zhang and Shi](https://arxiv.org/abs/2611.28065v1) and [Pan](https://arxiv.org/abs/2611.31336v2) give examples with quadratic Grundy preperiods or quadratic periods. Two further comparisons clarify what the four-move construction achieves.

* [QingCaiA's formulas](https://doi.org/10.5281/zenodo.25126565) give a quadratic outcome preperiod and least period 14 when specialized to three moves that all vary together.
* [Aniruth Ananthanarayanan](https://github.com/AniruthAnanth/subtraction-periods/blob/b607dd53e3c93c8212609d0e62345cd6dd99757b/paper/subtraction-periods.tex#L41-L69) gives an exponential outcome preperiod with 91 fixed moves and a growing period. In [Appendix A](main.pdf#page=7) we also derive a quadratic outcome preperiod at constant period from his [circular-tape simulation theorem](https://github.com/AniruthAnanth/subtraction-machines/blob/f6ccb565789bf52daa20c95d0e1df3ba408f2995/paper/circular-tapes.tex#L25-L60). The simulation leaves the base size and period unspecified.

Our contribution is an explicit construction with **three fixed moves and one varying move**, the exact eight-heap gap on the period-14 progression $c=14k+1$, and a complete classification and mean bound for this base. See [related work](PRIOR-ART.md) for the parameters and comparison.

## Formalization

| Paper | Lean 4 |
|---|---|
| Legal moves, mex and minimality | [`Delay.game_rule`](Core.lean#L35), [`Bridge.minima_iff`](Bridge.lean#L96) |
| Theorem 1 · Fixed 14-cycle | [`Delay.result`](Main.lean#L216), [`Bridge.paper`](Bridge.lean#L123) |
| Failure of affine bounds | [`Delay.unbounded`](Main.lean#L258), [`Bridge.beats_affine`](Bridge.lean#L146) |
| Theorem 3 · All fourteen residues | [`Delay.Table.paperTable`](Mean.lean#L84) |
| Corollary 4 · Period bound and mean preperiod | [`Delay.Table.corollary4`](Mean.lean#L206) |

[Bridge.lean](Bridge.lean) gives independent definitions of the game rules and proves uniqueness. The [statement audit](scope-v2.md) explains how the formal quantifiers match the paper. [Examples.lean](Examples.lean) checks boundary cases. The comparisons in Appendix A are outside the scope of this Lean development.

## Reproduction

Use Python 3.10 or later and Lean 4.19.0. Only the standard libraries are needed.

```sh
python replay.py --extra
```

This command regenerates the block proofs, builds seven modules, checks the examples and replays the safe declarations in a fresh [Lean kernel environment](Kernel.lean). It then checks the two recurrences independently in Python. To specify a Lean installation, append `--lean /path/to/lean`.

For the finite checks alone, run `python verify.py`. To build the seven-page paper, run `pdflatex main.tex` twice. To explore the examples offline, open [guide.html](guide.html) or the [short demonstration](review.html) in a browser.

## Citation

```bibtex
@unpublished{xu2026quadratic,
  author = {Xu, Hecheng},
  title  = {Quadratic outcome preperiods with a fixed 14-cycle in subtraction games},
  year   = {2026},
  note   = {Preprint with Lean 4 formalization},
  url    = {https://github.com/NemoArce2007/quadratic-outcome-preperiods}
}
```

Section 5 of the [paper](main.pdf) describes the author's contributions and the use of OpenAI Codex in the research, formalization and writing.

## License

The [MIT License](LICENSE) covers the Lean proofs (`*.lean`), Python scripts (`*.py`) and interactive demonstrations (`*.html`) only.

Hecheng Xu reserves all rights to the manuscript (`main.pdf` and `main.tex`) and the accompanying documentation, including the Markdown files and verification log.
