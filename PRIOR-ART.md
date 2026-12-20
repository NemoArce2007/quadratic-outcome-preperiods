# Literature and scope of the claim

Searches on 14 and 20 December 2026 considered the earliest index of eventual periodicity for the **binary win/loss sequence** under normal play from heap zero. Reversing the labels for wins and losses preserves both the least eventual period and the earliest onset.

## Scope of the result

We fix the three moves $4,6,10$. For the fourth move $c=14k+1$, $k\ge1$, both least periods are 14, the outcome preperiod is $14k^2+47k+10$ and the Grundy preperiod is exactly eight larger. The complete table for every $c>10$ gives a mean outcome preperiod of $N^2/588+O(N)$ over $11\le c\le N$. These are the claims to compare with other work.

## Constant periods and long preperiods

**Three moves varying together.** [QingCaiA, Zenodo, 12 December 2026](https://doi.org/10.5281/zenodo.25126565) gives [formulas for three moves](https://github.com/QingCaiA/ward-subtraction-transients/blob/228a69ba4268e95e60ddf1ecb93e5c8a72153f03/README.md#L11-L24). In the row $r=0$, take $x=7$ and $P=14k$ with $k\ge3$. Then the moves are $14k-7,28k-7,28k+7$. Substitution gives least period 14 for both sequences and preperiods $42k^2-56k+21$ and $42k^2-42k+14$ for the outcomes and Grundy values, respectively. Their difference is $14k-7$. All three moves depend on $k$.

**One varying move and a growing period.** In [Aniruth Ananthanarayanan, *Exponential periods and preperiods in subtraction games*, Theorem 1](https://github.com/AniruthAnanth/subtraction-periods/blob/b607dd53e3c93c8212609d0e62345cd6dd99757b/paper/subtraction-periods.tex#L41-L69), the family with 92 moves consists of the 90-element base, the fixed move 98 and $c=256n-122$ for $n\ge2$. Its outcome preperiod is $256n\,2^n+178$ and its least period is $256n$. This already rules out the general linear upper bound on the outcome preperiod.

**One varying move and a constant period.** [Ananthanarayanan, *Subtraction games simulate circular tapes*, Theorem 1](https://github.com/AniruthAnanth/subtraction-machines/blob/f6ccb565789bf52daa20c95d0e1df3ba408f2995/paper/circular-tapes.tex#L25-L60) gives a simulation with one varying move $c=Wn-D$. [Appendix A](main.pdf#page=7) applies it to a machine that marks one blank per lap and stops at step $b=n^2+n$. The game's least outcome period is $W$, and its earliest onset lies in $(W(b-1),W(b+n)]$. Hence the outcome preperiod is $c^2/W+O(c)$. The choice of machine and this deduction are ours. The theorem supplies no prescribed value for $W$ or size of the fixed base.

These comparisons explain the emphasis on a specific small base and exact formulas. The Lean files here certify the results for $4,6,10,c$. The appendix uses the cited results separately.

## Background and other families

- [Shenxing Zhang, Theoretical Computer Science 985 (2024), 114350](https://doi.org/10.1016/j.tcs.2023.114350). Page 2 of the [revised author copy](https://zhangshenxing.github.io/publications/Zhang2024tcs%20On%20the%20linearity%20of%20the%20periods%20of%20subtraction%20games.pdf) specifies the linear growth and residue-class questions for Grundy values. Remark 2 suggests the outcome analogue. The outcome-preperiod question is a component of that proposal.
- [Zhao, Zhang and Shi, arXiv:2611.28065v1](https://arxiv.org/abs/2611.28065v1). Theorem 1 and Corollary 2 already refute the general conjectures. On their two progressions the outcome preperiods are c − 1 and zero. Their quadratic outcome period is a different invariant.
- [Pan, arXiv:2611.31336v2](https://arxiv.org/abs/2611.31336v2). Theorem 1 gives infinitely many bases with quadratic periods and no preperiod on the specified progressions. The paper includes a complete table for the base {3,6,17}. We borrow the general idea of reducing repeated word checks to finitely many local ones.
- [Manabe, arXiv:2609.05358v3](https://arxiv.org/abs/2609.05358v3) classifies pure periodicity with three moves. The paper superseded a candidate conjecture in its earlier abstract. The present problem has four moves.
- A [GitHub proof for the even boundary family](https://github.com/ArtificialZeng/AI-Has-Taste/tree/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-B65-P01) studies {4,6,10K+1}, a three-move game with period 5. Our fixed move 10 and varying move 14k+1 are distinct.

## Search coverage

The search combined the arXiv title feed for “subtraction game” and “subtraction games”, web searches for outcome and win/loss preperiods, an OpenAlex title query, and a Crossref metadata check. GitHub code searches included the two November arXiv identifiers, “outcome preperiod” with “subtraction”, “quadratic preperiod” with “subtraction”, “4, 6, 10” with “subtraction game”, “4,6,10” with “preperiod”, and “14k+1” with “subtraction game”. Closely matching public files were checked for their exact move sets and invariants.

The 20 December update included GitHub repository and README searches, code searches, arXiv full-text searches and citation tracking via OpenAlex. We also checked records in Crossref, DataCite, Zenodo, Semantic Scholar and zbMATH Open. Both Ananthanarayanan references link to manuscript revisions dated 18 December 2026.

We found no other account of the exact four-move theorem or the full classification for this base. This search cannot establish priority. Search indexes can miss recent revisions, equations in PDFs, equivalent parametrizations, other languages, nondefault branches and unindexed work.
