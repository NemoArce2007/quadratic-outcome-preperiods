# Literature and scope of the claim

Search date: 14 December 2026. The target is the earliest index of eventual periodicity for the **binary win/loss sequence**, with three fixed moves and one varying move, under ordinary normal play from heap zero.

## What was already known

- [Shenxing Zhang, Theoretical Computer Science 985 (2024), 114350](https://doi.org/10.1016/j.tcs.2023.114350). Page 2 of the [revised author copy](https://zhangshenxing.github.io/publications/Zhang2024tcs%20On%20the%20linearity%20of%20the%20periods%20of%20subtraction%20games.pdf) specifies the linear growth and residue-class questions for Grundy values. Remark 2 suggests the outcome analogue. The outcome-preperiod question is a component of that proposal.
- [Zhao, Zhang and Shi, arXiv:2611.28065v1](https://arxiv.org/abs/2611.28065v1). Theorem 1 and Corollary 2 already refute the general conjectures. On their two progressions the outcome preperiods are c − 1 and zero. Their quadratic outcome period is a different invariant.
- [Pan, arXiv:2611.31336v2](https://arxiv.org/abs/2611.31336v2). Theorem 1 gives infinitely many bases with quadratic periods and no preperiod on the specified progressions. The paper includes a complete table for the base {3,6,17}. We borrow the general idea of reducing repeated word checks to finitely many local ones.
- [Manabe, arXiv:2609.05358v3](https://arxiv.org/abs/2609.05358v3) classifies pure periodicity with three moves. The paper superseded a candidate conjecture in its earlier abstract. The present problem has four moves.
- A [GitHub proof for the even boundary family](https://github.com/ArtificialZeng/AI-Has-Taste/tree/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-B65-P01) studies {4,6,10K+1}, a three-move game with period 5. Our fixed move 10 and varying move 14k+1 are distinct.

## Search coverage

The search combined the arXiv title feed for “subtraction game” and “subtraction games”, web searches for outcome and win/loss preperiods, an OpenAlex title query, and a Crossref metadata check. GitHub code searches included the two November arXiv identifiers, “outcome preperiod” with “subtraction”, “quadratic preperiod” with “subtraction”, “4, 6, 10” with “subtraction game”, “4,6,10” with “preperiod”, and “14k+1” with “subtraction game”. Closely matching public files were checked for their exact move sets and invariants.

On 20 December 2026 we checked arXiv and GitHub again for quadratic outcome preperiods, the progression `14k+1` and the fixed period 14. The arXiv entries for Zhao, Zhang and Shi and for Pan still listed the versions cited above.

No match was identified for the exact four-move theorem or for the conclusion that the win/loss preperiod can grow quadratically while its period stays 14. This is a limited search. Search indexes can miss recent revisions, equations in PDFs, equivalent parametrizations, other languages, nondefault branches and unindexed work. There is no claim of exhaustive priority.
