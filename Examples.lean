import Mean
open Delay Delay.Table
example (c : Nat) (h : 10 < c) :
    Bridge.Earliest (outcome c) (wStart (c/14) (c%14)) ∧
    Bridge.Shortest (outcome c) (cycleLen (c/14) (c%14)) ∧
    Bridge.Earliest (grundy c) (gStart (c/14) (c%14)) ∧
    Bridge.Shortest (grundy c) (cycleLen (c/14) (c%14)) :=
  paperTable c h _ _ (Bridge.play_from_source h) (Bridge.sg_from_source h)

example (N : Nat) (h : 14 ≤ N) :
    N^2*(N-10) ≤ 588 * sumThrough onset N + 2*588*N*(N-10) ∧
    588 * sumThrough onset N ≤ N^2*(N-10) + 2*588*N*(N-10) := by
  rw [Nat.pow_two]
  exact corollary4.2.2 onset corollary4.2.1 N h

example : sumThrough onset 14 = 0 ∧ sumThrough onset 15 = 71 ∧
    sumThrough onset 16 = 71 ∧ sumThrough onset 17 = 93 ∧
    sumThrough onset 28 = 93 := by decide
