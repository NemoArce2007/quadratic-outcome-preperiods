import Classes
import Bridge

namespace Delay.Table
set_option maxHeartbeats 3000000

def wStart (k r : Nat) : Nat :=
  if r = 1 then delay k else if r = 3 then 14*k+r+5 else 0

def gStart (k r : Nat) : Nat :=
  if r = 1 then delay k+8 else if r = 2 then 14*k+r+10
  else if r = 3 then 14*k+r+9 else 0

def cycleLen (k r : Nat) : Nat :=
  if r = 0 ∨ 11 ≤ r then 14*k+r+4
  else if r = 2 then 14*k+r+18 else if r = 3 then 7 else 14

/-- Theorem 3, including k=0 for the last three residues. -/
theorem table (k r : Nat) (hr : r < 14) (hc : 10 < 14*k+r) :
    Both (14*k+r) (wStart k r) (gStart k r) (cycleLen k r) := by
  have choices : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row0 x
  · exact result k (by omega)
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row2 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row3 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row4 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row5 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row6 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row7 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row8 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row9 x
  · cases k with
    | zero => omega
    | succ x =>
      simp only [wStart,gStart,cycleLen,delay,Nat.mul_succ,Nat.add_assoc]
      exact row10 x
  · exact row11 k
  · exact row12 k
  · exact row13 k

theorem classification (c : Nat) (hc : 10 < c) :
    Both c (wStart (c/14) (c%14)) (gStart (c/14) (c%14)) (cycleLen (c/14) (c%14)) := by
  have h := table (c/14) (c%14) (by omega) (by omega)
  rwa [Nat.div_add_mod] at h

/-- The same assertion for arbitrary sequences satisfying the independent game rules. -/
theorem paperTable (c : Nat) (hc : 10 < c) (w : Nat → Bool) (g : Nat → Nat)
    (hw : Bridge.Play c w) (hg : Bridge.SG c g) :
    let k := c/14
    let r := c%14
    Bridge.Earliest w (wStart k r) ∧ Bridge.Shortest w (cycleLen k r) ∧
    Bridge.Earliest g (gStart k r) ∧ Bridge.Shortest g (cycleLen k r) := by
  rw [Bridge.play_unique hc hw (Bridge.play_from_source hc),
      Bridge.sg_unique hc hg (Bridge.sg_from_source hc)]
  obtain ⟨a,b⟩ := classification c hc
  obtain ⟨x,y⟩ := Bridge.minima_iff.mp a
  exact ⟨x,y,Bridge.minima_iff.mp b⟩

theorem period_bound (c : Nat) (hc : 10 < c) :
    ∃ w g p, Both c w g p ∧ p ≤ c+18 := by
  refine ⟨_,_,_,classification c hc,?_⟩
  unfold cycleLen
  repeat' split
  all_goals omega

/-- Least starting heap for the binary outcome sequence. -/
def onset (c : Nat) := wStart (c/14) (c%14)
theorem onset_spec (c : Nat) (hc : 10 < c) :
    Bridge.Earliest (outcome c) (onset c) :=
  (Bridge.minima_iff.mp (classification c hc).1).1

/-- Sum over every c from 11 through N, inclusive. -/
def total : Nat → Nat
  | 0 => 0
  | n+1 => total n + (if 10 < n+1 then onset (n+1) else 0)

theorem total_mono {a b : Nat} (h : a ≤ b) : total a ≤ total b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; omega

theorem term (k r : Nat) (hr : r < 14) :
    onset (14*k+r) = wStart k r := by
  unfold onset
  rw [show (14*k+r)/14=k by omega, show (14*k+r)%14=r by omega]

theorem block (k : Nat) (hk : 1 ≤ k) :
    total (14*k+14) = total (14*k) + (14*k*k+61*k+18) := by
  have step (m : Nat) (hm : 14*k ≤ m) : total (m+1) = total m + onset (m+1) := by
    rw [total,if_pos (by omega)]
  rw [step (14*k+13) (by omega),
      step (14*k+12) (by omega),
      step (14*k+11) (by omega),
      step (14*k+10) (by omega),
      step (14*k+9) (by omega),
      step (14*k+8) (by omega),
      step (14*k+7) (by omega),
      step (14*k+6) (by omega),
      step (14*k+5) (by omega),
      step (14*k+4) (by omega),
      step (14*k+3) (by omega),
      step (14*k+2) (by omega),
      step (14*k+1) (by omega),
      step (14*k) (by omega)]
  have last : onset (14*k+14) = 0 := by
    rw [show 14*k+14=14*(k+1)+0 by omega,term _ _ (by decide)]
    rfl
  rw [last,term k 13 (by decide),
      term k 12 (by decide),
      term k 11 (by decide),
      term k 10 (by decide),
      term k 9 (by decide),
      term k 8 (by decide),
      term k 7 (by decide),
      term k 6 (by decide),
      term k 5 (by decide),
      term k 4 (by decide),
      term k 3 (by decide),
      term k 2 (by decide),
      term k 1 (by decide)]
  simp [wStart,delay]
  <;> omega

/-- An exact cubic at the end of each complete block of fourteen choices. -/
theorem complete (x : Nat) :
    6*total (14*(x+1)) = 28*x*x*x+225*x*x+305*x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Nat.mul_succ 14 (x+1),block (x+1) (by omega)]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.reduceMul] at ih ⊢
    simp only [← Nat.mul_assoc] at ih ⊢
    omega

private theorem bounds (x : Nat) :
    (14*x+28)*(14*x+28)*(14*x+18) ≤ 588*total (14*(x+1)) + 1176*(14*x+14)*(14*x+4) ∧
    588*total (14*(x+2)) ≤ (14*x+14)*(14*x+14)*(14*x+4) + 1176*(14*x+14)*(14*x+4) := by
  have low := complete x
  have high := complete (x+1)
  rw [show x+1+1=x+2 by omega] at high
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_comm,Nat.mul_left_comm,Nat.reduceMul,Nat.reduceAdd] at low high ⊢
  simp only [← Nat.mul_assoc] at low high ⊢
  constructor <;> omega

/-- Corollary 4. The two natural-number inequalities clear the positive
    denominator 588*(N-10) in |total N/(N-10) - N²/588| ≤ 2N. -/
theorem mean (N : Nat) (hN : 14 ≤ N) :
    N*N*(N-10) ≤ 588*total N + 1176*N*(N-10) ∧
    588*total N ≤ N*N*(N-10) + 1176*N*(N-10) := by
  let x := N/14-1
  have h1 : 14*x+14 ≤ N := by unfold x; omega
  have h2 : N ≤ 14*x+28 := by unfold x; omega
  have small := total_mono (show 14*(x+1) ≤ N by omega)
  have big := total_mono (show N ≤ 14*(x+2) by omega)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) (show 14*x+4 ≤ N-10 by omega)
  have hi := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) (show N-10 ≤ 14*x+18 by omega)
  have err := Nat.mul_le_mul (Nat.mul_le_mul_left 1176 h1) (show 14*x+4 ≤ N-10 by omega)
  obtain ⟨a,b⟩ := bounds x
  constructor <;> omega

noncomputable def sumThrough (f : Nat → Nat) (N : Nat) : Nat :=
  ((List.range' 11 (N-10)).map f).sum

/-- The average bound for any function selecting the true earliest onsets.
    This also supplies the period bound and connects the explicit polynomial
    to the sum over c = 11, ..., N without assuming the classification. -/
theorem corollary4 :
    (∀ c > 10, ∃ w g p, Both c w g p ∧ p ≤ c+18) ∧
    (∀ c > 10, Bridge.Earliest (outcome c) (onset c)) ∧
    ∀ (f : Nat → Nat), (∀ c > 10, Bridge.Earliest (outcome c) (f c)) →
      ∀ N ≥ 14, N*N*(N-10) ≤ 588*sumThrough f N + 1176*N*(N-10) ∧
        588*sumThrough f N ≤ N*N*(N-10) + 1176*N*(N-10) := by
  refine ⟨period_bound,onset_spec,?_⟩
  intro f hf N hn
  have same (c : Nat) (hc : c > 10) : f c = onset c := by
    have a := hf c hc
    have b := onset_spec c hc
    exact Nat.le_antisymm (Nat.le_of_not_gt fun h => a.2 _ h b.1)
      (Nat.le_of_not_gt fun h => b.2 _ h a.1)
  have cat (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
    induction a with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.add_assoc]
  have sum_eq (n : Nat) : sumThrough f n = total n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total]
      by_cases big : 10 < n+1
      · unfold sumThrough at ih ⊢
        rw [show n+1-10 = n-10+1 by omega, List.range'_concat, List.map_append,
          cat, ih, if_pos big]
        simp [show 11+(n-10)=n+1 by omega,same _ big]
      · rw [if_neg big,Nat.add_zero,← ih]
        unfold sumThrough
        rw [show n+1-10=n-10 by omega]; rfl
  rw [sum_eq]
  exact mean N hn

#print axioms corollary4
#print axioms classification
#print axioms paperTable
#print axioms period_bound
#print axioms onset_spec
#print axioms complete
#print axioms mean

end Delay.Table
