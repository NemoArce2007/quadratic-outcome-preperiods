import Rows

namespace Delay

def move (k : Nat) := 14*k+1
def width (k : Nat) := 14*k+5
def boundary (k : Nat) := (k+3) * width k
def delay (k : Nat) := 14*k*k + 47*k + 10

theorem boundary_eq (k : Nat) : boundary k = delay k + 5 := by
  unfold boundary width delay
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  rw [← Nat.mul_assoc k 14 k, Nat.mul_comm k 14, Nat.mul_comm k 5]
  simp only [Nat.mul_assoc]
  omega

private theorem beginState (x : Nat) :
    State (move (x+1)) 0 [5,5,5,5,5,5,5,5,5,5] (fInit x) := by
  have hl : (fInit x).length = move (x+1) := by
    simp [fInit, move]; omega
  have all5 (y : Nat) (hy : y ∈ fInit x) : y = 5 := by
    clear hl
    induction x with
    | zero => simpa [fInit,copies] using hy
    | succ x ih =>
      simp [fInit,copies] at hy
      rcases hy with h | h | h
      · exact h
      · apply ih; simp [fInit, h]
      · exact h
  refine ⟨by unfold move; omega, rfl, hl, ?_, ?_⟩
  · intro i hi
    simp at hi
    rw [pad, dif_pos (by unfold move; omega)]
    have : ∀ j : Fin 10, [5,5,5,5,5,5,5,5,5,5][j.val]'j.isLt = (5:Nat) := by decide
    exact (this ⟨i,hi⟩).symm
  · intro i hi
    rw [pad, dif_pos (by omega)]
    exact (all5 _ (List.getElem_mem hi)).symm

private theorem front (x y : Nat) :
    State (move (x+y+4)) ((x+4)*width (x+y+4))
      [2,2,2,3,3,0,3,0,4,1] (fMid x y) := by
  induction x generalizing y with
  | zero =>
    rw [Nat.zero_add]
    have st := enter y (twoRow (y+1) (oneRow (y+2) (startRow (y+3) (beginState (y+3)))))
    rw [show (0+4)*width (y+4) =
      0 + (14*(y+4)+5) + (14*(y+4)+5) + (14*(y+4)+5) + (14*(y+4)+5)
      by unfold width; omega]
    exact st
  | succ x ih =>
    have st := sweep x y (ih (y+1))
    rw [show x+(y+1)+4 = x+y+5 by omega] at st
    rw [show x.succ+y+4 = x+y+5 by omega, show x.succ+4 = (x+4)+1 by omega,
        Nat.succ_mul]
    exact st

theorem atBoundary (x : Nat) :
    State (move (x+1)) (boundary (x+1)) [0,1,0,1,1,2,1,2,2,3] (fEnd x) := by
  match x with
  | 0 => exact end1 (settle1 (finish1 (startRow 0 (beginState 0))))
  | 1 => exact endRow 0 (settle2 (finish2 (oneRow 0 (startRow 1 (beginState 1)))))
  | 2 => exact endRow 1 (settle3 (finish3 (twoRow 0 (oneRow 1 (startRow 2 (beginState 2))))))
  | x+3 =>
    have st := endRow (x+2) (settle x (finish x (front x 0)))
    have e : boundary (x+4) = (x+4)*width (x+4) + width (x+4) +
         width (x+4) + width (x+4) := by
      unfold boundary
      rw [Nat.add_mul]
      omega
    rw [show x+3+1 = x+4 by omega, e]
    exact st

def Period {α : Type} (u : Nat → α) (t p : Nat) := ∀ n ≥ t, u (n+p) = u n
def Exact {α : Type} (u : Nat → α) (t p : Nat) :=
  0 < p ∧ Period u t p ∧
  ∀ s q, 0 < q → Period u s q → t ≤ s ∧ p ≤ q

variable {c n m : Nat} {h f : Word}

private theorem same (s : State c n h f) (s' : State c m h f) (i : Nat) :
    pad c (n+i) = pad c (m+i) := by
  induction i generalizing n m h f with
  | zero =>
    cases f with
    | nil => have := s.hc; have bad := s.fl; simp at bad; omega
    | cons => exact s.feed.zero.trans s'.feed.zero.symm
  | succ i ih =>
    cases f with
    | nil => have := s.hc; have bad := s.fl; simp at bad; omega
    | cons =>
      rw [show n+i.succ = n+1+i by omega, show m+i.succ = m+1+i by omega]
      exact ih s.step.1 s'.step.1

def R : Word := [0,3,1,0,1,0,2,1,2,1,3,2,0,2]

private theorem queue (x : Nat) : fTail x = R ++ (copies R x ++ [0]) := by
  change copies R x ++ (R ++ [0]) = _
  rw [← List.append_assoc, ← copies_right, copies, List.append_assoc]

private theorem cycle (x : Nat)
    (s : State c n [0,2,1,2,1,3,2,0,2,0] (fTail x)) :
    State c (n+14) [0,2,1,2,1,3,2,0,2,0] (fTail x) := by
  have tr : Pass [0,2,1,2,1,3,2,0,2,0] R [3,1,0,1,0,2,1,2,1,3,2,0,2,0]
      [0,2,1,2,1,3,2,0,2,0] := by rfl
  have bal : fTail x ++ [3,1,0,1,0,2,1,2,1,3,2,0,2,0] = R ++ fTail x := by
    rw [queue, List.append_assoc, List.append_assoc]
    change R ++ (copies R x ++ (R ++ [0])) = _
    rw [← List.append_assoc (copies R x), ← copies_right, copies, List.append_assoc]
  exact (s.advance tr bal).1

-- Ten letters before the boundary, three exceptional letters, one full cycle.
def window : Word :=
  [0,1,0,1,1,2,1,2,2,3, 2,0,3, 0,3,1,0,1,0,2,1,2,1,3,2,0,2]

theorem tailData (x : Nat) :
    let c := move (x+1)
    let d := delay (x+1)
    Seen (grundy c) (d-5) window ∧ Period (grundy c) (d+8) 14 := by
  dsimp only
  have st := atBoundary x
  rw [boundary_eq] at st
  obtain ⟨tail, a⟩ := tailRow x st
  have hd : 10 ≤ delay (x+1) := by unfold delay; omega
  rw [show delay (x+1)+5+(14*(x+1)+4) = move (x+1)+(delay (x+1)+8)
       by unfold move; omega] at tail
  constructor
  · have pre : Seen (grundy (move (x+1))) (delay (x+1)-5) [0,1,0,1,1,2,1,2,2,3] := by
      intro i hi
      unfold grundy
      rw [show move (x+1)+(delay (x+1)-5+i) = delay (x+1)+5+move (x+1)-10+i by omega]
      exact st.hist i hi
    have z := tail.feed
    rw [queue] at z
    have r := (Seen.cat.mp z).1
    change Seen _ _ ([0,1,0,1,1,2,1,2,2,3] ++ ([2,0,3] ++ R))
    refine Seen.cat.mpr ⟨pre, ?_⟩
    rw [show delay (x+1)-5+[0,1,0,1,1,2,1,2,2,3].length = delay (x+1)+5 by
      simp; omega]
    refine Seen.cat.mpr ⟨a, ?_⟩
    intro i hi
    unfold grundy
    rw [show ∀ c d : Nat, c+(d+5+[2,0,3].length+i) = c+(d+8)+i by intros; simp [Nat.add_assoc]]
    exact r i hi
  · intro i hi
    have z := same (cycle x tail) tail (i-(delay (x+1)+8))
    unfold grundy
    let c := move (x+1)
    let d := delay (x+1)
    rw [show c+(d+8)+14+(i-(d+8)) = c+(i+14) by unfold d; omega,
        show c+(d+8)+(i-(d+8)) = c+i by unfold d; omega] at z
    exact z


section Minima
variable {α : Type} {u : Nat → α} {s t p : Nat}

-- Any period of the infinite tail works from the start of a 14-periodic suffix.
theorem pullBack (a : Period u t 14) (b : Period u s p) : Period u t p := by
  have rep (n : Nat) (hn : t ≤ n) (i : Nat) : u (n+14*i) = u n := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, ← Nat.add_assoc, a _ (by omega), ih]
  intro n hn
  rw [← rep (n+p) (by omega) s, ← rep n hn s,
      show n+p+14*s = n+14*s+p by omega]
  exact b _ (by omega)

theorem noEarlier (a : Period u t 14) (mismatch : u (t-1) ≠ u (t-1+14))
    (hp : 0 < p) (b : Period u s p) : t ≤ s := by
  by_cases hs : t ≤ s
  · exact hs
  · exfalso
    apply mismatch
    rw [← b (t-1) (by omega), ← b (t-1+14) (by omega),
        show t-1+14+p = t-1+p+14 by omega, a _ (by omega)]

end Minima

private def winAt (i : Nat) := decide (window[i]! ≠ 0)

private theorem sample {d : Nat} (_hd : 10 ≤ d) (w : Seen (grundy c) (d-5) window)
    (i : Nat) (hi : i < 27) : outcome c (d-5+i) = winAt i := by
  have hw : i < window.length := hi
  unfold outcome winAt
  rw [w i hw, getElem!_pos window i hw]

private def witness (p : Nat) : Fin 4 :=
  if p = 5 then 3 else if p = 3 ∨ p = 12 then 2 else 0

private theorem shortTest (p : Fin 14) (hp : 0 < p.val) :
    ∃ j : Fin 4, winAt (13+j.val) ≠ winAt (13+(j.val+p.val)%14) := by
  have h : ∀ r : Fin 14, 0 < r.val →
      winAt (13+(witness r.val).val) ≠
      winAt (13+((witness r.val).val+r.val)%14) := by decide
  exact ⟨witness p.val, h p hp⟩

private theorem least {d : Nat} (hd : 10 ≤ d)
    (w : Seen (grundy c) (d-5) window) (a : Period (outcome c) d 14)
    {s q : Nat} (hq : 0 < q) (b : Period (outcome c) s q) : 14 ≤ q := by
  by_cases l : 14 ≤ q
  · exact l
  exfalso
  obtain ⟨j, ne⟩ := shortTest ⟨q, by omega⟩ hq
  change winAt (13+j.val) ≠ winAt (13+(j.val+q)%14) at ne
  apply ne
  rw [← sample hd w (13+j.val) (by omega),
      ← sample hd w (13+(j.val+q)%14) (by omega)]
  have back := pullBack a b (d-5+(13+j.val)) (by omega)
  by_cases h : j.val+q < 14
  · rw [Nat.mod_eq_of_lt h, show d-5+(13+(j.val+q)) = d-5+(13+j.val)+q by omega, back]
  · rw [← a (d-5+(13+(j.val+q)%14)) (by omega),
        show d-5+(13+(j.val+q)%14)+14 = d-5+(13+j.val)+q by omega, back]

theorem result (k : Nat) (hk : 1 ≤ k) :
    Exact (outcome (14*k+1)) (14*k*k+47*k+10) 14 ∧
    Exact (grundy (14*k+1)) (14*k*k+47*k+18) 14 := by
  obtain _|x := k
  · omega
  let c := move (x+1)
  let d := delay (x+1)
  have hd : 10 ≤ d := by unfold d delay; omega
  obtain ⟨w,pg⟩ := tailData x
  change Seen (grundy c) (d-5) window at w
  change Period (grundy c) (d+8) 14 at pg
  have a : Period (outcome c) d 14 := by
    intro n hn
    by_cases h : d+8 ≤ n
    · unfold outcome
      rw [pg n h]
    · have check : ∀ i : Fin 8, winAt (5+i.val+14) = winAt (5+i.val) := by decide
      have z := check ⟨n-d,by omega⟩
      change winAt (5+(n-d)+14) = winAt (5+(n-d)) at z
      rw [← sample hd w _ (by omega), ← sample hd w _ (by omega)] at z
      rwa [show d-5+(5+(n-d)+14) = n+14 by omega, show d-5+(5+(n-d)) = n by omega] at z
  have mo : outcome c (d-1) ≠ outcome c (d-1+14) := by
    rw [show d-1+14 = d-5+18 by omega, show d-1 = d-5+4 by omega,
        sample hd w 4 (by omega), sample hd w 18 (by omega)]
    decide
  have mg : grundy c (d+8-1) ≠ grundy c (d+8-1+14) := by
    rw [show d+8-1+14 = d-5+26 by omega, show d+8-1 = d-5+12 by omega,
        w 12 (by decide), w 26 (by decide)]
    decide
  change Exact (outcome c) d 14 ∧ Exact (grundy c) (d+8) 14
  refine ⟨⟨by decide, a, ?_⟩, ⟨by decide, pg, ?_⟩⟩
  · intro s q hq b
    exact ⟨noEarlier a mo hq b, least hd w a hq b⟩
  · intro s q hq b
    have e : Period (outcome c) s q := by
      intro n hn
      unfold outcome
      rw [b n hn]
    exact ⟨noEarlier pg mg hq b, least hd w a hq e⟩

/-- Even if only rules with least eventual outcome period 14 are considered,
no bound B*c for the starting point works for all sufficiently large c. -/
theorem unbounded (B N : Nat) :
    ∃ c > N, 10 < c ∧ (∃ t, Exact (outcome c) t 14) ∧
      ∀ s p, 0 < p → Period (outcome c) s p → B*c < s := by
  let k := B+N+1
  have hk : 1 ≤ k := by unfold k; omega
  have a := (result k hk).1
  refine ⟨14*k+1, by unfold k; omega, by omega, ⟨_,a⟩, ?_⟩
  intro s p hp per
  have lo := (a.2.2 s p hp per).1
  have bound := Nat.mul_le_mul_right (14*k+1) (show B ≤ k by unfold k; omega)
  rw [Nat.mul_add k (14*k), ← Nat.mul_assoc k 14 k, Nat.mul_comm k 14, Nat.mul_one] at bound
  omega

#print axioms game_rule
#print axioms result
#print axioms unbounded

end Delay
