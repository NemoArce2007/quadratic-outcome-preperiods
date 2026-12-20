import Std

/-! Normal play on {4,6,10,c}.  A 5 outside the heap domain stands for an
    absent option.  The four-entry mex below ignores all entries >= 4. -/
namespace Delay

abbrev Word := List Nat

def mex (a b d e : Nat) : Nat :=
  if a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 ∧ d ≠ 1 ∧ e ≠ 1 then 1
  else if a ≠ 2 ∧ b ≠ 2 ∧ d ≠ 2 ∧ e ≠ 2 then 2
  else if a ≠ 3 ∧ b ≠ 3 ∧ d ≠ 3 ∧ e ≠ 3 then 3
  else 4

theorem mex_spec (a b d e : Nat) :
    let z := mex a b d e
    z ≤ 4 ∧ z ∉ [a,b,d,e] ∧ ∀ i < z, i ∈ [a,b,d,e] := by
  simp only [mex, List.mem_cons, List.not_mem_nil, or_false]
  repeat' split
  all_goals refine ⟨by omega, by omega, ?_⟩ <;> intro i hi <;> omega

-- pad c (c+n) is the value of the heap n.
def pad (c n : Nat) : Nat :=
  if _h : n < c then 5
  else if _h' : 10 ≤ c then
    mex (pad c (n-4)) (pad c (n-6)) (pad c (n-10)) (pad c (n-c))
  else 5
termination_by n
decreasing_by all_goals omega

def grundy (c n : Nat) := pad c (c+n)
def outcome (c n : Nat) : Bool := decide (grundy c n ≠ 0)

theorem game_rule (c n : Nat) (hc : 10 ≤ c) :
    grundy c n ≤ 4 ∧
    (∀ s ∈ [4,6,10,c], s ≤ n → grundy c n ≠ grundy c (n-s)) ∧
    ∀ i < grundy c n, ∃ s ∈ [4,6,10,c], s ≤ n ∧ grundy c (n-s) = i := by
  have eq : grundy c n = mex (pad c (c+n-4)) (pad c (c+n-6))
      (pad c (c+n-10)) (pad c (c+n-c)) := by
    unfold grundy
    rw [pad, dif_neg (by omega), dif_pos hc]
  have ms := mex_spec (pad c (c+n-4)) (pad c (c+n-6))
      (pad c (c+n-10)) (pad c (c+n-c))
  dsimp only at ms
  rw [← eq] at ms
  have opt (s : Nat) (hs : s ≤ n) : pad c (c+n-s) = grundy c (n-s) := by
    unfold grundy
    congr 1
    omega
  have realopt (i s : Nat) (hi : i < grundy c n) (he : i = pad c (c+n-s)) :
      s ≤ n ∧ grundy c (n-s) = i := by
    by_cases hs : s ≤ n
    · exact ⟨hs, (opt s hs).symm.trans he.symm⟩
    · rw [pad, dif_pos (by omega)] at he
      have := ms.1
      omega
  refine ⟨ms.1, ?_, ?_⟩
  · intro s hs hn
    rw [← opt s hn]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    have ne := ms.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ne
    rcases hs with rfl | rfl | rfl | rfl <;> omega
  · intro i hi
    have hm := ms.2.2 i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact ⟨4, by simp, realopt i 4 hi h⟩
    · exact ⟨6, by simp, realopt i 6 hi h⟩
    · exact ⟨10, by simp, realopt i 10 hi h⟩
    · exact ⟨c, by simp, realopt i c hi h⟩

def Seen (g : Nat → Nat) (n : Nat) (w : Word) : Prop :=
  ∀ i (hi : i < w.length), g (n+i) = w[i]

variable {g : Nat → Nat} {n : Nat} {u v : Word}

theorem Seen.cat : Seen g n (u ++ v) ↔ Seen g n u ∧ Seen g (n+u.length) v := by
  constructor
  · intro h
    constructor
    · intro i hi
      rw [h i (by simp; omega), List.getElem_append_left hi]
    · intro i hi
      rw [Nat.add_assoc, h _ (by simp; omega), List.getElem_append_right (by omega)]
      congr 1 <;> omega
  · rintro ⟨a,b⟩ i hi
    by_cases e : i < u.length
    · rw [List.getElem_append_left e, a i e]
    · rw [List.getElem_append_right (by omega)]
      rw [List.length_append] at hi
      have z := b (i-u.length) (by omega)
      rwa [show n+u.length+(i-u.length) = n+i by omega] at z

theorem Seen.tail {a : Nat} (h : Seen g n (a::u)) : Seen g (n+1) u := by
  intro i hi
  have z := h (i+1) (by simp [hi])
  rw [show n+1+i = n+(i+1) by omega]
  exact z

theorem Seen.zero {a : Nat} (h : Seen g n (a::u)) : g n = a := h 0 (by simp)

def push (h : Word) (x : Nat) := h.tail ++ [x]
def digit (h : Word) (x : Nat) := mex h[6]! h[4]! h[0]! x

def scan (h : Word) : Word → Word × Word
  | [] => ([], h)
  | a::as =>
    let b := digit h a
    let r := scan (push h b) as
    (b::r.1, r.2)

def Pass (h input output last : Word) := scan h input = (output,last)

variable {h h' h'' a b d e : Word}

theorem Pass.cat (x : Pass h a b h') (y : Pass h' d e h'') :
    Pass h (a++d) (b++e) h'' := by
  unfold Pass at *
  induction a generalizing h b with
  | nil =>
    simp [scan] at x
    obtain ⟨rfl,rfl⟩ := x
    exact y
  | cons z zs ih =>
    simp only [scan, Prod.mk.injEq] at x
    obtain ⟨rfl, hx⟩ := x
    have r := ih (h := push h (digit h z)) (b := (scan (push h (digit h z)) zs).1)
      (by rw [← hx])
    simp only [List.cons_append, scan, r]

def copies (w : Word) : Nat → Word
  | 0 => []
  | i+1 => w ++ copies w i

theorem copies_right (w : Word) (t : Nat) :
    copies w (t+1) = copies w t ++ w := by
  induction t with
  | zero => simp [copies]
  | succ t ih => rw [copies, ih, ← List.append_assoc, ← copies, ih]

@[simp] theorem copies_len (w : Word) (t : Nat) :
    (copies w t).length = w.length * t := by
  induction t with
  | zero => simp [copies]
  | succ t ih => rw [copies, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

theorem Pass.loop (x : Pass h a b h) (t : Nat) :
    Pass h (copies a t) (copies b t) h := by
  induction t with
  | zero => rfl
  | succ t ih => exact x.cat ih

-- At time n the queue contains exactly the last c symbols, including padding.
structure State (c n : Nat) (h f : Word) : Prop where
  hc : 10 ≤ c
  hl : h.length = 10
  fl : f.length = c
  hist : Seen (pad c) (n+c-10) h
  feed : Seen (pad c) n f

variable {c : Nat} {f f' : Word}

theorem State.step {x : Nat} (s : State c n h (x::f)) :
    State c (n+1) (push h (digit h x)) (f ++ [digit h x]) ∧
    pad c (n+c) = digit h x := by
  obtain ⟨hc,hl,fl,hist,feed⟩ := s
  simp only [List.length_cons] at fl
  have z : pad c (n+c) = digit h x := by
    rw [pad, dif_neg (by omega), dif_pos hc]
    unfold digit
    rw [show n+c-4 = n+c-10+6 by omega, show n+c-6 = n+c-10+4 by omega,
        show n+c-c = n by omega, feed.zero, hist 6 (by omega), hist 4 (by omega),
        show n+c-10 = (n+c-10)+0 by omega]
    have h0 := hist 0 (by omega)
    simp only [Nat.add_zero] at *
    rw [h0, getElem!_pos h 6 (by omega), getElem!_pos h 4 (by omega),
      getElem!_pos h 0 (by omega)]
  refine ⟨⟨hc, by simp [push,hl], by simp; omega, ?_, ?_⟩, z⟩
  · apply Seen.cat.mpr
    constructor
    · rw [show n+1+c-10 = n+c-10+1 by omega]
      cases h with
      | nil => simp at hl
      | cons => exact hist.tail
    · intro i hi
      simp at hi
      have : i = 0 := by omega
      subst i
      have ht : h.tail.length = 9 := by simp [hl]
      rw [show n+1+c-10+h.tail.length+0 = n+c by omega]
      exact z
  · apply Seen.cat.mpr
    refine ⟨feed.tail, ?_⟩
    intro i hi
    simp at hi
    have : i = 0 := by omega
    subst i
    rw [show n+1+f.length+0 = n+c by omega]
    exact z

theorem State.advance (s : State c n h f) (p : Pass h a b h')
    (balance : f ++ b = a ++ f') :
    State c (n+b.length) h' f' ∧ Seen (grundy c) n b := by
  induction a generalizing h f n b with
  | nil =>
    simp [Pass,scan] at p
    obtain ⟨rfl,rfl⟩ := p
    simp at balance
    subst f'
    exact ⟨s, fun i hi => by simp at hi⟩
  | cons x xs ih =>
    cases f with
    | nil =>
      have := s.hc
      have hy := s.fl
      simp at hy
      omega
    | cons y ys =>
      simp only [Pass,scan,Prod.mk.injEq] at p
      obtain ⟨rfl,hp⟩ := p
      simp only [List.cons_append,List.cons.injEq] at balance
      obtain ⟨rfl,hb⟩ := balance
      obtain ⟨st,hz⟩ := s.step
      obtain ⟨st',hz'⟩ := ih st (b := (scan (push h (digit h y)) xs).1)
        (by unfold Pass; rw [← hp]) (by rw [List.append_assoc]; exact hb)
      rw [List.length_cons, show ∀ m, n+(m+1) = n+1+m by intros; omega]
      refine ⟨st', ?_⟩
      intro i hi
      cases i with
      | zero =>
        unfold grundy
        rw [Nat.add_zero, Nat.add_comm, hz]
        rfl
      | succ i =>
        rw [show n+i.succ = n+1+i by omega]
        exact hz' i (by simpa using hi)

end Delay
