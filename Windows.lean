import Bridge

/- General tools for checking the rows of Theorem 3. -/
namespace Delay.Table
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {c t p q n s : Nat} {u v w : Word}

def blank (x b : Nat) : Word := copies [5,5,5,5,5,5,5,5,5,5,5,5,5,5] x ++ List.replicate b 5

theorem init (x b : Nat) (hc : 10 ≤ 14*x+b) :
    State (14*x+b) 0 [5,5,5,5,5,5,5,5,5,5] (blank x b) := by
  have all5 (y : Nat) (hy : y ∈ blank x b) : y = 5 := by
    clear hc
    induction x with
    | zero => simp [blank,copies] at hy; exact hy.2
    | succ x ih =>
      unfold blank at *
      rw [copies,List.append_assoc] at hy
      rcases List.mem_append.mp hy with h | h
      · simpa using h
      · exact ih h
  refine ⟨hc,rfl,by simp [blank],?_,?_⟩
  · intro i hi
    simp at hi
    rw [pad,dif_pos (by omega)]
    have h : ∀ j : Fin 10, [5,5,5,5,5,5,5,5,5,5][j.val]'j.isLt = (5:Nat) := by decide
    exact (h ⟨i,hi⟩).symm
  · intro i hi
    simp [blank] at hi
    rw [pad,dif_pos (by omega)]
    exact (all5 _ (List.getElem_mem (by simpa [blank] using hi))).symm

theorem zipEq (l u v w a b : Word) (i : Nat)
    (r : v ++ u = u ++ w) (t : a = u ++ b) :
    l ++ (copies v i ++ a) = (l ++ u) ++ (copies w i ++ b) := by
  have e : copies v i ++ u = u ++ copies w i := by
    induction i with
    | zero => simp [copies]
    | succ i ih =>
      rw [copies, List.append_assoc, ih, ← List.append_assoc, r, List.append_assoc,
          ← copies]
  rw [t, ← List.append_assoc (copies v i), e]
  simp only [List.append_assoc]

/-- The first c terms of the suffix determine all subsequent terms. -/
theorem window_period (hc : 10 ≤ c) (a : Seen (grundy c) t w)
    (b : Seen (grundy c) (t+p) w) (len : w.length = c) :
    Period (grundy c) t p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n < t+c
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show t+j+p = t+p+j by omega, a j (by omega), b j (by omega)]
    have prev (s : Nat) (lo : 0 < s) (hi : s ≤ c) :
        pad c (c+(n+p)-s) = pad c (c+n-s) := by
      rw [show c+(n+p)-s = c+(n-s+p) by omega, show c+n-s = c+(n-s) by omega]
      exact ih (n-s) (by omega) (by omega)
    unfold grundy
    rw [pad, dif_neg (by omega),dif_pos hc, pad.eq_def c (c+n),dif_neg (by omega),dif_pos hc,
      prev 4 (by omega) (by omega),prev 6 (by omega) (by omega),
      prev 10 (by omega) hc,prev c (by omega) (by omega)]

theorem scanCert {a h f z : Word} (st : State c 0 h f)
    (tr : Pass h (f ++ (u ++ v)) (u ++ (v ++ w)) z)
    (shift : v ++ w = w ++ a) (len : w.length = c) :
    Seen (grundy c) 0 u ∧ Seen (grundy c) u.length v ∧
    Period (grundy c) u.length v.length := by
  have bal : f ++ (u ++ (v ++ w)) = (f ++ (u ++ v)) ++ w := by
    simp only [List.append_assoc]
  obtain ⟨_,cov⟩ := st.advance tr bal
  obtain ⟨pre,tail⟩ := Seen.cat.mp cov
  rw [Nat.zero_add] at tail
  obtain ⟨block,second⟩ := Seen.cat.mp tail
  rw [shift] at tail
  exact ⟨pre,block,window_period st.hc (Seen.cat.mp tail).1 second len⟩

theorem back {α : Type} {z : Nat → α} (hp : 0 < p) (a : Period z t p) (b : Period z s q) :
    Period z t q := by
  have rep (i : Nat) (hi : t ≤ i) (k : Nat) : z (i+p*k) = z i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, a _ (by omega), ih]
  intro i hi
  have big := Nat.mul_le_mul_right s hp
  rw [← rep (i+q) (by omega) s, ← rep i hi s, show i+q+p*s = i+p*s+q by omega]
  exact b _ (by omega)

def bit (a : Nat) : Nat := if a = 0 then 0 else 1
noncomputable def bits (w : Word) := w.map bit
noncomputable def readBits (c n l : Nat) : Word := (List.range l).map (fun i => bit (grundy c (n+i)))
noncomputable def test (w : Word) (j l : Nat) := bits (((w.drop j).take l))

theorem readSeen (h : Seen (grundy c) t w) (j l : Nat) (e : j+l ≤ w.length) :
    readBits c (t+j) l = test w j l := by
  unfold readBits test bits
  apply List.ext_getElem
  · simp; omega
  · intro i hi _
    simp at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [Nat.add_assoc,h _ (by omega)]

theorem readPeriod (a : Period (outcome c) t p) (hi : t ≤ n) (l : Nat) :
    readBits c (n+p) l = readBits c n l := by
  apply List.map_congr_left
  intro i _
  have e := a (n+i) (by omega)
  rw [show n+p+i = n+i+p by omega]
  simp [outcome] at e
  simp [bit,e]

/-- In X^x Z, no marker starts in a copy of X. In Z it starts exactly at j.
    The first X after Z is borrowed from the next cycle. -/
theorem marker {m X Z : Word} {j : Nat} (x : Nat)
    (first : ∃ y, Z = X ++ y) (fit : m.length ≤ X.length)
    (_pos : j < Z.length)
    (exclude : x = 0 ∨ ∀ i : Fin X.length, test (X ++ X) i.val m.length ≠ m)
    (unique : ∀ i : Fin Z.length, test (Z ++ X) i.val m.length = m ↔ i.val = j)
    (cov : Seen (grundy c) t ((copies X x ++ Z) ++ X)) :
    ∀ i < (copies X x ++ Z).length,
      readBits c (t+i) m.length = m ↔ i = (copies X x).length + j := by
  induction x generalizing t with
  | zero =>
    simp only [copies,List.nil_append,List.length_nil,Nat.zero_add] at *
    intro i hi
    rw [readSeen cov i _ (by simp; omega)]
    exact unique ⟨i,hi⟩
  | succ x ih =>
    rw [copies,List.append_assoc X _ Z,List.append_assoc X] at cov
    obtain ⟨_,tail⟩ := Seen.cat.mp cov
    intro i hi
    simp only [copies,List.length_append] at hi ⊢
    by_cases h : i < X.length
    · have pref : ∃ y, (copies X x ++ Z) ++ X = X ++ y := by
        cases x with
        | zero => obtain ⟨y,rfl⟩ := first; exact ⟨y ++ X,by simp [copies]⟩
        | succ x => exact ⟨_,by rw [copies,List.append_assoc,List.append_assoc]⟩
      obtain ⟨y,hy⟩ := pref
      rw [hy,← List.append_assoc] at cov
      have two := (Seen.cat.mp cov).1
      rw [readSeen two _ _ (by simp; omega)]
      exact iff_of_false ((exclude.resolve_left (by omega)) ⟨i,h⟩) (by omega)
    · have z := ih (Or.inr (exclude.resolve_left (by omega))) tail (i-X.length)
        (by rw [List.length_append]; omega)
      rw [show t+X.length+(i-X.length) = t+i by omega] at z
      rw [z]
      omega

theorem primitive {X Z m : Word} {j : Nat} (x : Nat)
    (first : ∃ y, Z = X ++ y) (fit : m.length ≤ X.length) (pos : j < Z.length)
    (exclude : x = 0 ∨ ∀ i : Fin X.length, test (X ++ X) i.val m.length ≠ m)
    (unique : ∀ i : Fin Z.length, test (Z ++ X) i.val m.length = m ↔ i.val = j)
    (cov : Seen (grundy c) t (copies X x ++ Z))
    (len : (copies X x ++ Z).length = p)
    (a : Period (grundy c) t p) :
    ∀ s q, 0 < q → Period (outcome c) s q → p ≤ q := by
  intro s q hq per
  apply Classical.byContradiction
  intro bad
  have pref : ∃ y, copies X x ++ Z = X ++ y := by
    cases x with
    | zero => simpa [copies] using first
    | succ x => exact ⟨_,by rw [copies,List.append_assoc]⟩
  obtain ⟨y,hy⟩ := pref
  have cov' := cov
  rw [hy] at cov'
  have st := (Seen.cat.mp cov').1
  have more : Seen (grundy c) (t+(copies X x ++ Z).length) X := by
    intro i hi
    rw [len,show t+p+i=t+i+p by omega,a _ (by omega),st i hi]
  have h := marker x first fit pos exclude unique (Seen.cat.mpr ⟨cov,more⟩)
  let r := (copies X x).length+j
  have hr : r < p := by unfold r; rw [List.length_append] at len; omega
  have aa : Period (outcome c) t p := by
    intro i hi; unfold outcome; rw [a i hi]
  have bb := back (by omega) aa per
  have one := (h r (by omega)).mpr rfl
  have two := (readPeriod bb (show t ≤ t+r by omega) m.length).trans one
  by_cases hu : r+q < p
  · rw [show t+r+q=t+(r+q) by omega] at two
    have e := (h (r+q) (by omega)).mp two
    exact (show r+q ≠ r by omega) e
  · rw [show t+r+q=t+(r+q-p)+p by omega,readPeriod aa (by omega)] at two
    have e := (h (r+q-p) (by omega)).mp two
    exact (show r+q-p ≠ r by omega) e
theorem bits_copies (a : Word) (x : Nat) :
    bits (copies a x) = copies (bits a) x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [copies,copies,← ih]; simp [bits]

theorem bits_cat (a b : Word) : bits (a ++ b) = bits a ++ bits b := List.map_append

theorem extendBinary {a b : Word}
    (g : Period (grundy c) t p) (left : Seen (grundy c) n a)
    (right : Seen (grundy c) (n+p) b) (size : n+a.length = t)
    (agree : bits a = bits b) : Period (outcome c) n p := by
  intro i hi
  unfold outcome
  by_cases lo : t ≤ i
  · rw [g i lo]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold bits at agree
  have len := congrArg List.length agree
  simp at len
  have eq : some (bit (a[j]'(by omega))) = some (bit (b[j]'(by omega))) := by
    have eq := congrArg (fun w => w[j]?) agree
    change (List.map bit a)[j]? = (List.map bit b)[j]? at eq
    simpa only [List.getElem?_map, List.getElem?_eq_getElem (show j < a.length by omega),
      List.getElem?_eq_getElem (show j < b.length by omega)] using eq
  rw [show n+j+p = n+p+j by omega,left j (by omega),right j (by omega)]
  replace eq := Option.some.inj eq
  unfold bit at eq
  split at eq <;> split at eq <;> simp_all

def Both (c w g p : Nat) := Exact (outcome c) w p ∧ Exact (grundy c) g p

theorem earliest {α : Type} {f : Nat → α} (a : Period f t p)
    (bad : t = 0 ∨ f (t-1) ≠ f (t-1+p)) (hq : 0 < q) (b : Period f s q) : t ≤ s := by
  by_cases h : t ≤ s
  · exact h
  exfalso
  apply bad.resolve_left (by omega)
  rw [← b (t-1) (by omega), ← b (t-1+p) (by omega),
      show t-1+p+q = t-1+q+p by omega, a _ (by omega)]

theorem finish (hp : 0 < p) (g : Period (grundy c) t p)
    (o : Period (outcome c) n p)
    (minp : ∀ s q, 0 < q → Period (outcome c) s q → p ≤ q)
    (mg : t = 0 ∨ grundy c (t-1) ≠ grundy c (t-1+p))
    (mo : n = 0 ∨ outcome c (n-1) ≠ outcome c (n-1+p)) :
    Both c n t p := by
  refine ⟨⟨hp,o,?_⟩,⟨hp,g,?_⟩⟩
  · exact fun i j hj b => ⟨earliest o mo hj b,minp i j hj b⟩
  · intro i j hj b
    have e : Period (outcome c) i j := by
      intro k hk; unfold outcome; rw [b k hk]
    exact ⟨earliest g mg hj b,minp i j hj e⟩

theorem pureCycle (hp : 0 < p) (g : Period (grundy c) 0 p)
    (minp : ∀ s q, 0 < q → Period (outcome c) s q → p ≤ q) : Both c 0 0 p :=
  finish hp g (by intro i hi; unfold outcome; rw [g i hi]) minp (.inl rfl) (.inl rfl)

end Delay.Table
