import Main

/- This audit fixes the rule using heap addition, with no truncated subtraction,
   padding, fixed choice of mex implementation or supplied outcome formula. -/
namespace Bridge

def Next (c n m : Nat) : Prop :=
  n = m + 4 ∨ n = m + 6 ∨ n = m + 10 ∨ n = m + c

def SG (c : Nat) (g : Nat → Nat) : Prop :=
  ∀ n, (¬ ∃ m, Next c n m ∧ g m = g n) ∧
    ∀ v < g n, ∃ m, Next c n m ∧ g m = v

def Play (c : Nat) (w : Nat → Bool) : Prop :=
  ∀ n, w n = true ↔ ∃ m, Next c n m ∧ w m = false

def Repeats {α : Type} (u : Nat → α) (t p : Nat) : Prop :=
  ∀ i, u (t+i) = u (t+i+p)

def Earliest {α : Type} (u : Nat → α) (t : Nat) : Prop :=
  (∃ q > 0, Repeats u t q) ∧
  ∀ a < t, ¬ ∃ q > 0, Repeats u a q

def Shortest {α : Type} (u : Nat → α) (p : Nat) : Prop :=
  p > 0 ∧ (∃ a, Repeats u a p) ∧
  ∀ q > 0, q < p → ¬ ∃ a, Repeats u a q

variable {c t p : Nat} {α : Type} {u : Nat → α}

theorem sg_from_source (hc : 10 < c) : SG c (Delay.grundy c) := by
  intro n
  obtain ⟨_, avoid, fill⟩ := Delay.game_rule c n (by omega)
  constructor
  · rintro ⟨m, next, eq⟩
    rcases next with eqn | eqn | eqn | eqn <;> rw [eqn] at avoid eq
    · exact avoid 4 (by simp) (by omega) (by simpa using eq.symm)
    · exact avoid 6 (by simp) (by omega) (by simpa using eq.symm)
    · exact avoid 10 (by simp) (by omega) (by simpa using eq.symm)
    · exact avoid c (by simp) (by omega) (by simpa using eq.symm)
  · intro v hv
    obtain ⟨s, sm, hs, eq⟩ := fill v hv
    refine ⟨n-s, ?_, eq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sm
    unfold Next
    omega

theorem sg_unique {g h : Nat → Nat} (hc : 10 < c)
    (r : SG c g) (s : SG c h) : g = h := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_trichotomy (g n) (h n) with l | e | l
    · obtain ⟨m, move, val⟩ := (s n).2 _ l
      have same := ih m (by unfold Next at move; omega)
      exact False.elim ((r n).1 ⟨m,move,same.trans val⟩)
    · exact e
    · obtain ⟨m, move, val⟩ := (r n).2 _ l
      have same := ih m (by unfold Next at move; omega)
      exact False.elim ((s n).1 ⟨m,move,same.symm.trans val⟩)

theorem play_from_source (hc : 10 < c) : Play c (Delay.outcome c) := by
  intro n
  obtain ⟨avoid, fill⟩ := sg_from_source hc n
  simp [Delay.outcome]
  constructor
  · intro nz
    exact fill 0 (by omega)
  · rintro ⟨m, move, z⟩ eq
    exact avoid ⟨m,move,z.trans eq.symm⟩

theorem play_unique {f g : Nat → Bool} (hc : 10 < c)
    (r : Play c f) (s : Play c g) : f = g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have truth : f n = true ↔ g n = true := by
      rw [r n,s n]
      constructor
      · rintro ⟨m, move, val⟩
        have same := ih m (by unfold Next at move; omega)
        exact ⟨m,move,same.symm.trans val⟩
      · rintro ⟨m, move, val⟩
        have same := ih m (by unfold Next at move; omega)
        exact ⟨m,move,same.trans val⟩
    cases ef : f n <;> cases eg : g n <;> simp_all

theorem repeats_iff : Repeats u t p ↔ Delay.Period u t p := by
  constructor
  · intro h n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (h i).symm
  · intro h i
    exact (h _ (by omega)).symm

-- Inequivalent quantifier orders are avoided by proving both directions.
theorem minima_iff :
    Delay.Exact u t p ↔ Earliest u t ∧ Shortest u p := by
  constructor
  · rintro ⟨hp,good,least⟩
    refine ⟨⟨⟨p,hp,repeats_iff.mpr good⟩,?_⟩,⟨hp,⟨t,repeats_iff.mpr good⟩,?_⟩⟩
    · rintro a ha ⟨q,hq,e⟩
      exact Nat.not_le.mpr ha (least a q hq (repeats_iff.mp e)).1
    · rintro q hq lt ⟨a,e⟩
      exact Nat.not_le.mpr lt (least a q hq (repeats_iff.mp e)).2
  · rintro ⟨⟨⟨r,hr,per⟩,low⟩,hp,⟨b,per'⟩,short⟩
    refine ⟨hp,?_,?_⟩
    · have tail := repeats_iff.mp per
      have later := repeats_iff.mp per'
      have skip (n : Nat) (hn : t ≤ n) (x : Nat) : u (n+x*r) = u n := by
        induction x with
        | zero => simp
        | succ x ih => rw [Nat.succ_mul, ← Nat.add_assoc, tail _ (by omega), ih]
      intro n hn
      have big : b ≤ b*r := by simpa using Nat.mul_le_mul_left b hr
      have h := later (n+b*r) (by omega)
      rw [show n+b*r+p = n+p+b*r by omega,skip (n+p) (by omega),skip n hn] at h
      exact h
    · intro a q hq e
      have h := repeats_iff.mpr e
      exact ⟨Nat.le_of_not_gt (fun lt => low a lt ⟨q,hq,h⟩),
             Nat.le_of_not_gt (fun lt => short q hq lt ⟨a,h⟩)⟩

theorem paper (k : Nat) (hk : 0 < k) (c : Nat) (hc : c = 14*k+1)
    (w : Nat → Bool) (g : Nat → Nat) (wins : Play c w) (mex : SG c g) :
    Earliest w (14*k^2+47*k+10) ∧ Shortest w 14 ∧
    Earliest g (14*k^2+47*k+18) ∧ Shortest g 14 := by
  subst c
  rw [play_unique (by omega) wins (play_from_source (by omega)),
      sg_unique (by omega) mex (sg_from_source (by omega)), Nat.pow_two, ← Nat.mul_assoc]
  obtain ⟨a,b⟩ := Delay.result k hk
  obtain ⟨l,r⟩ := minima_iff.mp a
  exact ⟨l,r,minima_iff.mp b⟩

theorem unbounded (B N : Nat) :
    ∃ c > N, 10 < c ∧ (∃ w, Play c w) ∧
      ∀ w, Play c w → Shortest w 14 ∧ ∃ t, Earliest w t ∧ B*c < t := by
  obtain ⟨c,large,hc,⟨t,ex⟩,bound⟩ := Delay.unbounded B N
  refine ⟨c,large,hc,⟨_,play_from_source hc⟩,?_⟩
  intro w r
  rw [play_unique hc r (play_from_source hc)]
  exact ⟨(minima_iff.mp ex).2,t,(minima_iff.mp ex).1,bound t 14 ex.1 ex.2.1⟩

/- A direct refutation of every proposed eventual integer-affine preperiod
   law. We can force the same residue 1 mod q for every proposed modulus.
   Either preperiod, considered separately, beats its proposed formula. -/
theorem beats_affine (q N : Nat) (hq : 0 < q) (a b : Nat → Int) :
    ∃ c > N, 10 < c ∧ ∃ w g, Play c w ∧ SG c g ∧
      Shortest w 14 ∧ Shortest g 14 ∧ ∃ tw tg, Earliest w tw ∧ Earliest g tg ∧
      a (c%q) * (c : Int) + b (c%q) < (tw : Int) ∧
      a (c%q) * (c : Int) + b (c%q) < (tg : Int) := by
  let A := a (1%q)
  let D := b (1%q)
  let k := q * (A.toNat + D.toNat + N + 1)
  let c := 14*k+1
  let d := 14*k^2+47*k+10
  have big : A.toNat + D.toNat + N + 1 ≤ k := Nat.le_mul_of_pos_left _ hq
  have hk : 0 < k := by omega
  have hc : 10 < c := by unfold c; omega
  have hr : c % q = 1 % q := by
    unfold c k
    rw [← Nat.mul_assoc, Nat.mul_comm 14, Nat.mul_assoc, Nat.mul_add_mod]
  have scale : A.toNat*c + D.toNat < d := by
    have h := Nat.mul_le_mul_right c (show A.toNat ≤ k by omega)
    rw [show k * c = 14*k^2 + k by
      unfold c
      rw [Nat.pow_two,Nat.mul_add,← Nat.mul_assoc k 14,Nat.mul_comm k 14,Nat.mul_assoc,Nat.mul_one]] at h
    unfold d
    omega
  have win : A * (c : Int) + D < (d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right (show A ≤ (A.toNat : Int) by omega)
       (show 0 ≤ (c : Int) by omega)
    rw [← Int.natCast_mul] at h
    omega
  have r := play_from_source hc
  have s := sg_from_source hc
  obtain ⟨x,y,z,w⟩ := paper k hk c rfl _ _ r s
  refine ⟨c,by unfold c; omega,hc,_,_,r,s,y,w,d,14*k^2+47*k+18,x,z,?_,?_⟩
  · rw [hr]
    exact win
  · rw [hr]
    change A * (c : Int) + D < _
    unfold d at win
    omega

#print axioms beats_affine
#print axioms sg_from_source
#print axioms sg_unique
#print axioms play_from_source
#print axioms play_unique
#print axioms minima_iff
#print axioms paper
#print axioms unbounded
end Bridge
