module

public import Cut22.Splice
public import Cut22.FixedRecord

/-! A record of a row from its states at the integer dates. -/

@[expose] public section

namespace Gacs.Paper.Contested.Erosion
open scoped Classical
noncomputable section

abbrev Label := (ℤ → Prop) × (ℤ → Prop)

/-- One event between sound rows. -/
def Good (Q : ℤ) (a : Field) (e : Label) (b : Field) : Prop :=
  Sound Q a.view ∧ Sound Q b.view ∧ Act Q a b e.1 e.2 ∧
    a.cell (Q-1) = none ∧ b.cell (Q-1) = none

/-- The two timers for the right sides, on the states at integer dates. `B n i` is a last moment contact of i between
the dates n and n+1 with a partner of no higher load, `H n i` any such contact. -/
structure DateClocks (Q : ℤ) (M D : ℕ) (F : ℕ → Field) (B H : ℕ → ℤ → Prop) (N : ℕ) : Prop where
  wait : ∀ i a b, i < Q-1 → a ≤ b → b ≤ N → (∀ n, a ≤ n → n ≤ b → Waiting (F n).view i) →
    (∀ n, a ≤ n → n < b → ¬B n i) → b ≤ a+M
  fall : ∀ i a b, i < Q-1 → a ≤ b → b ≤ N → (∀ n, a ≤ n → n ≤ b → Struck (F n).view i) →
    (∀ n, a ≤ n → n < b → ¬H n i) → b ≤ a+D

variable {Q : ℤ} {M D N : ℕ} {F : ℕ → Field} {B H : ℕ → ℤ → Prop}

/-- A window of the sequence shows all states and events of the dates strictly inside. -/
theorem inner {m : ℕ → ℕ} (pos : ∀ n < N, 0 < m n) {t u : ℕ} :
    ∀ n, dateOf m N t < n → n < dateOf m N u → t ≤ start m n ∧ start m (n+1) ≤ u ∧ start m n < u := by
  intro n a b
  have hN := date_le m N u
  have p := pos n (by omega)
  refine ⟨?_,?_,?_⟩
  · by_contra! g
    have := date_ge (N := N) (show n ≤ N by omega) g.le; omega
  · exact (start_mono m b).trans (date_low m N u)
  · have := (start_mono m b).trans (date_low m N u)
    simp only [start] at this; omega

theorem DateClocks.micro (C : DateClocks Q M D F B H N) {m : ℕ → ℕ} {f : ℕ → Field} {h : ℕ → ℤ → Prop}
    (pos : ∀ n < N, 0 < m n) (at' : ∀ n ≤ N, f (start m n) = F n)
    (bend : ∀ n < N, ∀ i, B n i → ∃ k, start m n ≤ k ∧ k < start m (n+1) ∧ Bend (f k) (h k) i)
    (hit : ∀ n < N, ∀ i, H n i → ∃ k, start m n ≤ k ∧ k < start m (n+1) ∧ h k i) :
    Clocks Q (M+2) (D+2) f h (dateOf m N) (start m N) := by
  constructor
  · intro i t u iQ tu uK all
    by_contra! g
    have sees := inner pos (t := t) (u := u)
    have hN := date_le m N u
    have := C.wait i (dateOf m N t+1) (dateOf m N u-1) iQ (by omega) (by omega) (fun n a b => ?_) (fun n a b q => ?_)
    · omega
    · obtain ⟨p,_,r⟩ := sees n (by omega) (by omega)
      rw [← at' n (by omega)]
      exact (all _ p r).1
    · obtain ⟨p,_,_⟩ := sees n (by omega) (by omega)
      obtain ⟨_,_,r⟩ := sees (n+1) (by omega) (by omega)
      obtain ⟨k,k1,k2,k3⟩ := bend n (by omega) i q
      exact (all k (by omega) (by omega)).2 (by omega) k3
  · intro i t u iQ tu uK all
    by_contra! g
    have sees := inner pos (t := t) (u := u)
    have hN := date_le m N u
    have := C.fall i (dateOf m N t+1) (dateOf m N u-1) iQ (by omega) (by omega) (fun n a b => ?_) (fun n a b q => ?_)
    · omega
    · obtain ⟨p,_,r⟩ := sees n (by omega) (by omega)
      rw [← at' n (by omega)]
      exact (all _ p r).1
    · obtain ⟨p,_,_⟩ := sees n (by omega) (by omega)
      obtain ⟨_,_,r⟩ := sees (n+1) (by omega) (by omega)
      obtain ⟨k,k1,k2,k3⟩ := hit n (by omega) i q
      exact (all k (by omega) (by omega)).2 (by omega) k3

/-- A fixed final blank permits the one-sided erosion bound. -/
theorem dates_pinned {BR HR BL HL : ℕ → ℤ → Prop} (l : ℕ → List (Field × Label))
    (path : ∀ n < N, Path (Good Q) (l n) (F n) (F (n+1))) (ne : ∀ n < N, l n ≠ [])
    (bendR : ∀ n < N, ∀ i, BR n i → ∃ x ∈ l n, Bend x.1 x.2.1 i) (hitR : ∀ n < N, ∀ i, HR n i → ∃ x ∈ l n, x.2.1 i)
    (bendL : ∀ n < N, ∀ i, BL n i → ∃ x ∈ l n, Bend (x.1.flip Q) (mirror Q x.2.2) i)
    (hitL : ∀ n < N, ∀ i, HL n i → ∃ x ∈ l n, mirror Q x.2.2 i)
    (right : DateClocks Q M D F BR HR N) (left : DateClocks Q M D (fun n => (F n).flip Q) BL HL N)
    {H : ℕ} (width : Q = 109) (small : M+2 ≤ 3200030*H) (die : D+2 ≤ 6100*H)
    (posH : 0 < H) (late : 370000000000*H ≤ N) : ∀ i, (F N).cell i = none := by
  obtain ⟨f,e,m,pos,st,at',all⟩ := splice (R := Good Q) F l N ((fun _ => False),(fun _ => False)) path ne
  have K : 0 < start m N := by
    have := pos 0 (by omega)
    have := start_mono m (show 1 ≤ N by omega)
    simp only [start] at this; omega
  have R : Record Q (M+2) (D+2) f (fun w => (e w).1) (fun w => (e w).2) (dateOf m N) (start m N) := by
    refine ⟨fun t h => ?_,fun t h => (st t h).2.2.1,right.micro pos at' ?_ ?_,
      left.micro pos (fun n h => by rw [at' n h]) ?_ ?_⟩
    · rcases h.lt_or_eq with q|q
      · exact (st t q).1
      · have := (st (t-1) (by omega)).2.1
        rwa [show t-1+1 = t by omega] at this
    · intro n h i b
      obtain ⟨x,hx,q⟩ := bendR n h i b
      obtain ⟨k,k1,k2,k3,k4⟩ := all n h x hx
      exact ⟨k,k1,k2,by rw [k3,k4]; exact q⟩
    · intro n h i b
      obtain ⟨x,hx,q⟩ := hitR n h i b
      obtain ⟨k,k1,k2,k3,k4⟩ := all n h x hx
      exact ⟨k,k1,k2,by rw [k4]; exact q⟩
    · intro n h i b
      obtain ⟨x,hx,q⟩ := bendL n h i b
      obtain ⟨k,k1,k2,k3,k4⟩ := all n h x hx
      exact ⟨k,k1,k2,by rw [k3,k4]; exact q⟩
    · intro n h i b
      obtain ⟨x,hx,q⟩ := hitL n h i b
      obtain ⟨k,k1,k2,k3,k4⟩ := all n h x hx
      exact ⟨k,k1,k2,by rw [k4]; exact q⟩
  have T0 : dateOf m N 0 = 0 := date_eq (Nat.zero_le _) (by simp [start]) (by
    have := pos 0 (by omega); simp only [start]; omega)
  have TN : dateOf m N (start m N) = N := le_antisymm (date_le ..) (date_ge le_rfl le_rfl)
  have empty (t : ℕ) (ht : t ≤ start m N) : (f t).cell (Q-1) = none := by
    rcases ht.lt_or_eq with q|q
    · exact (st t q).2.2.2.1
    have := (st (t-1) (by omega)).2.2.2.2
    rwa [show t-1+1 = t by omega] at this
  have final := R.pinnedEmpty width small die posH (by rw [T0,TN]; omega) empty
  rwa [at' N le_rfl] at final

end
end Gacs.Paper.Contested.Erosion
