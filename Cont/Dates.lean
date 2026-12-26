module

public import Cont.Splice
public import Cont.Strange

/-! A record of a row from its states at the integer dates. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

/-- Who is struck from the right and from the left, and whether the event is odd. -/
abbrev Label := (ℤ → Prop) × (ℤ → Prop) × Prop

/-- Loads are small and links have cells at both ends. -/
def Neat (Q : ℤ) (a : Field) : Prop := Tidy Q a ∧ ∀ i z, a.cell i = some z → z.lev ≤ top

theorem Neat.sound {Q : ℤ} {a : Field} (h : Neat Q a) : Sound Q a.view := view_sound h.1 h.2

/-- One event between sound rows. Odd events meet only rows which are neither complete nor empty. -/
def Good (Q : ℤ) (a : Field) (e : Label) (b : Field) : Prop :=
  Neat Q a ∧ Neat Q b ∧ ((¬e.2.2 ∧ Act Q a b e.1 e.2.1) ∨ (e.2.2 ∧ Odd Q a b ∧ ¬Full Q a ∧ ¬Bare a))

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

/-- The number of odd events in a list. -/
def oddities (l : List (Field × Label)) : ℕ := l.countP fun x => decide x.2.2.2

/-- What a splice of the lists of all dates gives. -/
theorem joined {BR HR BL HL : ℕ → ℤ → Prop} (l : ℕ → List (Field × Label))
    (path : ∀ n < N, Path (Good Q) (l n) (F n) (F (n+1))) (ne : ∀ n < N, l n ≠ [])
    (bendR : ∀ n < N, ∀ i, BR n i → ∃ x ∈ l n, Bend x.1 x.2.1 i) (hitR : ∀ n < N, ∀ i, HR n i → ∃ x ∈ l n, x.2.1 i)
    (bendL : ∀ n < N, ∀ i, BL n i → ∃ x ∈ l n, Bend (x.1.flip Q) (mirror Q x.2.2.1) i)
    (hitL : ∀ n < N, ∀ i, HL n i → ∃ x ∈ l n, mirror Q x.2.2.1 i)
    (right : DateClocks Q M D F BR HR N) (left : DateClocks Q M D (fun n => (F n).flip Q) BL HL N) :
    ∃ (f : ℕ → Field) (e : ℕ → Label) (T : ℕ → ℕ) (K : ℕ), (∀ w < K, Good Q (f w) (e w) (f (w+1))) ∧ f 0 = F 0 ∧ f K = F N ∧
      Monotone T ∧ (∀ w < K, T (w+1) ≤ T w+1) ∧ (0 < N → T 0 = 0) ∧ T K = N ∧ Clocks Q (M+2) (D+2) f (fun w => (e w).1) T K ∧
      Clocks Q (M+2) (D+2) (fun w => (f w).flip Q) (fun w => mirror Q (e w).2.1) T K ∧
      (∀ n ≤ N, ∃ t ≤ K, f t = F n ∧ T t = n) ∧
      odds (fun w => (e w).2.2) 0 K = ((List.range N).map fun n => oddities (l n)).sum := by
  obtain ⟨f,e,m,pos,st,at',all,ls⟩ := splice (R := Good Q) F l N ((fun _ => False),(fun _ => False),False) path ne
  refine ⟨f,e,dateOf m N,start m N,st,at' 0 (Nat.zero_le _),at' N le_rfl,date_mono m N,fun w hw => ?_,fun N0 => ?_,
    le_antisymm (date_le ..) (date_ge le_rfl le_rfl),right.micro pos at' ?_ ?_,
      left.micro pos (fun n h => by rw [at' n h]) ?_ ?_,fun n h => ⟨start m n,start_mono m h,at' n h,?_⟩,?_⟩
  · by_contra! g
    have a := date_le m N (w+1)
    have b := date_low m N (w+1)
    have c : start m (dateOf m N (w+1)-1) ≤ w := by
      have := pos (dateOf m N (w+1)-1) (by omega)
      have e : dateOf m N (w+1) = dateOf m N (w+1)-1+1 := by omega
      rw [e,start] at b; omega
    have := date_ge (N := N) (by omega) c
    omega
  · exact date_eq (Nat.zero_le _) (by simp [start]) (by have := pos 0 N0; simp only [start]; omega)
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
  · rcases h.lt_or_eq with q|rfl
    · exact date_eq h le_rfl (by have := pos n q; simp only [start]; omega)
    · exact le_antisymm (date_le ..) (date_ge le_rfl le_rfl)
  · have := count_blocks (S := Field) (fun x : Label => x.2.2) N ls
    unfold oddities
    rw [← this]
    simp only [odds,Nat.zero_le,true_and]
    rw [List.countP_map,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext w; simp

/-- **A row observed at integer dates, with few odd events, is complete or empty at the end.** -/
theorem dates_decided {BR HR BL HL : ℕ → ℤ → Prop} (l : ℕ → List (Field × Label))
    (path : ∀ n < N, Path (Good Q) (l n) (F n) (F (n+1))) (ne : ∀ n < N, l n ≠ [])
    (bendR : ∀ n < N, ∀ i, BR n i → ∃ x ∈ l n, Bend x.1 x.2.1 i) (hitR : ∀ n < N, ∀ i, HR n i → ∃ x ∈ l n, x.2.1 i)
    (bendL : ∀ n < N, ∀ i, BL n i → ∃ x ∈ l n, Bend (x.1.flip Q) (mirror Q x.2.2.1) i)
    (hitL : ∀ n < N, ∀ i, HL n i → ∃ x ∈ l n, mirror Q x.2.2.1 i)
    (right : DateClocks Q M D F BR HR N) (left : DateClocks Q M D (fun n => (F n).flip Q) BL HL N) {K : ℕ}
    (few : ((List.range N).map fun n => oddities (l n)).sum ≤ K)
    (late : (135*Q.toNat+181+360*K)*(221*(M+2+(D+2))) < N) : Full Q (F N) ∨ Bare (F N) := by
  obtain ⟨f,e,T,k,st,_,fk,mono,tick,T0,TN,cr,cl,_,od⟩ := joined l path ne bendR hitR bendL hitL right left
  have k0 : 0 < k := by
    by_contra! g
    obtain rfl : k = 0 := by omega
    have := T0 (by omega); omega
  have neat (t : ℕ) (h : t ≤ k) : Neat Q (f t) := by
    rcases h.lt_or_eq with q|q
    · exact (st t q).1
    · have := (st (t-1) (by omega)).2.1
      rwa [show t-1+1 = t by omega] at this
  have B : Base Q (M+2) (D+2) f (fun w => (e w).1) (fun w => (e w).2.1) T k :=
    ⟨fun t h => (neat t h).1,fun t h => (neat t h).2,cr,cl⟩
  have bound := Nat.mul_le_mul_right (221*(M+2+(D+2))) (show 135*Q.toNat+181+360*odds (fun w => (e w).2.2) 0 k ≤
    135*Q.toNat+181+360*K by omega)
  obtain ⟨t,tk,h⟩ := B.decided (o := fun w => (e w).2.2) mono tick (by omega)
    (fun t h no => ((st t h).2.2.resolve_right fun q => no q.1).2) (fun t h yes => ((st t h).2.2.resolve_left fun q => q.1 yes).2.1)
    (by have := T0 (by omega); omega)
  have keep : ∀ s, t ≤ s → s ≤ k → Full Q (f s) ∨ Bare (f s) := by
    intro s ts
    induction s, ts using Nat.le_induction with
    | base => exact fun _ => h
    | succ s ts ih =>
      intro sk
      have ih := ih (by omega)
      rcases (st s (by omega)).2.2 with ⟨_,ac⟩|⟨_,_,a,b⟩
      · exact ih.imp (ac.full (neat s (by omega)).1 (neat _ sk).1) ac.bare
      · exact (ih.elim a b).elim
  rw [← fk]; exact keep k tk le_rfl

/-- Without odd events the older bound holds. -/
theorem dates_complete_or_empty {BR HR BL HL : ℕ → ℤ → Prop} (l : ℕ → List (Field × Label))
    (path : ∀ n < N, Path (Good Q) (l n) (F n) (F (n+1))) (ne : ∀ n < N, l n ≠ [])
    (bendR : ∀ n < N, ∀ i, BR n i → ∃ x ∈ l n, Bend x.1 x.2.1 i) (hitR : ∀ n < N, ∀ i, HR n i → ∃ x ∈ l n, x.2.1 i)
    (bendL : ∀ n < N, ∀ i, BL n i → ∃ x ∈ l n, Bend (x.1.flip Q) (mirror Q x.2.2.1) i)
    (hitL : ∀ n < N, ∀ i, HL n i → ∃ x ∈ l n, mirror Q x.2.2.1 i)
    (right : DateClocks Q M D F BR HR N) (left : DateClocks Q M D (fun n => (F n).flip Q) BL HL N)
    (none' : ((List.range N).map fun n => oddities (l n)).sum = 0)
    (late : wearTime Q (M+2) (D+2) < N) : Full Q (F N) ∨ Bare (F N) := by
  obtain ⟨f,e,T,k,st,_,fk,mono,_,T0,TN,cr,cl,_,od⟩ := joined l path ne bendR hitR bendL hitL right left
  have k0 : 0 < k := by
    by_contra! g
    obtain rfl : k = 0 := by omega
    have := T0 (by omega); omega
  have plain (t : ℕ) (h : t < k) : ¬(e t).2.2 := fun q => by
    have := odds_step (o := fun w => (e w).2.2) (Nat.zero_le t) h q
    omega
  have R : Record Q (M+2) (D+2) f (fun w => (e w).1) (fun w => (e w).2.1) T k := by
    refine ⟨fun t h => ?_,fun t h => ((st t h).2.2.resolve_right fun q => plain t h q.1).2,cr,cl⟩
    rcases h.lt_or_eq with q|q
    · exact (st t q).1.sound
    · have := (st (t-1) (by omega)).2.1.sound
      rwa [show t-1+1 = t by omega] at this
  have := R.complete_or_empty mono (by rw [T0 (by omega),TN]; omega)
  rwa [fk] at this

end
end Gacs.Paper.SteadyBirth.Erosion
