module

public import Gacs.Paper.Uniform.LiveWindow23

/-! The windows of one period, chained. From the first listening window on,
every quiet row of a young cell holds the word its neighbor colony offers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {t n : ℕ}

/-- The start of a period, and the age of a cell inside it. -/
def day (s : Level) (n : ℕ) := 132*(s.U*n)
def aged (s : Level) (n t : ℕ) (y : ℤ) := (t-day s n-skew s (y%s.Q))/132

theorem lag_le (s : Level) (y : ℤ) : skew s (y%s.Q) ≤ 65*s.Q := by
  have q := (stages s).1
  exact sides s _ ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem tick_at (ck : Clocked v d t) (y : ℤ) :
    tick v d t y = count s.next (y%s.next.Q) t % s.next.U := by
  have q := (stages s.next).1
  have root : Turn.seat s.next (y-y%s.next.Q) = 0 := by
    unfold Turn.seat
    exact Int.emod_eq_zero_of_dvd (Int.dvd_self_sub_emod)
  have f := (Drainage.front ck root (i:=y%s.next.Q)
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩).2.1
  have e : d.port v 0 t y = d.port v (y-y%s.next.Q) t (y%s.next.Q) := by
    unfold Seed.port Seed.site
    rw [zero_add,sub_add_cancel]
  exact (congrArg (fun z => z.center.here.age) e).trans f

theorem tick_day (ck : Clocked v d t) (y : ℤ) (lo : n = 0 ∨ day s.next n+65*s.next.Q ≤ t)
    (hi : t < day s.next n+132*s.next.U) : tick v d t y = aged s.next n t y := by
  rw [tick_at ck]
  have l := lag_le s.next y
  unfold aged count
  generalize skew s.next (y%s.next.Q) = a at *
  unfold day at *
  rcases lo with rfl|lo
  · rw [Nat.mul_zero,Nat.mul_zero,Nat.sub_zero]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) lo)
  rw [show 132*(s.next.U*n)+r-a = 132*(s.next.U*n)+(r-a) by omega,
    show 132*(s.next.U*n)+r-132*(s.next.U*n)-a = r-a by omega,
    Nat.mul_add_div (by decide),Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- The installed scale leaves room for every window before Compute. -/
theorem roomy (s : Level) (big : 2^19 ≤ s.plan.K) (fund : Eleven.funded s.plan) :
    s.plan.K*s.Q+8192*s.Q ≤ Seal23.spacing s ∧ 514*Seal23.spacing s ≤ s.compute := by
  have pp : 1 ≤ s.next.P := Nat.one_le_iff_ne_zero.mpr (by
    have := (stages s).2.1
    intro z
    unfold Level.compute at this
    rw [z] at this; simp at this)
  unfold Eleven.funded at fund
  unfold Seal23.spacing Level.compute
  generalize s.next.P = P at *
  generalize s.plan.K = K at *
  generalize s.plan.R = R at *
  have rp : R ≤ R*P := Nat.le_mul_of_pos_right _ pp
  rw [show K*R*P = K*(R*P) by ring]
  generalize R*P = Z at *
  constructor
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [← mul_assoc,← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have a : 524288*Z ≤ K*Z := Nat.mul_le_mul_right _ (by omega)
  have b : K*263168 ≤ K*Z := Nat.mul_le_mul_left _ (by omega)
  omega

/-- What a settled receiver holds: the mark and both halves of the offered word. -/
structure Settled (v : Literal p m) (d : Seed s) (low aux : Spot → Thread) (A t : ℕ) (y : ℤ)
    (j : Bool) : Prop where
  mark : ((d.memo v 0 t y).latch.port j).adj = true
  low : ∀ b, low (t,y) (Slot.box (bay j false) b) =
    low (A,y+(s.next.Q:ℤ)*dir j) (Slot.box (originSlot (!j) false) b)
  aux : ∀ b, aux (t,y) (Slot.box (bay j true) b) =
    aux (A,y+(s.next.Q:ℤ)*dir j) (Slot.box (originSlot (!j) true) b)

section step
variable (ck : Clocked v d t) {job : Wave.Triple s} (fee : Funded v (task job))
    (md : p.mode = .guarded) {y : ℤ} {j : Bool} {low aux : Spot → Thread} {A : ℕ}
include ck fee md

/-- A row that neither blanks nor listens keeps the receiver settled. -/
theorem settled_rest (young : tick v d t y < s.next.compute)
    (cl : Carrier v d low false t) (ca : Carrier v d aux true t)
    (still : (d.memo v 0 t y).latch.receiving = false ∨
      Seal23.resetting s.next (tick v d t y) = false ∧ Seal23.listening s.next (tick v d t y) = false)
    (h : Settled v d low aux A t y j) : Settled v d low aux A (t+1) y j := by
  refine ⟨?_,fun b => (cl.rest y j b still).trans (h.low b),fun b => (ca.rest y j b still).trans (h.aux b)⟩
  have e : Seal23.localPair (d.memo v 0 (t+1) y) j = Seal23.localPair (d.memo v 0 t y) j := by
    rw [pair_step ck fee md young j]
    unfold Seal23.receive
    rcases still with q|⟨a,c⟩
    · simp [q]
    simp [a,c]
  exact (congrArg Seal23.Pair.adj e).trans h.mark

theorem open_fresh (young : tick v d t y < s.next.compute)
    (e : tick v d t y < Seal23.spacing s.next) : open_ v d (t+1) y := by
  unfold open_
  rw [open_step ck fee md young,ite_eq_left e]

theorem open_keep (young : tick v d t y < s.next.compute) (o : open_ v d t y)
    (e : tick v d t y%Seal23.spacing s.next ≠ 4096*s.next.Q+s.next.Q+84*s.next.Q) : open_ v d (t+1) y := by
  unfold open_ at *
  rw [open_step ck fee md young,o]
  split
  · rfl
  rw [show (tick v d t y%Seal23.spacing s.next == 4096*s.next.Q+s.next.Q+84*s.next.Q) = false from
    beq_eq_false_iff_ne.mpr e]
  simp

theorem shut_keep (young : tick v d t y < s.next.compute)
    (e : Seal23.spacing s.next ≤ tick v d t y) (o : ¬ open_ v d t y) : ¬ open_ v d (t+1) y := by
  unfold open_ at *
  rw [open_step ck fee md young,ite_eq_right (Nat.not_lt.mpr e),Bool.eq_false_iff.mpr o]
  simp
end step

theorem split_at {S k r : ℕ} (h : r < S) : (S*k+r)/S = k ∧ (S*k+r)%S = r := by
  rw [Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  exact ⟨by omega,rfl⟩

/-- The first ages of a window, before its delivery is complete. -/
def unsettled (s : Level) (T : ℕ) :=
  T/Seal23.spacing s ≤ 512 ∧ T%Seal23.spacing s < 4*s.Q

theorem chained {x : ℤ} {j : Bool} {low aux : Spot → Thread} {A B : ℕ}
    (root : Turn.seat s.next x = 0) (clock : ∀ t, A ≤ t → t ≤ B → Clocked v d t)
    {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)
    (big : 2^19 ≤ s.next.plan.K)
    (start : A = day s.next n+132*(s.next.plan.K*s.next.Q+2)+65*s.next.Q)
    (stop : B = day s.next n+132*s.next.compute)
    (cl : ∀ t, A ≤ t → t < B → Carrier v d low false t)
    (ca : ∀ t, A ≤ t → t < B → Carrier v d aux true t) {a : ℕ} (ha : a < s.next.Q) :
    ∀ t, A ≤ t → t ≤ B → Seal23.spacing s.next ≤ aged s.next n t (x+a) →
      ((d.memo v 0 t (x+a)).latch.receiving = false → Settled v d low aux A t (x+a) j) ∧
      (¬ unsettled s.next (aged s.next n t (x+a)) → Settled v d low aux A t (x+a) j) := by
  obtain ⟨wide,fits⟩ := roomy s.next big fee.fund
  have st := stages s.next
  have q := st.1
  have cu : s.next.compute < s.next.U := by omega
  have cp : s.next.process = s.next.compute+s.next.compute := rfl
  have tk (t : ℕ) (l : A ≤ t) (h : t ≤ B) (y : ℤ) : tick v d t y = aged s.next n t y :=
    tick_day (clock t l h) y (.inr (by omega)) (by omega)
  have yg (t : ℕ) (l : A ≤ t) (h : t < B) (y : ℤ) : tick v d t y < s.next.compute := by
    rw [tk t l h.le]; unfold aged; omega
  have cm (t : ℕ) (l : A ≤ t) (h : t < B) (y : ℤ) : safe s.next (some (tick v d t y)) = true := by
    have u := yg t l h y
    have lg := lag_le s.next y
    have g : s.next.plan.K*s.next.Q < tick v d t y := by
      rw [tk t l h.le]; unfold aged
      omega
    change decide (s.next.plan.K*s.next.Q < tick v d t y ∧
      tick v d t y+s.next.plan.K*s.next.Q ≤ s.next.process) = true
    exact decide_eq_true ⟨g,by omega⟩
  have lg := lag_le s.next (x+a)
  intro t l
  induction t,l using Nat.le_induction with
  | base =>
    intro _ h
    exfalso
    unfold aged at h
    omega
  | succ t l ih =>
    intro hi h
    have ck := clock t l (by omega)
    have y := yg t l (by omega) (x+a)
    have now := tk t l (by omega) (x+a)
    have next_ : aged s.next n (t+1) (x+a) = aged s.next n t (x+a) ∨
        aged s.next n (t+1) (x+a) = aged s.next n t (x+a)+1 := by unfold aged; omega
    have spos : 0 < Seal23.spacing s.next := by omega
    rcases Nat.lt_or_ge (aged s.next n t (x+a)) (Seal23.spacing s.next) with e|e
    · have o := open_fresh ck fee md y (by omega)
      have z : aged s.next n (t+1) (x+a) = Seal23.spacing s.next := by omega
      refine ⟨fun c => absurd (o.symm.trans c) (by decide),fun c => absurd ?_ c⟩
      rw [z]
      exact ⟨by rw [Nat.div_self spos]; decide,by rw [Nat.mod_self]; omega⟩
    have old := ih (by omega) e
    by_cases o : open_ v d t (x+a)
    swap
    · have g := settled_rest ck fee md y (cl t l (by omega)) (ca t l (by omega))
        (.inl (Bool.eq_false_iff.mpr o)) (old.1 (Bool.eq_false_iff.mpr o))
      exact ⟨fun _ => g,fun _ => g⟩
    have dm := Nat.div_add_mod (aged s.next n t (x+a)) (Seal23.spacing s.next)
    have ml := Nat.mod_lt (aged s.next n t (x+a)) spos
    have dp : 0 < aged s.next n t (x+a)/Seal23.spacing s.next := Nat.div_pos e spos
    by_cases w : aged s.next n t (x+a)/Seal23.spacing s.next ≤ 512 ∧
        aged s.next n t (x+a)%Seal23.spacing s.next < 4096*s.next.Q
    swap
    · have g := settled_rest ck fee md y (cl t l (by omega)) (ca t l (by omega)) (j:=j) (A:=A) (.inr (by
          rw [now]
          unfold Seal23.resetting Seal23.listening
          constructor
          · by_cases z : aged s.next n t (x+a)/Seal23.spacing s.next ≤ 512
            · rw [show (aged s.next n t (x+a)%Seal23.spacing s.next == 0) = false from
                beq_eq_false_iff_ne.mpr (by omega),Bool.and_false]
            rw [decide_eq_false (by omega),Bool.false_and]
          by_cases z : aged s.next n t (x+a)/Seal23.spacing s.next ≤ 512
          · rw [decide_eq_false (p:=0 < aged s.next n t (x+a)%Seal23.spacing s.next ∧ _) (by omega),
              Bool.and_false]
          rw [decide_eq_false (by omega),Bool.false_and])) (old.2 (by unfold unsettled; omega))
      exact ⟨fun _ => g,fun _ => g⟩
    by_cases f : aged s.next n t (x+a)%Seal23.spacing s.next+1 < 4*s.next.Q
    · have o' := open_keep ck fee md y o (by rw [now]; omega)
      refine ⟨fun c => absurd (o'.symm.trans c) (by decide),fun c => absurd ?_ c⟩
      rcases next_ with z|z
      · rw [z]; exact ⟨w.1,by omega⟩
      have u := split_at (S:=Seal23.spacing s.next) (k:=aged s.next n t (x+a)/Seal23.spacing s.next)
        (r:=aged s.next n t (x+a)%Seal23.spacing s.next+1) (by omega)
      rw [← add_assoc,dm] at u
      rw [z]
      exact ⟨by rw [u.1]; exact w.1,by rw [u.2]; exact f⟩
    -- deep inside a listening window of an open receiver
    generalize hk : aged s.next n t (x+a)/Seal23.spacing s.next = k at *
    generalize hS : Seal23.spacing s.next = S at *
    have ks : S ≤ S*k := Nat.le_mul_of_pos_right _ dp
    let L := day s.next n+skew s.next ((x+a)%s.next.Q)+132*(S*k+1)
    have hL : L = day s.next n+skew s.next ((x+a)%s.next.Q)+132*(S*k+1) := rfl
    have tl : L+200*s.next.Q ≤ t+1 := by
      have : 132*(aged s.next n t (x+a)) ≤ t-day s.next n-skew s.next ((x+a)%s.next.Q) := by
        unfold aged; omega
      omega
    have span (r : ℕ) (r0 : L ≤ r) (r1 : r < t+1) :
        S*k+1 ≤ aged s.next n r (x+a) ∧ aged s.next n r (x+a) ≤ aged s.next n t (x+a) := by
      constructor
      · unfold aged; omega
      unfold aged; exact Nat.div_le_div_right (by omega)
    have parts (r : ℕ) (r0 : L ≤ r) (r1 : r < t+1) : aged s.next n r (x+a)/S = k ∧
        0 < aged s.next n r (x+a)%S ∧ aged s.next n r (x+a)%S < 4096*s.next.Q := by
      obtain ⟨u,z⟩ := span r r0 r1
      obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) u)
      have h := split_at (S:=S) (k:=k) (r:=c) (by omega)
      rw [hc,h.1,h.2]
      omega
    have opened (r : ℕ) (r0 : L ≤ r) (r1 : r < t+1) : open_ v d r (x+a) := by
      by_contra no
      have go : ∀ u, r ≤ u → u ≤ t → ¬ open_ v d u (x+a) := by
        intro u ru
        induction u,ru using Nat.le_induction with
        | base => intro _; exact no
        | succ u ru iu =>
          intro ut
          refine shut_keep (clock u (by omega) (by omega)) fee md (yg u (by omega) (by omega) _) ?_ (iu (by omega))
          rw [hS,tk u (by omega) (by omega)]
          have := (span u (by omega) (by omega)).1
          omega
      exact go t (by omega) le_rfl o
    have g := window root clock fee md yg cm cl ca (L:=L) (R:=t+1) (by omega) hi tl ha (j:=j) opened
      (fun r r0 r1 => by
        obtain ⟨-,z,-⟩ := parts r r0 r1
        unfold Seal23.resetting
        rw [tk r (by omega) (by omega),hS,show (aged s.next n r (x+a)%S == 0) = false from
          beq_eq_false_iff_ne.mpr (by omega),Bool.and_false])
      (fun r r0 r1 => by
        obtain ⟨z,c,e⟩ := parts r r0 r1
        unfold Seal23.listening
        rw [tk r (by omega) (by omega),hS,z,decide_eq_true ⟨dp,w.1⟩,decide_eq_true ⟨c,e⟩]; rfl)
      (t+1) tl le_rfl
    have g : Settled v d low aux A (t+1) (x+a) j := ⟨g.1,g.2.1,g.2.2⟩
    exact ⟨fun _ => g,fun _ => g⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
