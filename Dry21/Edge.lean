module

public import Dry21.Inward
public import Dry21.Balance
public import Gacs.Paper.Gap15.ClockTwoBands

/-! §16.4. The price after the initial sweep. A member reached by
the inward path is still in one of the two boundary bands. The phase
forces it into the old one. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15

def clockDate (s : Level) (a : Time) (n : ℕ) := a+(n:Time)*s.high

theorem clockDate_mono (s : Level) (a : Time) (h : k ≤ n) :
    clockDate s a k ≤ clockDate s a n :=
  add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le) _

theorem clockDate_add (s : Level) (a : Time) (k n : ℕ) :
    clockDate s a k + (n:Time)*s.high = clockDate s a (k+n) := by
  rw [clockDate,clockDate,Nat.cast_add,add_mul,add_assoc]

theorem edge_next {c d : Cell s} {dir : Bool}
    (link : siblings c d dir) (h : edgeAge k c.age) : edgeAge (k+1) d.age := by
  have h₀ := (link_facts _ _ _ link).1
  unfold consistentTime common Thirteen.layer straddle cutPair at h₀
  unfold edgeAge at *
  omega

theorem edge_row {c : ℕ → Cell s} (row : Thirteen.full c)
    (on : k < s.Q) (late : s.U ≤ (c k).age.val + 5000*s.Q) (i : ℕ) (fi : i < s.Q) :
    edgeAge (5002*s.Q) (c i).age := by
  have left (d n : ℕ) (fd : d < s.Q) (h : edgeAge n (c d).age) :
      edgeAge (n+d) (c 0).age := by
    induction d generalizing n with
    | zero => exact h
    | succ d ih =>
      rw [show n+d.succ = (n+1)+d by omega]
      exact ih (n+1) (by omega) (edge_next (Thirteen.swap _ _ _ (row.1.2 _ fd)) h)
  have right : edgeAge (5000*s.Q+k+i) (c i).age := by
    induction i with
    | zero => exact left k _ on (.inr late)
    | succ i ih => exact edge_next (row.1.2 _ fi) (ih (by omega))
  unfold edgeAge at *
  omega

theorem phase_floor (phase : priorPhase s a t k) (d : clockDate s a n ≤ t) :
    4*n ≤ k := by
  have ratio : 4*(s.low/4) ≤ s.high := by
    rw [show 4*(s.low/4) = s.low by ring]
    exact (limits s).2.2.2.1
  have bound : ((4*n:ℕ):Time)*(s.low/4) ≤ (k:Time)*(s.low/4) := by
    calc
      _ = (n:Time)*(4*(s.low/4)) := by push_cast; ring
      _ ≤ (n:Time)*s.high := mul_le_mul_of_nonneg_left ratio zero_le
      _ ≤ _ := le_of_add_le_add_left (d.trans (le_self_add.trans phase))
  have positive : 0 < s.low := (limits s).2.2.1
  exact Nat.cast_le.mp (le_of_mul_le_mul_right bound (by positivity))

def sweep (s : Level) (a : Time) := clockDate s a (100000*s.Q)

theorem edge_window (strip : j.Intact o a b)
    (initial : ∀ i < j.s.Q, edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age)
    (atDate : t ∈ Set.Icc a b) (short : t ≤ EarlyStrip.margin j (sweep j.s a))
    (res : resident j.r j.h o ⟨x,t⟩) (mem : (headAt j.r j.h ⟨x,t⟩).kind = .member) :
    edgeAge (220000*j.s.Q) (headAt j.r j.h ⟨x,t⟩).age := by
  obtain ⟨i,on,rfl⟩ := j.in_pitch res mem
  have run : MemberRun j.A (Nineteen.place j.s o i) a t :=
    ⟨j.ground,atDate.1,fun z h => ((strip.held z ⟨h.1,h.2.trans atDate.2⟩).2 i on).2,
      fun _ h => strip.safe _ on _ ⟨h.1,h.2.trans atDate.2⟩⟩
  have span : t ≤ clockDate j.s a (100000*j.s.Q+2820) := by
    rw [← clockDate_add,Nat.cast_ofNat]
    exact short
  have edge := j.edge_drift run span (initial i on)
  change edgeAge _ (headAt j.r j.h ⟨Nineteen.place j.s o i,t⟩).age at edge
  have := (stages j.s).1
  unfold edgeAge at *
  omega

theorem sweep_price (f : funded j.s) (strip : j.Intact o a b)
    (initial : ∀ i < j.s.Q, edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age)
    (lo : sweep j.s a ≤ v) (hi : v ≤ b) (soon : v ≤ EarlyStrip.margin j (sweep j.s a))
    (now : j.priorCell o a ⟨x,v⟩) :
    j.s.U ≤ (headAt j.r j.h ⟨x,v⟩).age.val + 10200010000*j.s.Q := by
  by_contra! far
  have q := (stages j.s).1
  have cap : (headAt j.r j.h ⟨x,v⟩).age.val + 2*j.s.Q ≤ stopAt j.s := by
    unfold stopAt shrinkAges
    omega
  let u := clockDate j.s a (99000*j.s.Q)
  have paid : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ u := by
    change clockDate j.s a 2 + _ ≤ u
    rw [clockDate_add]
    exact clockDate_mono _ _ (by omega)
  have time : u+((2*j.s.Q*267:ℕ):Time)*j.s.high ≤ v := by
    unfold u
    rw [clockDate_add]
    exact (clockDate_mono _ _ (by omega)).trans lo
  have phase : priorPhase j.s a v ((headAt j.r j.h ⟨x,v⟩).age.val+0) := by
    simpa only [age,zero_mul,add_zero] using now.2.2
  have short : j.clearBand o a v :=
    fun z d t l h => strip.dry z d t l (h.trans (add_le_add_left hi _))
  obtain ⟨t,ht,y,res,mem,young,old⟩ :=
    j.inward_member f short now.1 le_rfl phase (j.inside_radius now.1) cap paid time le_rfl
  have floor := phase_floor old ht.1
  have edge := j.edge_window strip initial ⟨le_self_add.trans ht.1,ht.2.trans hi⟩
    (ht.2.trans soon) res mem
  change _ ≤ 220000*j.s.Q ∨ j.s.U ≤ _ + 220000*j.s.Q at edge
  omega

theorem sweep_base (f : funded j.s) (strip : j.Intact o a b)
    (initial : ∀ i < j.s.Q, edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age) :
    Intact.laterInitial j o a b (sweep j.s a)
      (EarlyStrip.margin j (sweep j.s a) + (splitSpan j.s:Time)*j.s.high) := by
  intro x v lo soon hi now
  have high := j.sweep_price f strip initial lo hi soon now
  apply add_le_add soon
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply Nat.cast_le.mpr
  exact near_price _ (by simpa only [age,zero_mul,add_zero] using high)
    (cutCalls_cap _ (march_range _).2 (by decide))

end Stage
end
end Gacs.Paper.Frontier

