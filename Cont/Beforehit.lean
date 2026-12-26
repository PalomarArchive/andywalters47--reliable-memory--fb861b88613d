module

public import Cont.Calmright
public import Cont.Seedword

/-! **A birth whose sender turns before the hit.** The strip N is clean, but it may end at a hit. If a stretch of the sender ends at an index i
which is `slackN` dates after the start T of the window or later, and `reserveN` dates before the end of the strip, then some base near the
target stands. The bases near x are bare `bodyN` dates before i (`Dryzone.calmed`), and then the two sender theorems apply. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o : ℤ} {A lo : Time} {a N T r₀ m i : ℕ}

/-- The sizes of all spans, in units of X = Q·H. -/
theorem spans (F : funded j.s) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) :
    160000000000000000*highN j.s ≤ j.s.Q*highN j.s ∧ 0 < highN j.s ∧
    bareN j ≤ 1460000000000000*(j.s.Q*highN j.s) ∧ shortN j+10*highN j.s ≤ 4700000000000000*(j.s.Q*highN j.s) ∧
    tailN j ≤ 2000000000001*(j.s.Q*highN j.s) ∧ endN j = 1346400002000*(j.s.Q*highN j.s) ∧
    earlyN j = 1742400002132*(j.s.Q*highN j.s) ∧ Window.seekN j = 98000000000*(j.s.Q*highN j.s) ∧
    5000000000000*(j.s.Q*highN j.s) ≤ ripeN j := by
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  refine ⟨one,highN_pos j,bare_size F wide,short_time F wide,?_,by unfold endN; ring,by unfold earlyN; ring,rfl,?_⟩
  · have e : tailN j = 2000000000000*(j.s.Q*highN j.s)+1000000000008*highN j.s := by unfold tailN splitSpan; ring
    rw [e]
    omega
  · have := Nat.mul_le_mul_right (highN j.s) (period_size F K).1
    have e1 : 200000000000000*j.s.Q*highN j.s = 200000000000000*(j.s.Q*highN j.s) := by ring
    rw [e1] at this
    have : 5000000000000*(j.s.Q*highN j.s) ≤ (j.s.U-j.s.Q)*highN j.s := by
      rw [Nat.sub_mul]; omega
    refine this.trans ?_
    unfold ripeN
    refine le_trans (Nat.mul_le_mul_right _ ?_) le_add_self
    omega

/-- The dates from bare ground to the end of the sender's stretch. -/
def bodyN (j : Stage (Assembly.receiver.design g) g.val) : ℕ := rivalN j+2*earlyN j+8000*(j.s.Q*highN j.s)

/-- The dates from the start of the window to the first end of a stretch which can be used. -/
def slackN (j : Stage (Assembly.receiver.design g) g.val) (r₀ : ℕ) : ℕ := tidyN j r₀+4000000000000*(j.s.Q*highN j.s)+fallN j+bodyN j

/-- The clean dates which the arm needs after the end of the stretch. -/
def reserveN (j : Stage (Assembly.receiver.design g) g.val) : ℕ := 2*earlyN j+10000000002000*(j.s.Q*highN j.s)

/-- A sender in order: the letter which bids at T is the letter of a capture at e, or the base was supported since the third dwell of the strip. -/
structure Sending (j : Stage (Assembly.receiver.design g) g.val) (o : ℤ) (a N e m : ℕ) : Prop where
  first : (captures j.r j.h o (date a e) ∧ fromRow j.r j.h o (date a e) ∉ j.U.L.latent ∧ e ≤ m+2*highN j.s) ∨ e ≤ 3*highN j.s
  sup : ∀ n, e ≤ n → n ≤ N → Doom.supportedAt j o (date a n)

/-- What is known of the base z at the start of the strip, so that a row there is over by the date M: two periods have passed, or the base
was bare, or its row was near the turn. -/
def groundAt (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (a M : ℕ) : Prop :=
  openN j+ripeN j+5000*(j.s.Q*highN j.s)+1 ≤ M ∨ (∀ i ≤ 3*highN j.s, bare j z (date a i)) ∨ ∃ B, Banking j z a B ∧ bankN j B ≤ M

/-- **The scene before a hit.** -/
theorem Dryzone.scene (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (LO : openLoose j) (K : 4096 ≤ j.s.plan.K)
    (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q) (init : j.startBirth) (G : guarded j.r j.h x A true)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀) (from₀ : A ≤ date a T) (to₀ : splitEnd j.s (date a N) ≤ A+2*j.s.next.high)
    {e : ℕ} (E : Sending j o a N e m) (up : m+2*highN j.s+lowN j.s.next ≤ i) (iN : i ≤ N)
    (ol : x-(j.s.next.B:ℤ) ≤ o) (ou : o ≤ x+(j.s.next.B:ℤ)) (off : |o-x| = (j.s.next.B:ℤ))
    (slack : T+slackN j r₀ ≤ i) (late : convN j+shortN j+ripeN j+fallN j+bodyN j+r₀+11000*(j.s.Q*highN j.s) ≤ i)
    (far : openN j+3000*(j.s.Q*highN j.s) ≤ T ∨
      ∀ z, x-2*(j.s.next.B:ℤ) ≤ z+j.s.B → z ≤ x+2*(j.s.next.B:ℤ) → ∀ t ≤ date a (3*highN j.s), bare j z t)
    (alt : ∀ z, |z-x| < (j.s.next.B:ℤ) → groundAt j z a (i-bodyN j-fallN j))
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t) :
    Wideland j x A lo a N T r₀ (i-bodyN j) N := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans D.fund K wide
  have rh : ripeN j+5000000000000000*(j.s.Q*highN j.s) ≤ highN j.s.next := (budget_sharp D.fund K R wide).2
  have ra := ratio j.s.next
  have bo : bodyN j = rivalN j+2*earlyN j+8000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have wu : warmup j = 50*highN j.s := rfl
  have sl : slackN j r₀ = tidyN j r₀+4000000000000*(j.s.Q*highN j.s)+fallN j+bodyN j := rfl
  have ti : tidyN j r₀ = r₀+convN j+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have sw : swiftN j = shortN j+ripeN j+highN j.s := rfl
  obtain ⟨M,hM⟩ : ∃ M, M = i-bodyN j-fallN j := ⟨_,rfl⟩
  exact {
    R4 := R4, R5 := R5, LO := LO, K := K, R := R, wide := wide, init := init, G := G, D := D, back := back
    from₀ := from₀, top := to₀, room := le_rfl, order := by omega, long := by omega
    alt := far
    empty := fun z h n n1 n2 => by
      have a' := abs_lt.mp h
      have a2 := abs_le.mp off.le
      refine D.calmed R4 R5 LO K (Assembly.receiver.room g) wide (period_size D.fund K).1 (by omega) back init G (M := M) (from₀.trans (date_le.mpr (by omega))) to₀
        (by omega) (e := e) ?_ E.sup (by rw [abs_lt]; constructor <;> linarith) (fun q => ?_) (by linarith) (by linarith) ol ou ?_ (by omega) ?_ (fun t t1 t2 => un z h t
          ((from₀.trans (date_le.mpr (by omega))).trans t1) t2) n (by omega) (by omega)
      · rcases E.first with ⟨c,w,q⟩|q
        · exact .inl ⟨c,w,by omega⟩
        · exact .inr (by omega)
      · rw [q] at off
        exact h.ne off
      · rcases E.first with ⟨_,_,q⟩|q <;> omega
      · rw [hM]; exact alt z h }

/-- The ends of a stretch in time: the sender bids up to the end of the strip. -/
theorem flags_of (D : Dryzone j x a N lo) {l : Bool} (from₀ : A ≤ date a T) (to₀ : splitEnd j.s (date a N) ≤ A+2*j.s.next.high)
    (l₀ : x-2*(j.s.next.B:ℤ) ≤ o) (u₀ : o ≤ x+2*(j.s.next.B:ℤ)) (Ti : T ≤ i) (iN : i+horizonN j ≤ N)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j o l t)
    (b : Stretch j o (date a m) (date a i) (j.s.Q/2)) (paid : date a m+(lead j.s:Time)*j.s.high ≤ date a i)
    (cap : captures j.r j.h o (date a (m+2*highN j.s))) (mi : m+2*highN j.s ≤ i) :
    ∀ t ∈ Set.Icc (date a m) (date a i), ∀ k < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o k) t →
      (j.cell (j.h (Nineteen.place j.s o k) t)).2.core.val.growing (!l) = true := by
  have cl : j.clearBand o lo (splitEnd j.s (date a N)) := D.band l₀ u₀
  have top : Doom.horizon j.s (date a i) ≤ date a N := by rw [horizon_date]; exact date_le.mpr iN
  have low : lo ≤ date a m := (le_self_add.trans D.start).trans (date_le.mpr (Nat.zero_le _))
  obtain ⟨v,_,_,_,_,flags⟩ := sender_record b paid (clearBand_mono cl low (top.trans (FinishSpan.end_later j.s _)))
    (date_le.mpr (by omega)) (date_le.mpr mi) cap (l := l) (fun t t1 t2 =>
    bids t ((from₀.trans (date_le.mpr Ti)).trans t1) (((t2.trans top).trans (FinishSpan.end_later j.s _)).trans to₀))
  exact fun t ht k kQ old => (flags t ht k kQ old).2

/-- **A sender which turns in time before the hit makes a base near the target stand.** -/
theorem Dryzone.born (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (LO : openLoose j) (K : 4096 ≤ j.s.plan.K)
    (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q) (init : j.startBirth) (G : guarded j.r j.h x A true)
    (Lw : Law j.s j.M) (cell : Lw.cell = j.cell)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀) (from₀ : A ≤ date a T) (to₀ : splitEnd j.s (date a N) ≤ A+2*j.s.next.high)
    {l : Bool} (ho : o = Ten.shift x l j.s.next.B) (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j o l t)
    {e : ℕ} (E : Sending j o a N e m) (b : Stretch j o (date a m) (date a i) (j.s.Q/2)) (paid : date a m+(lead j.s:Time)*j.s.high ≤ date a i)
    (up : m+2*highN j.s+lowN j.s.next ≤ i) (cap : captures j.r j.h o (date a (m+2*highN j.s))) (iN : i+reserveN j ≤ N)
    (slack : T+slackN j r₀ ≤ i) (late : convN j+shortN j+ripeN j+fallN j+bodyN j+r₀+11000*(j.s.Q*highN j.s) ≤ i)
    (far : openN j+3000*(j.s.Q*highN j.s) ≤ T ∨
      ∀ z, x-2*(j.s.next.B:ℤ) ≤ z+j.s.B → z ≤ x+2*(j.s.next.B:ℤ) → ∀ t ≤ date a (3*highN j.s), bare j z t)
    (alt : ∀ z, |z-x| < (j.s.next.B:ℤ) → groundAt j z a (i-bodyN j-fallN j)) :
    ∃ z, |z-x| < (j.s.next.B:ℤ) ∧ ∃ t, A ≤ t ∧ t ≤ A+2*j.s.next.high ∧ standing j.r j.h z t := by
  by_contra! un
  have B := wide_body j
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans D.fund K wide
  have bo : bodyN j = rivalN j+2*earlyN j+8000*(j.s.Q*highN j.s) := rfl
  have sl : slackN j r₀ = tidyN j r₀+4000000000000*(j.s.Q*highN j.s)+fallN j+bodyN j := rfl
  have re : reserveN j = 2*earlyN j+10000000002000*(j.s.Q*highN j.s) := rfl
  have hz : horizonN j = tailN j+highN j.s+2*(j.s.Q*highN j.s) := rfl
  have fl := flags_of (i := i) D from₀ to₀ (by rw [ho]; unfold Ten.shift; split <;> linarith [B.1]) (by rw [ho]; unfold Ten.shift; split <;> linarith [B.1])
    (by omega) (by omega) bids b paid cap (by omega)
  have S := D.scene R4 R5 LO K R wide init G back from₀ to₀ E up (by omega) (by rw [ho]; unfold Ten.shift; split <;> linarith [B.1])
    (by rw [ho]; unfold Ten.shift; split <;> linarith [B.1]) (by
      rw [ho]; unfold Ten.shift
      have p : (0:ℤ) < j.s.next.B := by linarith [B.1]
      split
      · rw [add_sub_cancel_left,abs_of_pos p]
      · rw [sub_sub_cancel_left,abs_neg,abs_of_pos p]) slack late far alt un
  cases l with
  | false =>
    have : o = x-(j.s.next.B:ℤ) := by rw [ho]; simp [Ten.shift]
    rw [this] at bids b fl
    exact S.left Lw cell bids b (by simpa using fl) (by omega) (by omega) up un
  | true =>
    have : o = x+(j.s.next.B:ℤ) := by rw [ho]; simp [Ten.shift]
    rw [this] at bids b fl
    exact S.right Lw cell bids b (by simpa using fl) (by omega) (by omega) up un

end
end Gacs.Paper.SteadyBirth
