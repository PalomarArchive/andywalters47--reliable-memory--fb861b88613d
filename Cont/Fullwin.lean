module

public import Cont.Bulk

/-! **The parts of a window of five periods.** The sender bids for five periods from the date s on, and the tests around the target pass for three.
A calm stretch of ground lets the target be born (`Fullwin.gap`), and before each hit the bases near the target are bare, or near their turn
(`Fullwin.state`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {l : Bool} {s u v a q T M N : ℕ} {lo : Time}

/-- The hypotheses of the field with a window of five periods, and no birth. -/
structure Fullwin (j : Stage (Assembly.receiver.design g) g.val) (x o : ℤ) (l : Bool) (s : ℕ) : Prop where
  fund : funded j.s
  R4 : ordered j
  R5 : lateSafe j
  LO : openLoose j
  K : 4096 ≤ j.s.plan.K
  R : 10000000000000000 ≤ j.s.plan.R
  room : Lift21.wideEnough ≤ j.s.plan.R
  wide : 160000000000000000 ≤ j.s.Q
  init : j.startBirth
  law : ∃ Lw : Law j.s j.M, Lw.cell = j.cell
  ho : o = Ten.shift x l j.s.next.B
  bids : ∀ t : Time, (s:Time) ≤ t → t ≤ ((s+5*highN j.s.next-1:ℕ):Time) → bidsAt j o l t
  un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t : Time, (s:Time) ≤ t → t ≤ ((s+5*highN j.s.next-1:ℕ):Time) → ¬standing j.r j.h z t
  G : ∀ y, |y-x| ≤ 2*(j.s.next.B:ℤ) → ∀ b : Time, (s:Time) ≤ b → b ≤ ((s+3*highN j.s.next-1:ℕ):Time) → guarded j.r j.h y b true

namespace Fullwin
variable (O : Fullwin j x o l s)
include O

omit O in
theorem next_pos (j : Stage (Assembly.receiver.design g) g.val) : 0 < highN j.s.next := by
  have := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  rw [← high_cast] at this
  exact_mod_cast this

theorem place : |o-x| = (j.s.next.B:ℤ) := by
  have B := wide_body j
  have p : (0:ℤ) < j.s.next.B := by linarith [B.1]
  rw [O.ho]
  unfold Ten.shift
  split
  · rw [add_sub_cancel_left,abs_of_pos p]
  · rw [sub_sub_cancel_left,abs_neg,abs_of_pos p]

omit O in
/-- The date of the tests for a strip. -/
theorem anchor (j : Stage (Assembly.receiver.design g) g.val) (r : ℕ) (sr : s ≤ r) : ∃ A : ℕ, s ≤ A ∧ A ≤ r ∧ A ≤ s+3*highN j.s.next-1 ∧ (A = r ∨ A+2*highN j.s.next = s+5*highN j.s.next-1) := by
  have := next_pos j
  rcases Nat.lt_or_ge r (s+3*highN j.s.next) with h|h
  · exact ⟨r,sr,le_rfl,by omega,.inl rfl⟩
  · exact ⟨s+3*highN j.s.next-1,by omega,by omega,le_rfl,.inr (by omega)⟩

omit O in
theorem upto (j : Stage (Assembly.receiver.design g) g.val) {A : ℕ} (h : A ≤ s+3*highN j.s.next-1) : (A:Time)+2*j.s.next.high ≤ ((s+5*highN j.s.next-1:ℕ):Time) := by
  have := next_pos j
  rw [← high_cast j.s.next]
  exact_mod_cast (show A+2*highN j.s.next ≤ s+5*highN j.s.next-1 by omega)

theorem tests : tests2 j x (s:Time) := fun y n b b1 b2 => O.G y n b b1 (b2.trans (by
  have := next_pos j
  rw [← high_cast j.s.next]
  exact_mod_cast (show s+2*highN j.s.next ≤ s+3*highN j.s.next-1 by omega)))

/-- **The letter of the sender at the date T.** -/
theorem sender (sT : s ≤ a+T) (aN : a+N ≤ s+5*highN j.s.next-1) (TN : T ≤ N) :
    ∃ e, ((captures j.r j.h o (date a e) ∧ fromRow j.r j.h o (date a e) ∉ j.U.L.latent ∧ e ≤ T) ∨ e ≤ 3*highN j.s) ∧
      ∀ n, e ≤ n → n ≤ N → Doom.supportedAt j o (date a n) := by
  have H := highN_pos j
  have H' := next_pos j
  have bid {n : ℕ} (h1 : T ≤ n) (h2 : n ≤ N) : bidsAt j o l (date a n) := O.bids _ (by unfold date; exact_mod_cast (by omega : s ≤ a+n)) (by
    unfold date; exact_mod_cast (by omega : a+n ≤ s+5*highN j.s.next-1))
  obtain ⟨c,cT,cap,awake,sup,_⟩ := bid_letter (bid le_rfl TN)
  have supN {e : ℕ} (h : c ≤ date a e) (n : ℕ) (n1 : e ≤ n) (n2 : n ≤ N) : Doom.supportedAt j o (date a n) := by
    rcases le_total n T with q|q
    · exact sup _ (h.trans (date_le.mpr n1)) (date_le.mpr q)
    · exact (bid q n2).supported
  rcases le_or_gt (date a (3*highN j.s)) c with late|early
  · obtain ⟨r,hr⟩ := grid_candidate j.r j.h o j.gridline cap.1
    have : a+3*highN j.s ≤ r := by rw [hr] at late; unfold date at late; exact_mod_cast late
    obtain ⟨m,rfl⟩ : ∃ m, r = a+m := ⟨r-a,by omega⟩
    obtain rfl : c = date a m := hr
    exact ⟨m,.inl ⟨cap,awake,date_le.mp cT⟩,supN le_rfl⟩
  · exact ⟨3*highN j.s,.inr le_rfl,supN early.le⟩

/-- **A calm stretch of ground lets the target be born.** -/
theorem gap (D : Dryzone j x a N lo) (sT : s ≤ a+T) (far : openN j+3000*(j.s.Q*highN j.s) ≤ T)
    (alt : ∀ z, |z-x| < (j.s.next.B:ℤ) → groundAt j z a (M-bodyN j-fallN j))
    (slack : T+slackN j (backN j) ≤ M) (late : convN j+shortN j+ripeN j+fallN j+bodyN j+backN j+11000*(j.s.Q*highN j.s) ≤ M)
    (hN : N = M+tailN j+ripeN j+reserveN j) (len : N+tailN j ≤ T+2*highN j.s.next) (last : a+N+tailN j ≤ s+5*highN j.s.next-1) : False := by
  have B := wide_body j
  have pl := O.place
  have H' := next_pos j
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans O.fund O.K O.wide
  have re : reserveN j = 2*earlyN j+10000000002000*(j.s.Q*highN j.s) := rfl
  have hz : horizonN j = tailN j+highN j.s+2*(j.s.Q*highN j.s) := rfl
  obtain ⟨A,A1,A2,A3,A4⟩ := anchor (s := s) j (a+T) sT
  have nx := high_cast j.s.next
  have from₀ : (A:Time) ≤ date a T := by unfold date; exact_mod_cast A2
  have to₀ : splitEnd j.s (date a N) ≤ (A:Time)+2*j.s.next.high := by
    rw [tail_date,← nx]
    unfold date
    exact_mod_cast (by omega : a+(N+tailN j) ≤ A+2*highN j.s.next)
  have bids : ∀ t, (A:Time) ≤ t → t ≤ (A:Time)+2*j.s.next.high → bidsAt j o l t := fun t t1 t2 =>
    O.bids t ((by exact_mod_cast A1 : (s:Time) ≤ A).trans t1) (t2.trans (upto j A3))
  have G : guarded j.r j.h x A true := O.G x (by simp) _ (by exact_mod_cast A1) (by exact_mod_cast A3)
  have ol := (abs_le.mp pl.le).1
  have ou := (abs_le.mp pl.le).2
  have TM : T ≤ M := by omega
  have sl : slackN j (backN j) = backN j+convN j+shortN j+3000*(j.s.Q*highN j.s)+4000000000000*(j.s.Q*highN j.s)+fallN j+bodyN j := rfl
  rcases D.which O.K O.R O.wide from₀ to₀ (by omega) TM (r := reserveN j) (by omega) (by linarith [B.1]) (by linarith [B.1]) bids far (by omega) with
    ⟨e,m,i,E,h1,h2,h3,hc,h4,h5⟩|⟨e,m,E,h1,h2,h3,h4,_⟩
  · obtain ⟨Lw,cell⟩ := O.law
    obtain ⟨z,near,t,t1,t2,st⟩ := D.born O.R4 O.R5 O.LO O.K O.R O.wide O.init G Lw cell (back_size j O.wide (le_self_add.trans D.start)) from₀ to₀ O.ho bids E
      h4 h5 h3 hc h2 (by omega) (by omega) (.inl far) (fun z near => by
        rcases alt z near with h|h|⟨B,b,h⟩
        · exact .inl (by omega)
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨B,b,by omega⟩))
    exact O.un z near t ((by exact_mod_cast A1 : (s:Time) ≤ A).trans t1) (t2.trans (upto j A3)) st
  · omega

/-- What the bases near the target look like shortly before the date q. -/
def known (_ : Fullwin j x o l s) (u q B : ℕ) : Prop :=
  ∃ n, u+12*highN j.s ≤ n ∧ 8*highN j.s ≤ n ∧ n+30*highN j.s ≤ q ∧ q ≤ n+tailN j+1000*(j.s.Q*highN j.s) ∧
    ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ k, claim j z k (date 0 n) → rowAge j z 0 k n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z 0 k n+B

/-- **Before a hit.** -/
theorem state (C : calmOn j x u q) (ua : u+57000003*highN j.s ≤ a) (sT : s ≤ a+T) (TM : T+10000*(j.s.Q*highN j.s) ≤ M)
    (late : backN j+convN j+swiftN j+10000*(j.s.Q*highN j.s) ≤ M) (qE : a+M+fallN j+tailN j+1000*(j.s.Q*highN j.s) ≤ q)
    (len : q ≤ a+M+2*highN j.s.next) (last : q ≤ s+5*highN j.s.next-1)
    (alt : ∀ z, |z-x| < (j.s.next.B:ℤ) → groundAt j z a M) :
    O.known u q (bandB j) ∧ (T+swiftN j+10000*(j.s.Q*highN j.s) ≤ M+lowN j.s.next → O.known u q 0) := by
  have B := wide_body j
  have pl := O.place
  have H' := next_pos j
  have wu : warmup j = 50*highN j.s := rfl
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  obtain ⟨N,hN⟩ : ∃ N, N = q-a-tailN j-3*highN j.s-1 := ⟨_,rfl⟩
  obtain ⟨n,hn⟩ : ∃ n, n = N-warmup j-600*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have nx := high_cast j.s.next
  have D : Dryzone j x a N (((u+3*highN j.s:ℕ):Time)) := C.zone O.fund (by omega) (fun t ht => by
      push_cast at ht
      rw [high_cast] at ht
      exact (lt_of_add_lt_add_right ht).le) (by
      rw [← high_cast]; unfold date; exact_mod_cast (by omega : u+3*highN j.s+57000000*highN j.s ≤ a+0)) (by omega)
  obtain ⟨A,A1,A2,A3,A4⟩ := anchor (s := s) j (a+M) (by omega)
  have from₀ : (A:Time) ≤ date a M := by unfold date; exact_mod_cast A2
  have to₀ : splitEnd j.s (date a N) ≤ (A:Time)+2*j.s.next.high := by
    rw [tail_date,← nx]
    unfold date
    exact_mod_cast (by omega : a+(N+tailN j) ≤ A+2*highN j.s.next)
  have G : guarded j.r j.h x A true := O.G x (by simp) _ (by exact_mod_cast A1) (by exact_mod_cast A3)
  have sA : (s:Time) ≤ A := by exact_mod_cast A1
  obtain ⟨e,first,sup⟩ := O.sender sT (N := N) (by omega) (by omega)
  have eM : e+10000*(j.s.Q*highN j.s) ≤ M := by rcases first with ⟨_,_,h⟩|h <;> omega
  have back := back_size (a := a) j O.wide (le_self_add.trans D.start)
  have mk (B' : ℕ) (h : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ k, claim j z k (date a n) → rowAge j z a k n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a k n+B') :
      O.known u q B' := by
    refine ⟨a+n,by omega,by omega,by omega,by omega,fun z near k c => ?_⟩
    have ed : date 0 (a+n) = date a n := by unfold date; rw [Nat.zero_add]
    have ee : rowAge j z 0 k (a+n) = rowAge j z a k n := by unfold rowAge; rw [ed]
    rw [ed] at c
    rw [ee]
    exact h z near k c
  have geo {z : ℤ} (near : |z-x| < (j.s.next.B:ℤ)) : |o-z| < 2*(j.s.next.B:ℤ) ∧ o ≠ z := by
    constructor
    · have := abs_sub_le o x z
      rw [abs_sub_comm x z] at this
      linarith
    · rintro rfl
      exact absurd pl near.ne
  have ol := (abs_le.mp pl.le).1
  have ou := (abs_le.mp pl.le).2
  refine ⟨mk _ fun z near k c => ?_,fun soon => mk _ fun z near k c => ?_⟩
  · have nz := abs_lt.mp near
    exact D.banded g O.R4 O.R5 O.LO O.K O.R O.wide (by omega) back (by omega)
      (fun t t1 t2 => visible O.init G (by linarith [B.1]) (by linarith [B.1]) (from₀.trans t1) (t2.trans to₀))
      (fun t t1 t2 => O.un z near t (sA.trans (from₀.trans t1)) ((t2.trans to₀).trans (upto j A3)))
      (first.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => by omega)) sup (geo near).1 (geo near).2 (by linarith) (by linarith) (by linarith) (by linarith)
      eM late (alt z near) n (by omega) (by omega) k c
  · have nz := abs_lt.mp near
    exact (D.calmed O.R4 O.R5 O.LO O.K O.room O.wide (period_size O.fund O.K).1 (by omega) back O.init G from₀ to₀ (by omega)
      (first.imp (fun h => ⟨h.1,h.2.1,by omega⟩) (fun h => by omega)) sup (geo near).1 (geo near).2 (by linarith) (by linarith) (by linarith) (by linarith)
      eM late (alt z near) (fun t t1 t2 => O.un z near t (sA.trans (from₀.trans t1)) (t2.trans (upto j A3))) n (by omega) (by omega) k c).elim

/-- **After a hit.** -/
theorem banks (c1 : calmOn j x u q) (c2 : calmOn j x (q+16*highN j.s) v) (qv : q+mendsN j+100*highN j.s+j.s.Q*highN j.s < v)
    (s1 : s < q+2*highN j.s.next) (s2 : q+16*highN j.s ≤ s+5*highN j.s.next) {B : ℕ} (old : 4*(B+24000000030000*j.s.Q) ≤ j.s.U) (k : O.known u q B) :
    ∀ z, |z-x| < (j.s.next.B:ℤ) → Banking j z (q+mendsN j) (B+24000000000000*j.s.Q) := fun z near => by
  obtain ⟨n,n1,n2,n3,n4,st⟩ := k
  have nx := high_cast j.s.next
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := spans O.fund O.K O.wide
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk O.fund O.K O.R O.wide
  exact ⟨O.R,by omega,crossed O.tests O.K O.R O.wide O.fund near.le c1 c2 (by rw [← nx]; exact_mod_cast s1) (by rw [← nx]; exact_mod_cast s2)
    (by rw [← nx,← high_cast]; exact_mod_cast (by omega : 16*highN j.s < 5*highN j.s.next)) qv n1 n2 n3 n4 (by omega) (st z near)⟩

end Fullwin
end
end Gacs.Paper.SteadyBirth
