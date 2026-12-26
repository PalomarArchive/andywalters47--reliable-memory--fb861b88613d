module

public import Cont.Beforehit
public import Cont.Soonrow

/-! **Which end of the sender's row can be used.** The sender bids from the date T on. Either one of its stretches ends at an index i from M on
and r dates before the end of the strip, or the row which stands at the end of the strip has begun before M plus a correction, and its end is less than r dates
before the end of the strip, or later. The first case is `Dryzone.born`. The second one is a row which meets the hit. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {A lo : Time} {a N T M r r₀ m₀ : ℕ}

theorem chain_or (C : Clean j z a N) (A : armSites j z a N) (clear : j.clearBand z lo (splitEnd j.s (date a N)))
    (l : lo+56000001*j.s.high ≤ date a 0) (sup : ∀ q, date a (m₀+2*highN j.s) ≤ q → q ≤ date a N → Doom.supportedAt j z q)
    (room : horizonN j ≤ r) (k : ℕ) :
    ∀ m, M ≤ m+2*highN j.s+k → m₀ ≤ m → highN j.s ≤ m → m+2*highN j.s ≤ N → (m = m₀ ∨ m+2*highN j.s ≤ M+tailN j) →
      Nineteen.settled j.r j.h z (date a (m+2*highN j.s)) → (captures j.r j.h z (date a (m+2*highN j.s)) ∨ m+ripeN j < M) →
      (∃ m' i, m ≤ m' ∧ M ≤ i ∧ i+r ≤ N ∧ m'+2*highN j.s+lowN j.s.next ≤ i ∧ captures j.r j.h z (date a (m'+2*highN j.s)) ∧
        Stretch j z (date a m') (date a i) (j.s.Q/2) ∧ date a m'+(lead j.s:Time)*j.s.high ≤ date a i) ∨
      ∃ m', m ≤ m' ∧ m'+2*highN j.s ≤ N ∧ (m' = m₀ ∨ m'+2*highN j.s ≤ M+tailN j) ∧ N < m'+ripeN j+r ∧
        Nineteen.settled j.r j.h z (date a (m'+2*highN j.s)) := by
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have H := highN_pos j
  induction k with
  | zero =>
    intro m mk mm m3 mN mM low old
    rcases Nat.lt_or_ge N (m+ripeN j+r) with short|long
    · exact .inr ⟨m,le_rfl,mN,mM,short,low⟩
    have C1 : Clean j z a (m+ripeN j) := by have := C.part (m := 0) (n := m+ripeN j) (by omega); rwa [Nat.add_zero] at this
    obtain ⟨i,iN,up,s,paid,_⟩ := low_outcome g C1 (fun b k kQ => site_trunc (A b k kQ) (by omega)) m3 low
      (clearBand_mono clear (l0.trans (lead_date g m3)) (splitEnd_mono j.s (date_le.mpr (by omega)))) le_rfl
    have mi : m+2*highN j.s ≤ i := date_le.mp (le_self_add.trans up)
    rw [← low_cast,← date_add] at up
    exact .inl ⟨m,i,le_rfl,by omega,by omega,date_le.mp up,old.resolve_right (by omega),s,paid⟩
  | succ k ih =>
    intro m mk mm m3 mN mM low old
    rcases Nat.lt_or_ge N (m+ripeN j+r) with short|long
    · exact .inr ⟨m,le_rfl,mN,mM,short,low⟩
    have C1 : Clean j z a (m+ripeN j) := by have := C.part (m := 0) (n := m+ripeN j) (by omega); rwa [Nat.add_zero] at this
    obtain ⟨i,iN,up,s,paid,out⟩ := low_outcome g C1 (fun b k kQ => site_trunc (A b k kQ) (by omega)) m3 low
      (clearBand_mono clear (l0.trans (lead_date g m3)) (splitEnd_mono j.s (date_le.mpr (by omega)))) le_rfl
    have mi : m+2*highN j.s ≤ i := date_le.mp (le_self_add.trans up)
    have up' := up
    rw [← low_cast,← date_add] at up'
    rcases Nat.lt_or_ge i M with early|late
    swap
    · exact .inl ⟨m,i,le_rfl,late,by omega,date_le.mp up',old.resolve_right (by omega),s,paid⟩
    have top : Doom.horizon j.s (date a i) ≤ date a N := by rw [horizon_date]; exact date_le.mpr (by omega)
    have band : j.clearBand z (date a m) (Doom.horizon j.s (date a i)) :=
      clearBand_mono clear (l0.trans (date_le.mpr (Nat.zero_le _))) (top.trans (FinishSpan.end_later j.s (date a N)))
    rcases out with gone|⟨v,v1,v2,cap,on⟩
    · exact (not_retired s paid band (fun q q1 q2 => sup q ((date_le.mpr (by omega)).trans q1) (q2.trans top)) gone).elim
    obtain ⟨r',hr⟩ := grid_candidate j.r j.h z j.gridline cap.1
    have cv : date a i < v := v1
    obtain ⟨m',rfl⟩ : ∃ m', r' = a+(m'+2*highN j.s) := by
      refine ⟨r'-a-2*highN j.s,?_⟩
      rw [hr] at cv
      unfold date at cv
      have : a+i < r' := by exact_mod_cast cv
      omega
    obtain rfl : v = date a (m'+2*highN j.s) := hr
    have m1 : i < m'+2*highN j.s := date_lt.mp cv
    rw [splitEnd_date] at v2
    have m2 := date_le.mp v2
    have hz : horizonN j = tailN j+highN j.s+2*(j.s.Q*highN j.s) := rfl
    have big : m+highN j.s ≤ m' := by
      have : date a (m+(lead j.s)*highN j.s) ≤ date a i := by
        rw [date_add]; push_cast; rw [high_cast]; exact paid
      have := date_le.mp this
      have e3 : (2822+1344*j.s.Q)*highN j.s = 2822*highN j.s+1344*(j.s.Q*highN j.s) := by ring
      unfold lead at this
      omega
    rcases ih m' (by omega) (by omega) (by omega) (by omega) (.inr (by omega)) cap.2.1 (.inl cap) with ⟨m'',i',q,rest⟩|⟨m'',q,rest⟩
    · exact .inl ⟨m'',i',by omega,rest⟩
    · exact .inr ⟨m'',by omega,rest⟩

/-- **The two cases.** -/
theorem Dryzone.which (D : Dryzone j x a N lo) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q)
    (from₀ : A ≤ date a T) (to₀ : splitEnd j.s (date a N) ≤ A+2*j.s.next.high) (TN : T ≤ N) (TM : T ≤ M) (room : horizonN j ≤ r)
    (l₀ : x-2*(j.s.next.B:ℤ) ≤ o) (u₀ : o ≤ x+2*(j.s.next.B:ℤ)) {l : Bool} (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j o l t)
    (far : openN j+3000*(j.s.Q*highN j.s) ≤ T) (soon : T+shortN j+300000*(j.s.Q*highN j.s) ≤ M) :
    (∃ e m i, Sending j o a N e m ∧ M ≤ i ∧ i+r ≤ N ∧ m+2*highN j.s+lowN j.s.next ≤ i ∧ captures j.r j.h o (date a (m+2*highN j.s)) ∧
      Stretch j o (date a m) (date a i) (j.s.Q/2) ∧ date a m+(lead j.s:Time)*j.s.high ≤ date a i) ∨
    ∃ e m, Sending j o a N e m ∧ highN j.s ≤ m ∧ m+2*highN j.s ≤ N ∧ m+2*highN j.s ≤ M+tailN j ∧ N < m+ripeN j+r ∧
      Nineteen.settled j.r j.h o (date a (m+2*highN j.s)) := by
  have B := wide_body j
  have H := highN_pos j
  have C := D.clean (z := o) (by linarith [B.1]) (by linarith [B.1])
  have Ar := D.arms (z := o) (by linarith [B.1]) (by linarith [B.1])
  have rim := D.rim (z := o) (by linarith [B.1]) (by linarith [B.1])
  have cl : j.clearBand o lo (splitEnd j.s (date a N)) := D.band l₀ u₀
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have l1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ D.start
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 57000000) h0)) lo
  have l' : lo+56000001*j.s.high ≤ date a 0 := by
    refine le_trans ?_ D.start
    gcongr
    norm_num
  have up (q : Time) (h : q ≤ date a N) : q ≤ A+2*j.s.next.high := (h.trans (FinishSpan.end_later j.s _)).trans to₀
  have bT := bids _ from₀ (up _ (date_le.mpr TN))
  obtain ⟨c,cT,cap,awake,sup,last⟩ := bid_letter bT
  have ol := open_least j
  have supN {s : ℕ} (h : ∀ q, date a s ≤ q → q ≤ date a T → Doom.supportedAt j o q) (q : Time) (q1 : date a s ≤ q) (q2 : q ≤ date a N) :
      Doom.supportedAt j o q := by
    rcases le_total q (date a T) with c|c
    · exact h q q1 c
    · exact (bids q (from₀.trans c) (up q q2)).supported
  obtain ⟨e,m₀,m3,mT,low,first,s1,s2,old⟩ : ∃ e m₀, highN j.s ≤ m₀ ∧ m₀+2*highN j.s ≤ T ∧ Nineteen.settled j.r j.h o (date a (m₀+2*highN j.s)) ∧
      ((captures j.r j.h o (date a e) ∧ fromRow j.r j.h o (date a e) ∉ j.U.L.latent ∧ e ≤ m₀+2*highN j.s) ∨ e ≤ 3*highN j.s) ∧
      (∀ q, date a e ≤ q → q ≤ date a T → Doom.supportedAt j o q) ∧
      (∀ q, date a (m₀+2*highN j.s) ≤ q → q ≤ date a T → Doom.supportedAt j o q) ∧
      (captures j.r j.h o (date a (m₀+2*highN j.s)) ∨ m₀+ripeN j < M) := by
    rcases le_or_gt (date a (3*highN j.s)) c with late|early
    · obtain ⟨r,hr⟩ := grid_candidate j.r j.h o j.gridline cap.1
      have : a+3*highN j.s ≤ r := by rw [hr] at late; unfold date at late; exact_mod_cast late
      obtain ⟨m,rfl⟩ : ∃ m, r = a+(m+2*highN j.s) := ⟨r-a-2*highN j.s,by omega⟩
      obtain rfl : c = date a (m+2*highN j.s) := hr
      exact ⟨m+2*highN j.s,m,by omega,date_le.mp cT,cap.2.1,.inl ⟨cap,awake,le_rfl⟩,sup,sup,.inl cap⟩
    · obtain ⟨m,m1,m2,low⟩ := early_row C Ar rim (clearBand_mono cl le_rfl (FinishSpan.end_later j.s _)) l' K R wide TN early sup last far
      obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk C.fund K R wide
      have st := short_time C.fund wide
      have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ (stages j.s).1
      exact ⟨3*highN j.s,m,m1,by omega,low,.inr le_rfl,fun q q1 q2 => sup q (early.le.trans q1) q2,
        fun q q1 q2 => sup q (early.le.trans ((date_le.mpr (by omega)).trans q1)) q2,.inr (by omega)⟩
  have make (m : ℕ) (h : m₀ ≤ m) : Sending j o a N e m :=
    ⟨first.imp (fun h => ⟨h.1,h.2.1,by omega⟩) id,fun n n1 n2 => supN s1 _ (date_le.mpr n1) (date_le.mpr n2)⟩
  rcases chain_or (M := M) C Ar cl l' (supN s2) room M m₀ (by omega) le_rfl m3 (by omega) (.inl rfl) low old with ⟨m,i,h1,h2,h3,h4,h5,h6,h7⟩|⟨m,h1,h2,h3,h4,h5⟩
  · exact .inl ⟨e,m,i,make m h1,h2,h3,h4,h5,h6,h7⟩
  · exact .inr ⟨e,m,make m h1,by omega,h2,by omega,h4,h5⟩

end
end Gacs.Paper.SteadyBirth
