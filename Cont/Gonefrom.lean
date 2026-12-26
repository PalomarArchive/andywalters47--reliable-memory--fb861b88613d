module

public import Cont.Latefall
public import Cont.Standshort

/-! **An untouched base is bare soon after the first date of the test**, whatever the ratio of the upper periods. The row at the start
of the strip is settled within `openN`. From then on each period ends in a capture with a present word, or in the order to retire. A
present word standing at the date M of the test would touch it; so some stretch ending by M has the order to retire, and `fallN`
dates later the body is bare. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

/-- Dates from the end of the last stretch to a bare body. -/
def fallN {p : Design} {d : ℝ} (j : Stage p d) : ℕ := endN j+3*highN j.s+Window.seekN j

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo c t : Time} {a N M : ℕ}

/-- A captured row with a present word stands to the end of a strip below its last ages. -/
theorem stands_strip (cap : captures j.r j.h z c) (on : j.U.L.present (fromRow j.r j.h z c)) (start : 3*j.s.high ≤ c)
    (clear : j.clearBand z lo t) (l : lo+56000001*j.s.high ≤ c) (ct : c ≤ t) (S : j.RimStrip z (Stage.Pending.seedAt j.s c) t (j.s.Q/2))
    (near : t ≤ c+2*j.s.next.high) (vis : Visible g j z t) : standing j.r j.h z t ∨ highRow j.r j.h z t := by
  have st : Stage.Pending.seedAt j.s c+2*j.s.high = c := seed_date start
  have before : Stage.Pending.seedAt j.s c ≤ c := le_self_add.trans st.le
  have link : linkedDates j.r j.h z c t := cohort.link (M := j.M) cap.1 j.ground.regular rfl rfl rfl j.ground.tests
    (fun b hb => (S.rows b ⟨before.trans hb.1,hb.2⟩).cohort)
    (fun b hb => reserve_of_clear clear (l.trans hb.1) hb.2)
  refine .inl (persists g cap on ct near link (fun w cw wt cap' => ?_) vis)
  obtain ⟨b,cb,bw,_,_,_,high⟩ := another_capture j.gridline cap cap' cw fun q h => link q ⟨h.1,h.2.trans wt⟩
  exact not_below g high (S.low b ⟨before.trans cb.le,bw.trans_le wt⟩)

/-- **The last stretch before M ends with the order to retire**, if nothing stands from M to one split span later. -/
theorem chain_ends (C : Clean j z a N) (A : armSites j z a N) (clear : j.clearBand z lo (splitEnd j.s (date a N)))
    (l : lo+56000001*j.s.high ≤ date a 0) (MN : M ≤ N) (rh : ripeN j ≤ highN j.s.next)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → ¬standing j.r j.h z t) (k : ℕ) :
    ∀ m, M ≤ m+2*highN j.s+k → highN j.s ≤ m → m+2*highN j.s ≤ M → Nineteen.settled j.r j.h z (date a (m+2*highN j.s)) →
      (m+ripeN j ≤ M ∨ captures j.r j.h z (date a (m+2*highN j.s)) ∧ j.U.L.present (fromRow j.r j.h z (date a (m+2*highN j.s)))) →
      ∃ m' i, m ≤ m' ∧ highN j.s ≤ m' ∧ i ≤ M ∧ Nineteen.settled j.r j.h z (date a (m'+2*highN j.s)) ∧
        Stretch j z (date a m') (date a i) (j.s.Q/2) ∧ date a m'+(lead j.s:Time)*j.s.high ≤ date a i ∧ Doom.agreed j z (date a i) := by
  have room := Assembly.receiver.room g
  have H := highN_pos j
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have endM := FinishSpan.end_later j.s (date a M)
  have monoM : splitEnd j.s (date a M) ≤ splitEnd j.s (date a N) := splitEnd_mono j.s (date_le.mpr MN)
  induction k with
  | zero =>
    intro m mk m3 mM low alt
    exfalso
    have e : m+2*highN j.s = M := by omega
    rcases alt with h|⟨cap,on⟩
    · unfold ripeN at h
      have : 3*highN j.s ≤ 2819*highN j.s := by omega
      omega
    · rw [e] at cap on
      exact un _ le_rfl endM (stands g cap on (vis _ le_rfl endM))
  | succ k ih =>
    intro m mk m3 mM low alt
    obtain ⟨c,hc⟩ : ∃ c, c = date a (m+2*highN j.s) := ⟨_,rfl⟩
    have start : 3*j.s.high ≤ c := by
      rw [← high_cast,hc]
      unfold date
      exact_mod_cast (by omega : 3*highN j.s ≤ a+(m+2*highN j.s))
    have e : Stage.Pending.seedAt j.s c = date a m := by
      have := seed_date start
      have e2 : c = date a m+2*j.s.high := by rw [hc,date_add]; push_cast; rw [high_cast]
      rw [e2] at this ⊢
      exact add_right_cancel this
    have cM : c ≤ date a M := by rw [hc]; exact date_le.mpr mM
    have lead : lo ≤ leadIn j.s c := by rw [hc]; exact l0.trans (lead_date g m3)
    have clearM : j.clearBand z (leadIn j.s c) (date a M) := clearBand_mono clear lead (endM.trans monoM)
    rw [← hc] at low alt
    -- the stretch ends by M, or a present word stands at M
    have ends : Ripens j z c (date a M) := by
      by_contra no
      rcases alt with h|⟨cap,on⟩
      · have C1 : Clean j z a M := by have := C.part (m := 0) (n := M) (by omega); rwa [Nat.add_zero] at this
        exact no (ripens_low C1 (fun b k kQ => site_trunc (A b k kQ) MN) start low e clearM h)
      · have before : Stage.Pending.seedAt j.s c ≤ c := le_self_add.trans (seed_date start).le
        have S : j.RimStrip z (Stage.Pending.seedAt j.s c) (date a M) (j.s.Q/2) := by
          have big := room_of_width j.s room
          have st := seed_date start
          have rim := rim_of_clear start low (before.trans cM) clearM
          have width := (stages j.s).1
          refine ⟨Gap15.affordable big,⟨by omega,by omega⟩,rim.1,rim.2,
            fun v hit early => (low v (early.le.trans st.le) (st.ge.trans (add_le_add_left hit.1 _))).1,fun v hv => ?_⟩
          by_contra b
          exact no ⟨v,⟨hv.1,hv.2.le⟩,b⟩
        have near : date a M ≤ c+2*j.s.next.high := by
          by_contra far
          have h : m+ripeN j ≤ M := by
            by_contra! q
            apply far
            have : date a M ≤ date a (m+ripeN j) := date_le.mpr q.le
            refine this.trans ?_
            rw [hc,← high_cast j.s.next]
            have : date a (m+ripeN j) ≤ date a (m+2*highN j.s+2*highN j.s.next) := date_le.mpr (by omega)
            refine this.trans (le_of_eq ?_)
            rw [date_add]
            push_cast
            ring
          have C1 : Clean j z a M := by have := C.part (m := 0) (n := M) (by omega); rwa [Nat.add_zero] at this
          exact no (ripens_low C1 (fun b k kQ => site_trunc (A b k kQ) MN) start low e clearM h)
        have lc : lo+56000001*j.s.high ≤ c := by rw [hc]; exact l.trans (date_le.mpr (by omega))
        rcases stands_strip g cap on start (clearBand_mono clear le_rfl (endM.trans monoM)) lc cM S near (vis _ le_rfl endM) with st|hr
        · exact un _ le_rfl endM st
        · exact no ⟨date a M,⟨before.trans cM,le_rfl⟩,not_below g hr⟩
    obtain ⟨hi,s,chi,paid,hit,up⟩ := stretch_clear (j := j) room start low clearM ends
    rw [e] at s paid
    obtain ⟨n,hn⟩ := stretch_date s
    obtain ⟨i,rfl⟩ : ∃ i, n = a+i := by
      refine ⟨n-a,?_⟩
      have after := chi
      rw [hc,hn] at after
      unfold date at after
      have : a+(m+2*highN j.s) ≤ n := by exact_mod_cast after
      omega
    obtain rfl : hi = date a i := hn
    have iM : i ≤ M := date_le.mp hit
    rcases retire_or_keep j s with gone|kept
    · exact ⟨m,i,le_rfl,m3,iM,hc ▸ low,s,paid,gone⟩
    have band : j.clearBand z (date a m) (splitEnd j.s (date a i)) :=
      clearBand_mono clear (l0.trans (date_le.mpr (Nat.zero_le _))) ((splitEnd_mono j.s hit).trans monoM)
    obtain ⟨v,v1,v2,cap⟩ := postCut s room paid band kept
    have band' : j.clearBand z (date a m) v := clearBand_mono band le_rfl v2
    have clip : Caller.Clip j z (date a m) (date a i) v (j.s.Q/2) :=
      ⟨room,s.strip,paid,s.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd s band'⟩
    have on := speaks j s clip cap
    rcases lt_or_ge (date a M) v with late|soon
    · have vM := v2.trans (splitEnd_mono j.s hit)
      exact (un v late.le vM (stands g cap on (vis v late.le vM))).elim
    obtain ⟨n',hn'⟩ := grid_candidate j.r j.h z j.gridline cap.1
    have cv := chi.trans_lt v1
    obtain ⟨m',rfl⟩ : ∃ m', n' = a+(m'+2*highN j.s) := by
      refine ⟨n'-a-2*highN j.s,?_⟩
      rw [hc,hn'] at cv
      unfold date at cv
      have : a+(m+2*highN j.s) < n' := by exact_mod_cast cv
      omega
    obtain rfl : v = date a (m'+2*highN j.s) := hn'
    have mm : m+2*highN j.s < m'+2*highN j.s := by rw [hc] at cv; exact date_lt.mp cv
    obtain ⟨m₂,i₂,x,y⟩ := ih m' (by omega) (by omega) (date_le.mp soon) cap.2.1 (.inr ⟨cap,on⟩)
    exact ⟨m₂,i₂,by omega,y⟩

/-- **A row with the order to retire is gone `fallN` dates after its stretch**, if no conversion follows the stretch. -/
theorem Clean.gone_after {m' i : ℕ} (C : Clean j z a N) (A : armSites j z a N) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (no : ∀ h, i < h → h ≤ N → ¬hot j z a h) (m3' : highN j.s ≤ m') (iM : i ≤ M)
    (low' : Nineteen.settled j.r j.h z (date a (m'+2*highN j.s)))
    (s : Stretch j z (date a m') (date a i) (j.s.Q/2)) (paid : date a m'+(lead j.s:Time)*j.s.high ≤ date a i) (gone : Doom.agreed j z (date a i)) :
    ∀ n, M+fallN j ≤ n → n+warmup j ≤ N → bare j z (date a n) := by
  intro n n1 n2
  have H := highN_pos j
  have two := (stages j.s).1
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have start : 3*j.s.high ≤ date a (m'+2*highN j.s) := by
    rw [← high_cast]
    unfold date
    exact_mod_cast (by omega : 3*highN j.s ≤ a+(m'+2*highN j.s))
  have e : Stage.Pending.seedAt j.s (date a (m'+2*highN j.s)) = date a m' := by
    have := seed_date start
    have e2 : date a (m'+2*highN j.s) = date a m'+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
    rw [e2] at this ⊢
    exact add_right_cancel this
  have far : m'+2822*highN j.s ≤ i := by
    have : date a (m'+(2822+1344*j.s.Q)*highN j.s) ≤ date a i := by
      rw [date_add]
      push_cast
      rw [high_cast]
      have := paid
      unfold lead at this
      push_cast at this
      exact this
    have := date_le.mp this
    have e3 : (2822+1344*j.s.Q)*highN j.s = 2822*highN j.s+1344*(j.s.Q*highN j.s) := by ring
    omega
  obtain ⟨q,hq⟩ : ∃ q, i = m'+highN j.s+(q+1) := ⟨i-m'-highN j.s-1,by omega⟩
  unfold fallN at n1
  obtain ⟨T,hT⟩ : ∃ T, i+T+(highN j.s+Window.seekN j) = n := ⟨n-i-(highN j.s+Window.seekN j),by omega⟩
  have sN : stripN j 0 = highN j.s+warmup j+Window.seekN j := by unfold stripN; omega
  have eT : date (a+m'+highN j.s) (q+1+T) = date a (i+T) := by
    rw [Nat.add_assoc a,SteadyBirth.date_shift]
    congr 1
    omega
  have le' : date a (i+T) ≤ date a N := date_le.mpr (by omega)
  have rim := rim_of_clear start low' (T := date a N) (by rw [e]; exact date_le.mpr (by omega))
    (clearBand_mono clear (l0.trans (lead_date g m3')) (FinishSpan.end_later j.s (date a N)))
  rw [e] at rim
  have CP : Clean j z (a+m') (highN j.s+(q+1+T+stripN j 0)) := C.part (by omega)
  have A' : armSites j z (a+m'+highN j.s) (q+1+T) := by
    have := A.shift (r := m'+highN j.s) (by omega)
    rw [← Nat.add_assoc a] at this
    exact fun b k kQ => site_trunc (this b k kQ) (by omega)
  rcases stretch_leaves CP wide big A' s paid gone (by rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega))
    (by rw [Nat.add_assoc a,SteadyBirth.date_shift,hq]) (by rw [eT]; exact fun x r v l h => rim.1 x r v l (h.trans le'))
    (by rw [eT]; exact fun k kQ w hw => rim.2 k kQ w ⟨hw.1,hw.2.trans le'⟩) (by omega) (by omega) with br|⟨h,h1,h2,on⟩
  · rw [Nat.add_assoc a,SteadyBirth.date_shift,show m'+highN j.s+(q+1+T+(highN j.s+Window.seekN j)) = n by omega] at br
    exact br
  · refine (no (m'+h) (by omega) (by omega) ?_).elim
    unfold hot at on ⊢
    rwa [SteadyBirth.date_shift] at on

/-- **An untouched base is bare from `fallN` dates after M on.** -/
theorem Clean.gone_from (C : Clean j z a N) (A : armSites j z a N) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next) (no : ∀ h ≤ N, ¬hot j z a h) (long : openN j+ripeN j ≤ M) (MN : M ≤ N)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → ¬standing j.r j.h z t) :
    ∀ n, M+fallN j ≤ n → n+warmup j ≤ N → bare j z (date a n) := by
  intro n n1 n2
  have H := highN_pos j
  have two := (stages j.s).1
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have dry : j.rimClear z lo (date a N) := j.outer_rim (clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N)))
  have rp : 2819*highN j.s ≤ ripeN j := by unfold ripeN; omega
  rcases C.opening A dry H1 wide (by omega) no with br|⟨m,m3,mo,low⟩
  · exact br n (by omega) (by omega)
  obtain ⟨m',i,_,m3',iM,low',s,paid,gone⟩ := chain_ends g C A clear l MN rh vis un M m (by omega) m3 (by omega) low (.inl (by omega))
  exact C.gone_after g A wide big clear l (fun h _ => no h) m3' iM low' s paid gone n n1 n2

end
end Gacs.Paper.SteadyBirth
