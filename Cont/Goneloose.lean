module

public import Cont.Goneconv
public import Cont.Openout
public import Cont.Shortopen
public import Cont.Tintage

/-! **A row with a loose start leaves in time.** A row which is whole at the date m with a middle age up to `turnN` goes through one
stretch. Then it retires, or it is captured with a present word. So an untouched base is bare soon after M, if m + ripeN ≤ M.
After a last conversion with young claims around it such a start is found within `shortN`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.Stage.Doom Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- A middle age up to `turnN` is a possible start of a stretch. For the present `openingAge` (at most Q) this is false; for the
looser one it holds. -/
def openLoose {p : Design} {d : ℝ} (j : Stage p d) : Prop :=
  ∀ z c, (stateRow j.r j.h z c (j.s.Q/2)).age.val ≤ turnN j → openingAge j.r j.h z c

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo c t : Time} {a N M m : ℕ}

/-- `gone_after` for a stretch with a loose start, if no conversion follows the stretch. -/
theorem Clean.gone_open {m' i : ℕ} (C : Clean j z a N) (A : armSites j z a N) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (no : ∀ h, i < h → h ≤ N → ¬hot j z a h) (m3' : highN j.s ≤ m') (iM : i ≤ M)
    (mem : ∀ t, t ≤ date a (m'+2*highN j.s) → date a (m'+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t)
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
  have rim := rim_of_members start mem (T := date a N) (by rw [e]; exact date_le.mpr (by omega))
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

/-- **A whole row with a loose start leaves**, if it is ripe by M and no conversion follows. -/
theorem Clean.gone_loose (C : Clean j z a N) (A : armSites j z a N) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (LO : openLoose j) (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next) (no : ∀ h, m ≤ h → h ≤ N → ¬hot j z a h) (m3 : highN j.s ≤ m) (mM : m+ripeN j ≤ M) (MN : M ≤ N)
    (wh : ∀ i, m ≤ i → i ≤ m+2*highN j.s → whole j z a i ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i+1 < j.s.U) (age : rowAge j z a (center j.s) m ≤ turnN j)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → ¬standing j.r j.h z t) :
    ∀ n, M+fallN j ≤ n → n+warmup j ≤ N → bare j z (date a n) := by
  have H := highN_pos j
  have two := (stages j.s).1
  have rp : 2819*highN j.s ≤ ripeN j := by unfold ripeN; omega
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have mem : ∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t := fun t t1 t2 => by
    have t0 : date a m ≤ t := by
      rw [date_add,Nat.cast_mul,high_cast] at t2
      push_cast at t2
      exact le_of_add_le_add_right t2
    obtain ⟨i,i0,i1,_,e⟩ := grid_of (j := j) t0 t1
    have c := (wh i i0 i1).1.cohort
    have f : members j.r j.h z (date a i) := ⟨c.1,⟨c.1.1,fun q l => by
      have l' : q+1 < j.s.Q := l
      exact common_of (c.1.1.2 q l) ((wh i i0 i1).2 q (by omega) (by omega)) ((wh i i0 i1).2 ((q+1:ℕ):ℤ) (by omega) (by omega))⟩,c.2⟩
    have key : ∀ x, j.h x t = j.h x (date a i) := e
    have row : stateRow j.r j.h z t = stateRow j.r j.h z (date a i) := funext fun k => congrArg j.r.state (key _)
    unfold Nineteen.members at f ⊢
    rw [row]
    exact ⟨f.1,f.2.1,fun k l => by rw [key]; exact f.2.2 k l⟩
  have C1 : Clean j z a (m+ripeN j) := by have := C.part (m := 0) (n := m+ripeN j) (by omega); rwa [Nat.add_zero] at this
  have clear1 : j.clearBand z (leadIn j.s (date a (m+2*highN j.s))) (splitEnd j.s (date a (m+ripeN j))) :=
    clearBand_mono clear (l0.trans (lead_date g m3)) (splitEnd_mono j.s (date_le.mpr (by omega)))
  obtain ⟨i,iN,up,s,paid,h⟩ := open_outcome g C1 (fun b k kQ => site_trunc (A b k kQ) (by omega)) m3 mem (LO _ _ age) clear1 le_rfl
  have mi : m ≤ i := by
    have : date a m ≤ date a i := le_self_add.trans paid
    exact date_le.mp this
  rcases h with gone|⟨v,v1,v2,cap,on⟩
  · exact C.gone_open g A wide big clear l (fun h x => no h (by omega)) m3 (by omega) mem s paid gone
  have vM := v2.trans (splitEnd_mono j.s (date_le.mpr (by omega : i ≤ M)))
  rcases le_or_gt (date a M) v with late|soon
  · exact (un v late vM (stands g cap on (vis v late vM))).elim
  obtain ⟨n',hn'⟩ := grid_candidate j.r j.h z j.gridline cap.1
  have cv : date a (m+2*highN j.s) < v := (le_self_add.trans up).trans_lt v1
  obtain ⟨m',rfl⟩ : ∃ m', n' = a+(m'+2*highN j.s) := by
    refine ⟨n'-a-2*highN j.s,?_⟩
    rw [hn'] at cv
    unfold date at cv
    have : a+(m+2*highN j.s) < n' := by exact_mod_cast cv
    omega
  obtain rfl : v = date a (m'+2*highN j.s) := hn'
  have mm : m+2*highN j.s < m'+2*highN j.s := date_lt.mp cv
  obtain ⟨m₂,i₂,x,m3₂,iM,low',s',paid',gone⟩ := chain_ends g C A clear l MN rh vis un M m' (by omega) (by omega) (date_le.mp soon.le)
    cap.2.1 (.inr ⟨cap,on⟩)
  have mi₂ : m₂ ≤ i₂ := by
    have : date a m₂ ≤ date a i₂ := le_self_add.trans paid'
    exact date_le.mp this
  exact C.gone_after g A wide big clear l (fun h x => no h (by omega)) m3₂ iM low' s' paid' gone

/-- The time from a conversion to the end of the period of its row. -/
def swiftN {p : Design} {d : ℝ} (j : Stage p d) : ℕ := shortN j+ripeN j+highN j.s

/-- **After a last conversion among young claims an untouched base is bare from `fallN` dates after M on**, if the period of the
new row is over by M. -/
theorem Clean.gone_short (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (big : 200000000000000*j.s.Q ≤ j.s.U) (LO : openLoose j)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (rh : ripeN j ≤ highN j.s.next) (no : ∀ h ≤ N, ¬hot j z a h) (long : swiftN j ≤ M) (MN : M ≤ N)
    (start : ∀ k, claim j z k (date a (2*highN j.s)) → nearly j.s.U (33000000000000*j.s.Q) (rowAge j z a k (2*highN j.s)) 0)
    (vis : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → Visible g j z t)
    (un : ∀ t, date a M ≤ t → t ≤ splitEnd j.s (date a M) → ¬standing j.r j.h z t) :
    ∀ n, M+fallN j ≤ n → n+warmup j ≤ N → bare j z (date a n) := by
  intro n n1 n2
  have H := highN_pos j
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have dry : j.rimClear z lo (date a N) := j.outer_rim (clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N)))
  have rp : 2819*highN j.s ≤ ripeN j := by unfold ripeN; omega
  unfold swiftN at long
  rcases C.opening_short A dry H1 K wide (by omega) no start with br|⟨m,m3,mo,low⟩|⟨m,m3,mo,wh,age⟩
  · exact br n (by omega) (by omega)
  · obtain ⟨m',i,_,m3',iM,low',s,paid,gone⟩ := chain_ends g C A clear l MN rh vis un M m (by omega) m3 (by omega) low (.inl (by omega))
    exact C.gone_after g A wide big clear l (fun h _ => no h) m3' iM low' s paid gone n n1 n2
  · exact C.gone_loose g A wide big LO clear l rh (fun h _ => no h) m3 (by omega) MN wh age vis un n n1 n2

end
end Gacs.Paper.SteadyBirth
