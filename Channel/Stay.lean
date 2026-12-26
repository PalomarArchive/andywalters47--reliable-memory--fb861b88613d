module

public import Channel.Below
public import Cont.Goneloose
public import Cont.Gonefrom

/-! **A row which stays occupied is whole at every date.** If a stretch ends with the order to retire, the row is bare
`fallN` later (`Clean.gone_after`), and so an occupied row is captured again and again (compare `kept_on`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Stage.Pending Stage.Doom Fifteen Gap15 Control WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n : ℕ}

theorem upright.not_hot (w : upright j z (date a n)) : ¬hot j z a n :=
  fun ⟨_,k0,kQ,am,_⟩ => am.1.2 (w _ k0 kQ).1

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n : ℕ}

theorem Clean.stays_whole (C : Clean j z a N) (A : armSites j z a N) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0) {m₀ : ℕ}
    (up : ∀ i, m₀ ≤ i → i ≤ N → upright j z (date a i)) (room : n+fallN j+warmup j ≤ N) (k : ℕ) :
    ∀ m, n ≤ m+k → m ≤ n → m₀ ≤ m → highN j.s ≤ m → Nineteen.settled j.r j.h z (date a (m+2*highN j.s)) → whole j z a n := by
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have H := highN_pos j
  have hr := Assembly.receiver.room g
  have LO := open_loose j
  have wu : warmup j = 50*highN j.s := rfl
  induction k with
  | zero =>
    intro m mk mn _ _ low
    obtain rfl : m = n := by omega
    exact whole_of_cohort (low _ (date_le.mpr (by omega)) (by rw [date_add]; push_cast; rw [high_cast])).1.cohort
  | succ k ih =>
    intro m mk mn m0 m3 low
    have on := onset_of_settled low
    have clear1 : j.clearBand z (date a m) (splitEnd j.s (date a N)) := clearBand_mono clear (l0.trans (date_le.mpr (Nat.zero_le _))) le_rfl
    have many : m+2*highN j.s ≤ N := by omega
    rcases open_or (room_of_width j.s hr) C A m3 on.1 (LO _ _ on.2)
      (clearBand_mono clear (l0.trans (lead_date g m3)) (FinishSpan.end_later j.s (date a N))) many with ⟨hi,s,_,paid,top,_,_⟩|⟨_,s⟩
    swap
    · exact rows_of_strip s (date_le.mpr mn) (date_le.mpr (by omega))
    obtain ⟨i',hn⟩ := stretch_date s
    have after : date a m ≤ hi := le_self_add.trans paid
    obtain ⟨i,rfl⟩ : ∃ i, i' = a+i := by
      refine ⟨i'-a,?_⟩
      have : a+m ≤ i' := by rw [hn] at after; unfold date at after; exact_mod_cast after
      omega
    obtain rfl : hi = date a i := hn
    have mi : m ≤ i := date_le.mp after
    rcases Nat.le_total n i with ni|ni
    · exact whole_of_cohort (s.strip.rows _ ⟨date_le.mpr mn,date_le.mpr ni⟩).cohort
    rcases retire_or_keep j s with gone|kept
    · exfalso
      have b := C.gone_after g A wide big clear l (M := i) (fun h x y => (up h (by omega) y).not_hot) m3 le_rfl low s paid gone
        (i+fallN j) le_rfl (by omega)
      exact b 0 (up (i+fallN j) (by omega) (by omega) 0 le_rfl (by have := two_le j; omega))
    have band : j.clearBand z (date a m) (splitEnd j.s (date a i)) :=
      clearBand_mono clear1 le_rfl (splitEnd_mono j.s (date_le.mpr (by omega)))
    obtain ⟨v,v1,v2,cap⟩ := postCut s hr paid band kept
    have band' : j.clearBand z (date a m) v := clearBand_mono band le_rfl v2
    have clip : Caller.Clip j z (date a m) (date a i) v (j.s.Q/2) :=
      ⟨hr,s.strip,paid,s.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd s band'⟩
    rcases le_or_gt (date a n) v with nv|nv
    · exact whole_of_cohort (clip.alive _ ⟨date_le.mpr ni,nv⟩).1
    obtain ⟨r,hr'⟩ := grid_candidate j.r j.h z j.gridline cap.1
    have far : m+2822*highN j.s ≤ i := by
      have : date a (m+(2822+1344*j.s.Q)*highN j.s) ≤ date a i := by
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
    obtain ⟨m',rfl⟩ : ∃ m', r = a+(m'+2*highN j.s) := by
      refine ⟨r-a-2*highN j.s,?_⟩
      rw [hr'] at v1
      unfold date at v1
      have : a+i < r := by exact_mod_cast v1
      omega
    obtain rfl : v = date a (m'+2*highN j.s) := hr'
    have m1 : i < m'+2*highN j.s := date_lt.mp v1
    have m2 : m'+2*highN j.s < n := date_lt.mp nv
    exact ih m' (by omega) (by omega) (by omega) (by omega) cap.2.1

#print axioms Clean.stays_whole

end
end Gacs.Paper.SteadyBirth
