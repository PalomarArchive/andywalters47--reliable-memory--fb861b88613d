module

public import Cont.Goneloose
public import Cont.Openor
public import Cont.Bidrow

/-! **A row which has begun is whole, or it stands under the order to retire.** From a loose start on the row goes from one stretch to the
next: up to the next capture it is full (`Clip.alive`). If a stretch ends with the order to retire, every later claim is a claim of that
row and under the order (`Window.ordered`), as long as no conversion takes place. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Stage.Pending Stage.Doom Fifteen Gap15 Control WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m n : ℕ}

/-- The row of z is whole at the date n, or each of its claims stands under the order to retire. -/
def keptAt (j : Stage p d) (z : ℤ) (a n : ℕ) : Prop :=
  whole j z a n ∨ ∀ k, claim j z k (date a n) → lateOrder j (pt j z k) (date a n)

/-- A row begins at the date m: members for two upper dwells, with a middle age up to `turnN`. -/
def onset (j : Stage p d) (z : ℤ) (a m : ℕ) : Prop :=
  (∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t) ∧
    (stateRow j.r j.h z (date a m) (j.s.Q/2)).age.val ≤ turnN j

theorem onset_of_settled (low : Nineteen.settled j.r j.h z (date a (m+2*highN j.s))) : onset j z a m := by
  refine ⟨fun t t1 t2 => (low t t1 t2).1,?_⟩
  have h := (low (date a m) (date_le.mpr (by omega)) (by rw [date_add]; push_cast; rw [high_cast])).2
  change 4*(stateRow j.r j.h z (date a m) (j.s.Q/2)).age.val ≤ 3*j.s.Q at h
  have e : turnN j = 34000000000000*j.s.Q := rfl
  omega

/-- A whole row with a middle age up to `turnN` begins. -/
theorem onset_of_whole (wh : ∀ i, m ≤ i → i ≤ m+2*highN j.s → whole j z a i ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i+1 < j.s.U)
    (age : rowAge j z a (center j.s) m ≤ turnN j) : onset j z a m := by
  have two := (stages j.s).1
  refine ⟨fun t t1 t2 => ?_,?_⟩
  · have t0 : date a m ≤ t := by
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
  · exact age

theorem whole_cold (w : whole j z a n) : ¬hot j z a n := fun ⟨_,k0,kQ,am,_⟩ => am.1.2 (w.claims k0 kQ).1

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n : ℕ}

/-- **A row which has begun stays whole for at least `1344*Q` upper dwells.** Nothing is asked about conversions. -/
theorem onset_rows (C : Clean j z a N) (A : armSites j z a N) (LO : openLoose j)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0) {m : ℕ}
    (m3 : highN j.s ≤ m) (on : onset j z a m) : ∀ i, m ≤ i → i ≤ N → i ≤ m+1344*(j.s.Q*highN j.s) → whole j z a i := by
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have H := highN_pos j
  have hr := Assembly.receiver.room g
  intro i l iN u
  rcases Nat.lt_or_ge N (m+2*highN j.s) with few|many
  · exact whole_of_cohort (on.1 _ (date_le.mpr (by omega)) (by
      refine (date_le.mpr (show m+2*highN j.s ≤ i+2*highN j.s by omega)).trans (le_of_eq ?_)
      rw [date_add]; push_cast; rw [high_cast])).cohort
  rcases open_or (room_of_width j.s hr) C A m3 on.1 (LO _ _ on.2)
    (clearBand_mono clear (l0.trans (lead_date g m3)) (FinishSpan.end_later j.s (date a N))) many with ⟨hi,s,_,paid,_,_,_⟩|⟨_,s⟩
  swap
  · exact rows_of_strip s (date_le.mpr l) (date_le.mpr iN)
  refine whole_of_cohort (s.strip.rows _ ⟨date_le.mpr l,le_trans ?_ paid⟩).cohort
  have : date a m+(lead j.s:Time)*j.s.high = date a (m+(2822+1344*j.s.Q)*highN j.s) := by
    rw [date_add]
    push_cast
    rw [high_cast]
    unfold lead
    push_cast
    rfl
  rw [this]
  have e3 : (2822+1344*j.s.Q)*highN j.s = 2822*highN j.s+1344*(j.s.Q*highN j.s) := by ring
  exact date_le.mpr (by omega)

/-- **A row which has begun is whole or retires.** -/
theorem kept_on (C : Clean j z a N) (A : armSites j z a N) (LO : openLoose j)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0) (room : n ≤ N) (k : ℕ) :
    ∀ m, n ≤ m+k → m ≤ n → highN j.s ≤ m → onset j z a m → (∀ h, m < h → h ≤ n → ¬hot j z a h) → keptAt j z a n := by
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have H := highN_pos j
  have two := (stages j.s).1
  have hr := Assembly.receiver.room g
  have large : 400000000 ≤ j.s.plan.R := room_of_width j.s hr
  have size : 1000 ≤ j.s.Q := (le_trans (by decide) large).trans (Nat.le_self_pow (by omega : j.s.n+2 ≠ 0) _)
  induction k with
  | zero =>
    intro m mk mn _ on _
    obtain rfl : m = n := by omega
    exact .inl (whole_of_cohort (on.1 _ (date_le.mpr (by omega)) (by rw [date_add]; push_cast; rw [high_cast])).cohort)
  | succ k ih =>
    intro m mk mn m3 on no
    have clear1 : j.clearBand z (date a m) (splitEnd j.s (date a N)) := clearBand_mono clear (l0.trans (date_le.mpr (Nat.zero_le _))) le_rfl
    rcases Nat.lt_or_ge N (m+2*highN j.s) with few|many
    · exact .inl (whole_of_cohort (on.1 _ (date_le.mpr (by omega)) (by
        refine (date_le.mpr (show m+2*highN j.s ≤ n+2*highN j.s by omega)).trans (le_of_eq ?_)
        rw [date_add]; push_cast; rw [high_cast])).cohort)
    rcases open_or (room_of_width j.s hr) C A m3 on.1 (LO _ _ on.2)
      (clearBand_mono clear (l0.trans (lead_date g m3)) (FinishSpan.end_later j.s (date a N))) many with ⟨hi,s,_,paid,top,_,up⟩|⟨_,s⟩
    swap
    · exact .inl (rows_of_strip s (date_le.mpr mn) (date_le.mpr room))
    obtain ⟨i',hn⟩ := stretch_date s
    have after : date a m ≤ hi := le_self_add.trans paid
    obtain ⟨i,rfl⟩ : ∃ i, i' = a+i := by
      refine ⟨i'-a,?_⟩
      have : a+m ≤ i' := by rw [hn] at after; unfold date at after; exact_mod_cast after
      omega
    obtain rfl : hi = date a i := hn
    have mi : m ≤ i := date_le.mp after
    have iN' : i ≤ N := date_le.mp top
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
    have rows : ∀ i₁, m ≤ i₁ → i₁ ≤ i → whole j z a i₁ := fun i₁ l u =>
      whole_of_cohort (s.strip.rows _ ⟨date_le.mpr l,date_le.mpr u⟩).cohort
    rcases Nat.le_total n i with ni|ni
    · exact .inl (rows n mn ni)
    rcases retire_or_keep j s with gone|kept
    · -- the row stands under the order from i on
      right
      obtain ⟨q,hq⟩ : ∃ q, i = m+highN j.s+(q+1) := ⟨i-m-highN j.s-1,by omega⟩
      have e (i₁ : ℕ) : date (a+(m+highN j.s)) i₁ = date a (m+highN j.s+i₁) := date_shift ..
      have W : Window j z (a+(m+highN j.s)) (n-(m+highN j.s)) := by
        have D := C.dry (m := m+highN j.s) (n := n-(m+highN j.s)) (by omega) (by omega) (fun i₁ l u => by
          rcases Nat.le_total i₁ i with c|c
          · exact whole_cold (rows i₁ (by omega) c)
          · exact no i₁ (by omega) (by omega))
        exact D.window
      have base := fresh_of_stretch (a := a+(m+highN j.s)) (m := q) s paid gone (by rw [e,hq])
      have rim := s.strip.dry
      have band : j.clearBand z (date a m) (date a n) :=
        clearBand_mono clear1 le_rfl ((date_le.mpr (by omega)).trans (FinishSpan.end_later j.s (date a N)))
      have thaw : Thaw j z (a+(m+highN j.s)) (43*highN j.s) (q+1) (n-(m+highN j.s)) := by
        refine band_thaw (lo := date a m) ?_ ?_ (fun t ht => ?_) ?_
        · rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega]
          exact j.outer_rim band
        · rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega]
          exact fun k kQ w hw => (untilEnd s band) k kQ w hw
        · rw [e] at ht
          exact (s.strip.rows t ⟨ht.1,ht.2.trans (date_le.mpr (by omega))⟩).cohort
        · rw [e,← hq,← high_cast]
          have : date a m+2817*(highN j.s:Time) = date a (m+2817*highN j.s) := by rw [date_add]; push_cast; rfl
          rw [this]
          exact date_lt.mpr (by omega)
      have pre : ∀ i₁, 43*highN j.s ≤ i₁ → i₁ ≤ q+1 → whole j z (a+(m+highN j.s)) i₁ := fun i₁ _ u =>
        whole_shift.mpr (rows _ (by omega) (by omega))
      intro k' c
      have x := W.ordered (by omega) base (by omega) le_rfl (by omega) pre thaw (n-(m+highN j.s)) (by omega) le_rfl k'
        (by rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega]; exact c)
      rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega] at x
      exact x.1
    -- the row is captured again
    have iN : splitEnd j.s (date a i) ≤ splitEnd j.s (date a N) := splitEnd_mono j.s (date_le.mpr (by omega))
    have band : j.clearBand z (date a m) (splitEnd j.s (date a i)) := clearBand_mono clear1 le_rfl iN
    obtain ⟨v,v1,v2,cap⟩ := postCut s hr paid band kept
    have band' : j.clearBand z (date a m) v := clearBand_mono band le_rfl v2
    have clip : Caller.Clip j z (date a m) (date a i) v (j.s.Q/2) :=
      ⟨hr,s.strip,paid,s.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd s band'⟩
    rcases le_or_gt (date a n) v with nv|nv
    · exact .inl (whole_of_cohort (clip.alive _ ⟨date_le.mpr ni,nv⟩).1)
    obtain ⟨r,hr'⟩ := grid_candidate j.r j.h z j.gridline cap.1
    obtain ⟨m',rfl⟩ : ∃ m', r = a+(m'+2*highN j.s) := by
      refine ⟨r-a-2*highN j.s,?_⟩
      rw [hr'] at v1
      unfold date at v1
      have : a+i < r := by exact_mod_cast v1
      omega
    obtain rfl : v = date a (m'+2*highN j.s) := hr'
    have m1 : i < m'+2*highN j.s := date_lt.mp v1
    have m2 : m'+2*highN j.s < n := date_lt.mp nv
    exact ih m' (by omega) (by omega) (by omega) (onset_of_settled cap.2.1) fun h x y => no h (by omega) y

end
end Gacs.Paper.SteadyBirth
