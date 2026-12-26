module

public import Gacs.Paper.Frontier.Proper
public import Cont.Blank
public import Gacs.Paper.Frontier.WorkBandExecution
public import Gacs.Paper.Frontier.WorkBandEndCover

/-! **A row which the upper level cannot see still runs its work period.** No `Stage.Task` here, and no assumption on the
word of the row. A row at base z which is settled low at a date c, with clean surroundings, has a stretch from two dwells
before c to its first high row hi. At hi all its cells hold the same retirement bit: the installed machine, run on what the
installed decoder reads from the physical row, issues the vacancy or not. If it issues the vacancy, the support of the row
ends before the row can be settled again, and within the expiry budget.
NOT proved, a hypothesis here: `Ripens`, the clock of the middle pitch reaches the high band in the clean window. The library
has only upper bounds for the speed of a member clock (`body_drift`). For a task the high row comes from the next candidate
of the record (`another_capture`). A row without a visible letter has no such record. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot Stage.Doom WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section

section
variable {D : Design} {δ : ℝ} (j : Stage D δ) {z : ℤ} {a b c u T : Time}

/-- THE HYPOTHESIS OF LIVENESS. The clock of the middle pitch is at most Q below the end of its period at some date
between two dwells before c and T. Not proved. -/
def Ripens (z : ℤ) (c T : Time) : Prop := ∃ t ∈ Set.Icc (seedAt j.s c) T, ¬j.belowAt z (j.s.Q/2) t

variable {j}

theorem clearBand_mono (h : j.clearBand z u T) (l : u ≤ a) (r : b ≤ T) : j.clearBand z a b :=
  fun y m t lo hi => h y m t (l.trans_lt lo) (hi.trans (add_le_add r le_rfl))

theorem splitEnd_mono (s : Level) (h : a ≤ b) : splitEnd s a ≤ splitEnd s b := by
  unfold splitEnd
  exact add_le_add h le_rfl

theorem le_horizon (s : Level) (a : Time) : a ≤ horizon s a := (FinishSpan.end_later s a).trans (full_price s a)

/-- **(1) The stretch of a settled low row, from a clean rim.** The form of `WorkBandNarrow.firstHigh` without a task. Also:
the stretch lasts at least one lower bound of the upper dwell. -/
theorem stretch (room : Lift21.wideEnough ≤ j.s.plan.R) (start : 3*j.s.high ≤ c) (low : settled j.r j.h z c)
    (dry : j.rimClear z (seedAt j.s c) T) (safe : j.pitchGuard z (seedAt j.s c) T) (ripe : Ripens j z c T) :
    ∃ hi, Stretch j z (seedAt j.s c) hi (j.s.Q/2) ∧ c ≤ hi ∧ seedAt j.s c+(lead j.s:Time)*j.s.high ≤ hi ∧ hi ≤ T ∧
      c+j.s.next.low ≤ hi := by
  have big := room_of_width _ room
  have st : seedAt j.s c+2*j.s.high = c := seed_date start
  have before : seedAt j.s c ≤ c := le_self_add.trans st.le
  have one : seedAt j.s c+j.s.high ≤ c := (add_le_add le_rfl (by rw [two_mul]; exact le_self_add)).trans st.le
  have young (w : Time) (d : w ∈ Set.Icc (seedAt j.s c) c) := low w d.2 (st.ge.trans (add_le_add_left d.1 _))
  have first (w : Time) (d : w ∈ Set.Icc (seedAt j.s c) c) : j.openAge z (j.s.Q/2) w := by
    have age : 4*(stateRow j.r j.h z w (j.s.Q/2)).age.val ≤ 3*j.s.Q := (young _ d).2
    have long : 400000000*j.s.Q ≤ j.s.U := fresh_charge big
    have size := (stages j.s).1
    unfold openAge
    omega
  have width := (stages j.s).1
  have strip (v : Time) (upper : v ≤ T) (cold : ∀ w ∈ Set.Ico (seedAt j.s c) v, j.belowAt z (j.s.Q/2) w) :
      j.RimStrip z (seedAt j.s c) v (j.s.Q/2) :=
    ⟨Gap15.affordable big,⟨by omega,by omega⟩,fun y loc t l h => dry y loc t l (h.trans upper),
      fun i on t pos => safe i on t ⟨pos.1,pos.2.trans upper⟩,
      fun t hit early => (young _ ⟨hit.1,early.le.trans st.le⟩).1,cold⟩
  obtain ⟨t,l,r,old,cold⟩ := j.find_high (first _ ⟨le_rfl,before⟩) ripe
  have date : c ≤ t := le_of_not_gt fun h => old (first t ⟨l.le,h.le⟩).early
  have path := strip t r cold
  have paid := path.reached (one.trans date) (first _ ⟨le_self_add,one⟩) old
  exact ⟨t,⟨path,big,lowRow.opening (young _ ⟨le_rfl,before⟩).2,one.trans date,old⟩,date,paid,r,
    path.elapsed big st paid low.now.2 old⟩

/-- A clean band gives the clean rim and the guards of the pitches. -/
theorem rim_of_clear (start : 3*j.s.high ≤ c) (low : settled j.r j.h z c) (late : seedAt j.s c ≤ T)
    (clear : j.clearBand z (leadIn j.s c) T) : j.rimClear z (seedAt j.s c) T ∧ j.pitchGuard z (seedAt j.s c) T := by
  have st : seedAt j.s c+2*j.s.high = c := seed_date start
  refine ⟨j.outer_rim (clearBand_mono clear le_self_add le_rfl),j.pitch_dry clear le_rfl late fun t d early => ?_⟩
  exact (low t (early.le.trans st.le) (st.ge.trans (add_le_add_left d.1 _))).1

/-- **(1) The stretch of a settled low row, from a clean band** (no lower damage in reach of z from six dwells before c to
three dwells after T). -/
theorem stretch_clear (room : Lift21.wideEnough ≤ j.s.plan.R) (start : 3*j.s.high ≤ c) (low : settled j.r j.h z c)
    (clear : j.clearBand z (leadIn j.s c) T) (ripe : Ripens j z c T) :
    ∃ hi, Stretch j z (seedAt j.s c) hi (j.s.Q/2) ∧ c ≤ hi ∧ seedAt j.s c+(lead j.s:Time)*j.s.high ≤ hi ∧ hi ≤ T ∧
      c+j.s.next.low ≤ hi := by
  obtain ⟨t,ht,_⟩ := ripe
  have rim := rim_of_clear start low (ht.1.trans ht.2) clear
  exact stretch room start low rim.1 rim.2 ⟨t,ht,by assumption⟩

end

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) {z : ℤ} {lo hi c t : Time} {pivot i : ℕ}

/-- What the installed decoder reads from the physical row at its Compute ages: the argument of the machine. -/
def seen (z : ℤ) (lo hi : Time) : Ten.Input j.U.S := atMachine (Ribbon.receiver305 g) j z lo hi

variable {j}

/-- The machine is fed this argument in two of its three runs, whatever the row holds. -/
theorem feeds (b : Stretch j z lo hi pivot) : Two j z lo hi (seen g j z lo hi) := actualFeeds (Ribbon.receiver305 g) j b

theorem seen_clean : j.proper (seen g j z lo hi) := machineClean (Ribbon.receiver305 g) j

/-- **(2) The decision.** At the high row every cell holds the same retirement bit: the output of the upper rule on the
argument is the vacancy. -/
theorem decision (b : Stretch j z lo hi pivot) (on : i < j.s.Q) :
    (stateRow j.r j.h z hi i).doomed =
      decide ((seen g j z lo hi).center.2.1.kind = .vac ∨ (j.U.Tr (seen g j z lo hi)).1.kind = .vac) := by
  have eq := retire (Ribbon.receiver305 g) j b (feeds g b) on
  rwa [show issued (Ribbon.receiver305 g) j (seen g j z lo hi) = (j.U.Tr (seen g j z lo hi)).1 from
    Finish.issuedExact (Ribbon.receiver305 g) j (seen_clean g)] at eq

theorem doomed_of_vac (b : Stretch j z lo hi pivot) (vac : (seen g j z lo hi).center.2.1.kind = .vac ∨ (j.U.Tr (seen g j z lo hi)).1.kind = .vac) : Doom.agreed j z hi :=
  fun _ on => (decision g b on).trans (decide_eq_true vac)

theorem undoomed_of_kept (b : Stretch j z lo hi pivot) (kept : ¬((seen g j z lo hi).center.2.1.kind = .vac ∨ (j.U.Tr (seen g j z lo hi)).1.kind = .vac)) : j.undoomed z hi :=
  fun _ on => (decision g b on).trans (decide_eq_false kept)

/-- **(3) Retirement in bounded time.** With a clean band up to the expiry horizon of hi (less than 10¹³·Q dwells after
hi), the support of a doomed row ends at some date q of [hi, horizon]. -/
theorem retires_soon (b : Stretch j z lo hi pivot) (paid : lo+(lead j.s:Time)*j.s.high ≤ hi)
    (vac : (seen g j z lo hi).center.2.1.kind = .vac ∨ (j.U.Tr (seen g j z lo hi)).1.kind = .vac) (clear : j.clearBand z lo (horizon j.s hi)) :
    ∃ q ∈ Set.Icc hi (horizon j.s hi), ¬Doom.supportedAt j z q := by
  by_contra no
  exact Doom.blocked z (b.strip.expand (clearBand_mono clear le_rfl (le_horizon j.s hi))) (Assembly.receiver.room g)
    (fun q hq => by_contra fun n => no ⟨q,hq,n⟩) paid clear b.late (doomed_of_vac g b vac) (.inl le_rfl)

end
end Gacs.Paper.SteadyBirth
