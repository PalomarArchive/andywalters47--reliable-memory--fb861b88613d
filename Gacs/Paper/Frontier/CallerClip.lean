module

public import Gacs.Paper.Gap15.RimWindow
public import Gacs.Paper.Gap15.ClockOriginSeed
public import Gacs.Paper.Frontier.CallerColumn

/-! §16.4 → §19.5. A prefix of the undoomed Finish argument suffices for a capture occurring before the full terminal budget. The proofs here and in ClipKeep restrict the invariant in ClockCutPrior, ClockCutOne and ClockCutHeld to the available end date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Fourteen Fifteen Stage Gap15
variable {p₀ : Design} {δ : ℝ} {j : Stage p₀ δ}
  {a b t u v w cap : Time} {o : ℤ} {k : ℕ}

structure Clip (j : Stage p₀ δ) (o : ℤ) (a b cap : Time) (k : ℕ) : Prop where
  room : Lift21.wideEnough ≤ j.s.plan.R
  start : j.RimStrip o a b k
  margin : a+(lead j.s:Time)*j.s.high ≤ b
  high : ¬j.belowAt o k b
  okay : j.undoomed o b
  first : b ≤ cap
  last : cap ≤ splitEnd j.s b ∨ WindowCost.protectedPrefix j o b cap
  dry : j.rimClear o a cap
  safe : j.pitchGuard o a cap

namespace Clip
variable (cs : Clip j o a b cap k)
include cs

theorem warm : a+2*j.s.high ≤ b := (Pending.boundary_late _ a).le.trans cs.margin

theorem before : a ≤ b := le_self_add.trans cs.warm

theorem old (on : n < j.s.Q) :
    j.s.U ≤ (stateRow j.r j.h o b n).age.val + 2*j.s.Q := by
  have i := Nat.lt_of_succ_lt cs.start.inside.2
  have move := pitch_distance (n := j.s.Q) (cs.start.rows b ⟨cs.before,le_rfl⟩).2.1
    on k i (by omega) (by omega)
  have h := cs.high
  unfold belowAt at h
  omega

omit cs in
theorem harmless {z : Age j.s} (band : WindowCost.band j.s z.val) :
    z.val ≠ j.s.compute ∧ z.val ≠ j.s.process := by
  have q := (stages j.s).1
  have pre : j.s.compute ≤ j.s.process := le_self_add
  have early : j.s.process+4*j.s.Q ≤ j.s.U :=
    add_le_add (le_self_add.trans le_self_add : j.s.process ≤ j.s.stop) le_rfl
  unfold WindowCost.band at band
  omega

theorem edge (on : n < j.s.Q) (lo : b ≤ w) (hi : w ≤ cap)
    (hold : ∀ u ∈ Set.Icc b w, j.continuingRow o u) :
    edgeAge (s:=j.s) (newRange j.s-2) (stateRow j.r j.h o w n).age ∨
      WindowCost.band j.s (stateRow j.r j.h o w n).age.val := by
  rcases cs.last with short|safe
  swap
  · exact .inr (safe w ⟨lo,hi⟩ hold n on)
  left
  have run : MemberRun j.A (Nineteen.place j.s o n) b w :=
    ⟨j.ground,lo,fun t h => ((hold t h).1.2 n on).2,
      fun _ h => cs.safe n on _ ⟨cs.before.trans h.1,h.2.trans hi⟩⟩
  have age := j.edge_drift run (hi.trans short) (k:=2*j.s.Q) (.inr (cs.old on))
  change edgeAge (s:=j.s) _ (stateRow j.r j.h o w n).age at age
  have := (stages j.s).1
  unfold edgeAge newRange splitSpan at *
  omega

theorem prior (hi : v ≤ cap) (held : ∀ w ∈ Set.Ico b v, j.continuingRow o w)
    (on : n < j.s.Q) (read : t ∈ Set.Ico a v) (seen : b < v)
    (still : ∀ w ∈ Set.Ico t v,
      j.h (Nineteen.place j.s o n) t = j.h (Nineteen.place j.s o n) w) :
    Nineteen.cohort j.r j.h o t ∧
    (stateRow j.r j.h o t n).doomed = false ∧
    (stateRow j.r j.h o t n).age.val ≠ j.s.process := by
  have date : max b t < v := max_lt seen read.2
  have ok := held _ ⟨le_max_left _ _,date⟩
  have earlier : Nineteen.cohort j.r j.h o t := by
    rcases le_total t b with l|l
    · exact (cs.start.rows _ ⟨read.1,l⟩).cohort
    exact (held _ ⟨l,read.2⟩).1
  have state : stateRow j.r j.h o t n = stateRow j.r j.h o (max b t) n :=
    congrArg j.r.state (still _ ⟨le_max_right _ _,date⟩)
  refine ⟨earlier,?_⟩
  rw [state]
  have e := cs.edge on (le_max_left _ _) (date.le.trans hi)
    (fun u g => held u ⟨g.1,g.2.trans_lt date⟩)
  refine ⟨ok.2 n on,?_⟩
  rcases e with near|safe
  · exact away_process j.s cs.room (z:=(stateRow j.r j.h o (max b t) n).age)
      (by unfold edgeAge at *;omega)
  exact (harmless (j:=j) safe).2

end Clip


end
end Gacs.Paper.Frontier.Caller

