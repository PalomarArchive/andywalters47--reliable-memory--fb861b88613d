module

public import Gacs.Paper.Frontier.CallerClipRail
public import Gacs.Paper.Gap15.ClockVoteAt
public import Gacs.Paper.Gap15.ClockVoteBody

/-! §§8.11, 19.5 → §20.2. The work reader is fixed before the path is
chosen. The base reads the packed physical page. Every positive floor
reads the low field of the actual scalar utility. At a live switch,
the local controller age decides whether this is a marching call,
a reset, or an idle call. No correctness of the simulated step is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

abbrev Surface := Nine.Full Uniform.device.work

def scan (P : Tower) : ∀ n, (P.floor n).S → Surface
  | 0,z => (siteLetter P.low z.1).2.1.1
  | n+1,z => (Eval.projection Uniform.device (α := Eval.Buffer Tips)
      (t:=P.lev n) (u:=P.slots n) z.2).1

def command (P : Tower) (n : ℕ) (x : (P.floor n).S) :=
  Live.clock (P.lev n) (P.cell n x).2.core.val.age.val

def visible (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S) :=
  ∀ b, (P.cell n (i.side b)).2.kind.live

def carried (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S) (z : (P.floor n).S) :=
  (command P n i.center).reset = false →
    ∃ l r : Surface, (visible P n i → l = scan P n (i.side false) ∧ r = scan P n (i.side true)) ∧
      scan P n z = if (command P n i.center).march then
        Nine.marching Uniform.device (l,scan P n i.center,r) else scan P n i.center

theorem physical {i : Caller.Source P} {z : (P.floor 0).S}
    (step : Ten.produced (P.floor 0).L (P.floor 0).Tr i z)
    : carried P 0 i z := by
  have other (b : Bool) : (i.side b).2 = false := Bool.eq_false_iff.mpr (step.1.2 b)
  let q := neighborhood P.low (Caller.triple P i)
  have alive (seen : visible P 0 i) (b : Bool) : (q.side b).1.2.kind.live := by
    have g := seen b
    rw [Tower.cell,other] at g
    cases b <;> exact g
  intro off
  have next : scan P 0 z = (Physical.work P.program.rules q).1 :=
    congrArg (fun w : Physical.Letter P.low => w.2.1.1) (Caller.baseRow step)
  refine ⟨((Physical.pages q).side false).1.1,((Physical.pages q).side true).1.1,?_,?_⟩
  · intro seen
    simp only [Physical.pages,alive seen,↓reduceIte]
    exact ⟨rfl,rfl⟩
  rw [next,Physical.work]
  have eq : Live.clock P.low q.center.1.2.core.val.age.val = command P 0 i.center := by
    rw [command,Tower.cell,Caller.oldTag step]; rfl
  dsimp only
  rw [eq,ite_eq_right (Bool.eq_false_iff.mp off)]
  rfl

theorem startUpper {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live) :
    scan P (n+1) z = Eval.refreshed Uniform.device (Eval.Buffer Tips)
      (feeder (m:=m)) (Caller.upper P n i).blur := by
  let x := Caller.upper P n i
  have present : (Template.next x).kind ≠ .vac := by
    erw [Caller.headReturned same step,p.chosen] at occupied
    exact occupied.1
  have proper : Eval.Proper Uniform.device (Eval.Buffer Tips) x :=
    ⟨Caller.upper_clean step.1,present,Caller.priorCell step occupied,reservedTape _ le_rfl⟩
  rw [scan,Caller.upperRow same step]
  exact congrArg Prod.fst (Eval.update Uniform.device (feeder (m:=m)) (extraStore m) (spare v) x proper)

theorem running_iff (i : Ten.Input (P.floor (n+1)).S) :
    (command P (n+1) i.center).march = true ↔ Eval.running (Caller.upper P n i).blur := by
  rw [command,Live.Clock.march,Live.clock,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  rfl

theorem reset_iff (i : Ten.Input (P.floor (n+1)).S) :
    (command P (n+1) i.center).reset = true ↔ Eval.reset (Caller.upper P n i).blur := by
  simp only [command,Live.Clock.reset,Bool.and_eq_true,Live.clock,decide_eq_true_eq,beq_iff_eq]
  rfl

theorem simulated {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    :
    carried P (n+1) i z := by
  intro off
  have no : ¬Eval.reset (Caller.upper P n i).blur :=
    mt (reset_iff i).mpr (Bool.eq_false_iff.mp off)
  rw [startUpper same step occupied,Eval.refreshed,ite_eq_right no,← running_iff]
  refine ⟨Eval.cpt Uniform.device (Eval.Buffer Tips) .left (Caller.upper P n i).blur,
    Eval.cpt Uniform.device (Eval.Buffer Tips) .right (Caller.upper P n i).blur,?_,?_⟩
  · intro seen
    obtain ⟨c,left⟩ := Caller.upper_seen i false (seen false)
    obtain ⟨d,right⟩ := Caller.upper_seen i true (seen true)
    unfold Eval.cpt Eval.oldTrack Table.atPort Table.data
    simp only [Table.body,left,right]
    exact ⟨rfl,rfl⟩
  by_cases run : (command P (n+1) i.center).march = true
  · rw [ite_eq_left run,ite_eq_left run]
    rfl
  rw [ite_eq_right run,ite_eq_right run]
  rfl

theorem actual {i : Ten.Input (P.floor n).S} {z : (P.floor n).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor n).L (P.floor n).Tr i z)
    (occupied : (P.cell n z).2.kind.live)
    : carried P n i z := by
  cases n with
  | zero => exact physical step
  | succ n => exact simulated same step occupied

end
end Gacs.Paper.Frontier.WorkBand
