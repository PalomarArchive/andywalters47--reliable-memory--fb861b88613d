module

public import Wait.QuitPath
public import Wait.QuitWide
public import Wait.Joined
public import Wait.After
public import Finish.Agree
public import Wait.Quit
public import Gacs.Paper.Frontier.ShelterCalls

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.2. A struck computation period with any candidate at its end: its
first later capture is its end, and if the output keeps the colony, that output is installed there. The date
of the strike is free. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
open Caller.Field Live.Access Template
open WorkBand.Cycle.Deposit.Charge
open Cradle.Glass.Thrust (Between voted_between quit_between quit_twin hue_between)
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {w date : Time}

/-- The period's window, cut at an earlier end. -/
def cutAt (e : j.Task) (wv : w ≤ e.v) : j.RecoveryWindow :=
  { (completed e).window with v := w, stop := (add_le_add_left wv _).trans (completed e).window.stop }

/-- Below the end a captured word is the opening word. -/
theorem reread_same (init : j.startBirth) (uw : e.u < w) (lt : w < e.v) (cap : captures j.r j.h e.x w) :
    fromRow j.r j.h e.x w = decoded j.r j.h e.x e.u := by
  have safe := reads_safe init
  have clear := read_prior j.r j.h safe e.openAt
    ((Twenty.first j.r j.h e.event).1.trans uw.le) (lt.le.trans e.event.2.2.2) w le_rfl
    (lt_add_of_pos_right _ (look_pos j.s))
  have read := at_last j.r j.h j.gridline
    (⟨le_rfl,lt_add_of_pos_right _ (look_pos j.s),cap.1,fun _ a b => (a.not_ge b).elim⟩ :
      Nineteen.last j.r j.h e.x w w) clear.1 clear.2
  exact read.symm.trans (Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline))
    e.event.2.2.1 uw.le lt)

/-- **The first later capture is the end of the period.** Otherwise the opening word would be read again, but
the vote has already moved its tick or its mark. -/
theorem first_is_last (init : j.startBirth) (uw : e.u < w) (cap : captures j.r j.h e.x w)
    (H : Between j e.x e.a e.v e.u w) : w = e.v := by
  by_contra ne
  have lt := lt_of_le_of_ne H.stop ne
  have open' := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have link : linkedDates j.r j.h e.x e.u w := fun t h => H.link t ⟨h.1,h.2.trans H.stop⟩
  obtain ⟨z,uz,zw,_,_,row,high⟩ := Nineteen.another_capture j.gridline open' cap uw link
  let q := cutAt e H.stop
  obtain ⟨s,top⟩ := Duet.Any.plan (e:=q) init open' uz.le zw.le row high
  obtain ⟨m,k,z₀,fit,pass⟩ := Duet.Any.one_input s (Duet.Any.tags_stay s)
  have center : z₀.vote.arg.center = decoded j.r j.h e.x e.u :=
    (Duet.Any.centers init open' s (top.trans (zw.le.trans (H.stop.trans (soon_ends e)))) z₀ fit (fun gone =>
      e.event.2.1 ((congrArg (fun z : j.U.S => z.2.1.kind) e.before.2.2).trans gone))).trans
      e.before.2.2.symm
  have occupied : z₀.vote.arg.center.2.1.kind ≠ .vac := by rw [center]; exact e.event.2.1
  let a := Ribbon.receiver305 g
  have mark := Caller.event (a.frame.lev j.n) (a.frame.slots j.n) a.frame.program.rules
    (a.frame.args j.n) z₀.vote.arg occupied
  have held : ∃ b, Caller.WideHold (Ribbon.receiver305 g) j e.x w (Any.output z₀.vote.arg b) := by
    by_cases out : (Shelter.Any.issuedBy (g:=g) z₀.vote.arg).kind = .vac
    · exact ⟨false,quit_between init H rfl rfl rfl s (quit_twin out pass)⟩
    refine voted_between init H rfl rfl rfl s (r:=m) (Any.twin s (fun r ne => ?_))
    obtain ⟨p,ok,eq⟩ := pass r ne
    refine ⟨p.vote,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,⟨?_,?_⟩,congrArg j.U.Tr eq⟩
    · rw [eq]; exact occupied
    rw [eq]; exact out
  obtain ⟨b,held⟩ := held
  rw [center] at mark
  exact ne (ends_there init uw H.stop cap (z:=Any.output z₀.vote.arg b) mark held)

/-- **A struck period whose output keeps the colony is finished, as soon as its end has a candidate.** -/
theorem stay_finish (init : j.startBirth) (e : j.Task) (hit : e.oneIsland) (run : GTargets.actual)
    (latest : Nineteen.last j.r j.h e.x date e.v) (o : Bool)
    (keeps : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind ≠ .vac) :
    Twenty.finish j.r j.h e.x e.a e.v (projected g e (select e run init (Shelter.picked e run init o))) := by
  let w := select e run init (Shelter.picked e run init o)
  let s := itinerary e run init
  obtain ⟨t,ut,cap,H⟩ := first_between init e hit latest
  have tv := first_is_last init ut cap H
  subst tv
  have dv := terminal_date j.gridline (reads_safe init) e.openAt e.event latest
  have eq := chosen_arg e run init o
  obtain ⟨m,pass⟩ := Duet.Any.agree s (chosen e run init o) (chosen_fits e run init o)
  have occupied : (arg g e w).center.2.1.kind ≠ .vac := by
    rw [arg_center g e init w, ← e.before.2.2]; exact e.event.2.1
  have both : Any.Twin s (arg g e w) m := Any.twin s (fun r ne => by
    obtain ⟨p,ok,same⟩ := pass r ne
    have arg' := same.trans eq
    refine ⟨p.vote,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,⟨?_,?_⟩,congrArg j.U.Tr arg'⟩
    · rw [arg']; exact occupied
    rw [arg']; exact keeps)
  obtain ⟨b,held⟩ := voted_between init H rfl rfl rfl s both
  have alive : (j.U.Tr (arg g e w)).1.kind ≠ .vac := by
    have k := keeps
    change (WorkBand.issued (Ribbon.receiver305 g) j (arg g e w)).kind ≠ .vac at k
    rwa [WorkBand.Finish.issuedExact (Ribbon.receiver305 g) j (Shelter.proper g e w)] at k
  have open' := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have row := hue_between init H rfl rfl rfl s open'.1.2.2.1
  have tint : j.hueOf (output e w b) = rowHue j e.x date := by
    refine (j.rule_hue (Shelter.proper g e w) occupied alive b).trans ?_
    rw [dv]
    exact row.symm
  exact of_wide init w s (b:=b) (fun gone => (alive gone).elim) (fun _ => tint) latest (dv ▸ held)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.first_is_last
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.stay_finish
