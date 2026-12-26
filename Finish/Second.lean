module

public import Finish.Stay
public import Finish.Period
public import Gacs.Paper.S17.HalfCut
public import Gacs.Paper.S19.Continuity
public import Wait.After
public import Wait.Joined
public import Wait.QuitWide

/-! CLAUDE_1, 23 December 2026. §§19.2, 19.12, 20.2. A period with no candidate at its end: its last candidate z is
two half reads before the end, no capture lies between the opening one and z, and the dates are linked up to z. -/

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
open Cradle.Glass
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {w z T : Time}

/-- The first later capture is the end of the period, with the vote lemmas read up to any earlier date T. -/
theorem first_is_last_at (init : j.startBirth) (uw : e.u < w) (cap : captures j.r j.h e.x w)
    (H : Thrust.Between j e.x e.a T e.u w) (Tv : T ≤ e.v) : w = e.v := by
  by_contra ne
  have wv := H.stop.trans Tv
  have lt := lt_of_le_of_ne wv ne
  have open' := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have link : linkedDates j.r j.h e.x e.u w := fun t h => H.link t ⟨h.1,h.2.trans H.stop⟩
  obtain ⟨z,uz,zw,_,_,row,high⟩ := Nineteen.another_capture j.gridline open' cap uw link
  let q := cutAt e wv
  obtain ⟨s,top⟩ := Duet.Any.plan (e:=q) init open' uz.le zw.le row high
  obtain ⟨m,k,z₀,fit,pass⟩ := Duet.Any.one_input s (Duet.Any.tags_stay s)
  have center : z₀.vote.arg.center = decoded j.r j.h e.x e.u :=
    (Duet.Any.centers init open' s (top.trans (zw.le.trans (wv.trans (soon_ends e)))) z₀ fit (fun gone =>
      e.event.2.1 ((congrArg (fun z : j.U.S => z.2.1.kind) e.before.2.2).trans gone))).trans
      e.before.2.2.symm
  have occupied : z₀.vote.arg.center.2.1.kind ≠ .vac := by rw [center]; exact e.event.2.1
  let a := Ribbon.receiver305 g
  have mark := Caller.event (a.frame.lev j.n) (a.frame.slots j.n) a.frame.program.rules
    (a.frame.args j.n) z₀.vote.arg occupied
  have held : ∃ b, Caller.WideHold (Ribbon.receiver305 g) j e.x w (Any.output z₀.vote.arg b) := by
    by_cases out : (Shelter.Any.issuedBy (g:=g) z₀.vote.arg).kind = .vac
    · exact ⟨false,Thrust.quit_between init H rfl rfl rfl s (Thrust.quit_twin out pass)⟩
    refine Thrust.voted_between init H rfl rfl rfl s (r:=m) (Any.twin s (fun r ne => ?_))
    obtain ⟨p,ok,eq⟩ := pass r ne
    refine ⟨p.vote,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,⟨?_,?_⟩,congrArg j.U.Tr eq⟩
    · rw [eq]; exact occupied
    rw [eq]; exact out
  obtain ⟨b,held⟩ := held
  rw [center] at mark
  exact ne (ends_there init uw wv cap (z:=Any.output z₀.vote.arg b) mark held)

/-- Before the end the dates are linked. -/
theorem linked_before (zv : z < e.v) : linkedDates j.r j.h e.x e.u z := by
  intro t ht
  have lt := ht.2.trans_lt zv
  have same : decoded j.r j.h e.x t = decoded j.r j.h e.x e.u :=
    Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline)) e.event.2.2.1 ht.1 lt
  have here : j.U.L.present (decoded j.r j.h e.x t) := by erw [same]; exact e.event.2.1
  obtain ⟨y,last,_⟩ := Nineteen.actual j.r j.h j.gridline here
  rcases le_total e.u y with uy|yu
  · exact ⟨y,uy,last.1,last.2.1,last.2.2.1⟩
  exact ⟨e.u,le_rfl,ht.1,last.2.1.trans_le (add_le_add_left yu _),e.before.1⟩

/-- No capture lies strictly between the opening one and the end. -/
theorem no_capture (init : j.startBirth) (hit : e.oneIsland) (uw : e.u < w) (wv : w < e.v) :
    ¬captures j.r j.h e.x w := by
  intro cap
  have some : ∃ n : ℕ, e.u < (n:Time) ∧ captures j.r j.h e.x n := by
    obtain ⟨n,h⟩ := grid_candidate j.r j.h e.x j.gridline cap.1
    exact ⟨n,h ▸ uw,h ▸ cap⟩
  have below : ((Nat.find some:ℕ):Time) ≤ w := by
    obtain ⟨n,h⟩ := grid_candidate j.r j.h e.x j.gridline cap.1
    rw [h]
    exact Nat.cast_le.mpr (Nat.find_min' some ⟨h ▸ uw,h ▸ cap⟩)
  have found := Nat.find_spec some
  refine (below.trans_lt wv).ne (first_is_last_at (T:=w) init found.1 found.2 ?_ wv.le)
  exact {
    band := fun x reach t lo up => wide_band e hit x reach t lo (up.trans (add_le_add_left wv.le _))
    link := linked_before wv
    none := by
      intro c uc cw got
      obtain ⟨n,h⟩ := grid_candidate j.r j.h e.x j.gridline got.1
      subst h
      exact Nat.find_min some (Nat.cast_lt.mp cw) ⟨uc,got⟩
    stop := below
    last := found.2.1.2.2
    cost := late_start init e hit }

/-- **The last candidate of a period that ends without one.** -/
theorem last_candidate (init : j.startBirth) (hit : e.oneIsland)
    (none : ¬∃ u : Time, u ≤ e.v ∧ e.v < u+Nineteen.lookback j.s ∧ candidate j.r j.h e.x u) :
    ∃ z, e.u ≤ z ∧ e.v = z+Nineteen.lookback j.s ∧ candidate j.r j.h e.x z ∧
      (∀ c, z < c → c ≤ e.v → ¬candidate j.r j.h e.x c) ∧ Thrust.Between j e.x e.a z e.u z := by
  obtain ⟨z,uz,prior,_,_,action⟩ := DateProof.switch_cases (M:=j.M) (c:=j.c)
    j.gridline j.ground.regular rfl rfl rfl j.ground (reads_safe init) e.openAt e.event
  have look := look_pos j.s
  have off : ¬candidate j.r j.h e.x e.v := fun c =>
    none ⟨e.v,le_rfl,lt_add_of_pos_right _ look,c⟩
  rcases action with ⟨c,_⟩|⟨eq,_⟩
  · exact (off c).elim
  have zv := prior.1
  refine ⟨z,uz,eq,prior.2.2.1,?_,{
    band := fun x reach t lo up => wide_band e hit x reach t lo (up.trans (add_le_add_left zv.le _))
    link := linked_before zv
    none := fun c uc cz => no_capture init hit uc (cz.trans zv)
    stop := le_rfl
    last := prior.2.2.1.2.2
    cost := late_start init e hit }⟩
  intro c zc cv cand
  rcases cv.eq_or_lt with rfl|lt
  · exact off cand
  exact prior.2.2.2 c zc lt cand

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.no_capture
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.last_candidate
