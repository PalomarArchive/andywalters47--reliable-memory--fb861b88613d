module

public import Harbor23.Echo

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.WindowCost Stage.Pending
open Gacs.Paper.Uniform Live Live.Parity Live.Access Template
open WorkBand WorkBand.Cycle
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {c D v u a : Time} {bit : Bool}

open Stage.SingleFlag
variable {T : Time}

/-- The sender can cross Finish between its dated vote and the member
read. There is neither a second Decision nor an uncontrolled conversion
on this interval. Staggered releases and either field port are allowed. -/
theorem sendTail (localRule : LocalEcho j.s)
    (c₀ : captures j.r j.h o c) (cost : 3*j.s.high ≤ c)
    (b : Stretch j o (seedAt j.s c) D (j.s.Q/2))
    (pay : seedAt j.s c+10*j.s.high ≤ D)
    (lower : c+j.s.next.low ≤ D) (start : c ≤ T)
    (dry : j.clearBand o (leadIn j.s c) (c+j.s.next.high))
    (next : T ≤ c+j.s.next.high)
    (arg : Ten.Input j.U.S) (same : arg = atMachine (Ribbon.receiver305 g) j o (seedAt j.s c) D)
    (old : arg.center.2.1.kind ≠ .vac) (alive : (j.U.Tr arg).1.kind ≠ .vac)
    (here : belonging j.A o x T)
    (late : j.s.process < (j.data x T).core.val.age.val)
    (applied : ∀ t y, t ∈ Set.Icc (seedAt j.s c) D → belonging j.A o y t →
      j.s.process < (j.data y t).core.val.age.val →
      (j.data y t).core.val.color = bit) :
    (j.data x T).core.val.color = bit := by
  let v := c+j.s.next.high
  have upper : v ≤ c+j.s.next.high+10000000000000000000000*halfRead j.s := le_self_add
  have start₀ := start
  replace start : c ≤ v := le_self_add
  subst arg
  let a := Ribbon.receiver305 g
  let arg := atMachine a j o (seedAt j.s c) D
  have room := Assembly.receiver.room g
  have good := machineClean a j (o:=o) (lo:=seedAt j.s c) (hi:=D)
  have data := actualFeeds a j b
  have nobody : j.undoomed o D := fun _ on =>
    (Decision.common a j b data good on).1.trans (decide_eq_false (not_or.mpr ⟨old,alive⟩))
  have sig := seed_date cost
  have before : seedAt j.s c ≤ c := le_self_add.trans sig.le
  have one : seedAt j.s c+j.s.high ≤ c :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans sig.le
  have paid : seedAt j.s c+(lead j.s:Time)*j.s.high ≤ D := by
    apply b.strip.reached b.time _ b.late
    have young := (c₀.2.1 _ one (sig.ge.trans (add_le_add_left le_self_add _))).2
    change 4*(stateRow j.r j.h o (seedAt j.s c+j.s.high) (j.s.Q/2)).age.val ≤ 3*j.s.Q at young
    have long := fresh_charge b.room
    have q := (stages j.s).1
    unfold openAge
    omega
  have localDry : j.rimClear o (seedAt j.s c) v :=
    j.outer_rim (fun z r t l h => dry z r t (le_self_add.trans_lt l) h)
  have safe : j.pitchGuard o (seedAt j.s c) v := by
    apply j.pitch_dry dry le_rfl (before.trans start)
    intro t h earlier
    exact (c₀.2.1 _ (earlier.le.trans sig.le) (sig.ge.trans (add_le_add_left h.1 _))).1
  have clip (u : Time) (l : D ≤ u) (r : u ≤ v) :
      Caller.Clip j o (seedAt j.s c) D u (j.s.Q/2) := by
    have dr : j.rimClear o (seedAt j.s c) u :=
      fun x hx t l₀ h => localDry x hx t l₀ (h.trans r)
    have sg : j.pitchGuard o (seedAt j.s c) u :=
      fun i on t p => safe i on t ⟨p.1,p.2.trans r⟩
    exact ⟨room,b.strip,paid,b.late,nobody,l,
      .inr (aliveBand (g:=g) (j:=j) b paid dr sg (tailTime j.s room (r.trans upper) lower)),dr,sg⟩
  rcases le_total T D with past|dt
  · exact applied T x ⟨before.trans start₀,past⟩ here late
  have all (t : Time) (l : D ≤ t+2*j.s.high) (r : t ≤ v) : Nineteen.cohort j.r j.h o t := by
    rcases le_total t D with past|after
    · have e : seedAt j.s c ≤ t := le_of_add_le_add_right
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans (pay.trans l))
      exact (b.strip.rows _ ⟨e,past⟩).cohort
    exact ((clip t after r).alive _ ⟨after,le_rfl⟩).1
  have seed (t : Time) (y : ℤ) (step : D ≤ t+2*j.s.high)
      (past : t ≤ D) (h : belonging j.A o y t) : chroma bit (j.data y t) (2*j.s.Q) := by
    obtain ⟨left,high⟩ := nearEnd (g:=g) (j:=j) b pay past step h
    have after : j.s.process < (j.data y t).core.val.age.val := by
      have residual := (Residual.budget j.s next lower).2.2
      omega
    exact ⟨.inr high,applied t y ⟨left,past⟩ h after⟩
  have since : leadIn j.s c+10*j.s.high ≤ D :=
    (add_le_add_left (show leadIn j.s c ≤ seedAt j.s c from le_self_add) _).trans pay
  have bud := Residual.budget j.s next lower
  exact (colorEpisode (g:=g) (j:=j) (bit:=bit) localRule all dry since bud.2.1 bud.2.2 seed
    _ le_rfl T x next (dt.trans le_self_add) bud.1 here).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Wings
