module

public import Harbor23.Outlast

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

def word (j : MachineStage g) (o : ℤ) (u : Time) := content j.r.tracks (Nineteen.block j.s j.L j.h o u)

/-- Physical evidence for the two possible readings over the entire
birth window, independent of the sender's switch date in that window. -/
theorem wholeRead (c₀ : captures j.r j.h o c) (cost : 3*j.s.high ≤ c)
    (b : Stretch j o (seedAt j.s c) D (j.s.Q/2))
    (lower : c+j.s.next.low ≤ D) (start : c ≤ v)
    (dry : j.clearBand o (leadIn j.s c) v)
    (upper : v ≤ c+j.s.next.high+10000000000000000000000*halfRead j.s)
    (arg : Ten.Input j.U.S) (same : arg = atMachine (Ribbon.receiver305 g) j o (seedAt j.s c) D)
    (old : arg.center.2.1.kind ≠ .vac) (alive : (j.U.Tr arg).1.kind ≠ .vac) :
    linkedDates j.r j.h o c v ∧
      ∀ t ∈ Set.Icc c v, captures j.r j.h o t →
        word (g:=g) j o t = arg.center ∨ (word (g:=g) j o t).2 = j.U.Tr arg := by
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
  constructor
  · intro t date
    have ample : 56000001*j.s.high < (Nineteen.lookback j.s:Time) := by
      have huge := WindowCost.wide_row j.s b.room
      unfold Nineteen.lookback Level.high
      have z := (scales_pos j.s.plan.large j.s.n).2.2
      exact_mod_cast (Nat.mul_lt_mul_of_pos_right (show 56000001 < 2*j.s.Q by omega) z)
    by_cases early : t < c + (Nineteen.lookback j.s:Time)
    · exact ⟨c,le_rfl,date.1,early,c₀.1⟩
    have bound := le_of_not_gt early
    have lead : leadIn j.s c ≤ c := tsub_le_self
    have ready := Recall.reserve (g:=g) (j:=j) dry
      ((add_le_add lead ample.le).trans bound) date.2
    have row : Nineteen.cohort j.r j.h o t := by
      rcases le_total t D with l|l
      · exact (b.strip.rows t ⟨before.trans date.1,l⟩).cohort
      exact ((clip t l date.2).alive t ⟨l,le_rfl⟩).1
    obtain ⟨z,zt,close,seen⟩ := Nineteen.cohort.latest (M:=j.M) row j.ground.regular rfl rfl rfl
      j.ground.tests ready
    have short : j.s.high ≤ (Nineteen.lookback j.s:Time) :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 56000001)).trans ample.le
    exact ⟨z,(le_of_add_le_add_right ((add_le_add_right short c).trans (bound.trans close.le))),
      zt,close.trans_le (add_le_add_right short z),seen⟩
  intro t date stamp
  rcases le_total t D with l|l
  · exact .inl (machineHome a j b ⟨before.trans date.1,l⟩ stamp
      (fun gone => old ((machineKind a j b ⟨before.trans date.1,l⟩ stamp).trans gone))).symm
  have final := (Finish.native a j b data good old alive (clip t l date.2) stamp).2
  have read : fromRow j.r j.h o t = word (g:=g) j o t := Nineteen.retained_at j.gridline stamp.self
  exact .inr (congrArg Prod.snd (read.symm.trans final))

end
end Gacs.Paper.Frontier.Cradle.Glass.Wings
