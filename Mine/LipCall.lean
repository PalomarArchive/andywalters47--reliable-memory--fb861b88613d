module

public import Mine.LipStep
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Everything one call can do to a member that stays a member: keep its age, step up by one
(unmarked, countdown spent; the turn from the last age to 0 is such a step), or be pulled by one
(marked, fully paid). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.LipCount
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Control
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- The age moves by n, in every lift. -/
def shifts (x y : Cell s) (n : ℤ) := ∀ a, representsOn x a → representsOn y (a+n)

/-- A move of the stored clock is the same move of its reading. -/
theorem shifts_of {x y : Cell s} {n : ℤ} (h : ∀ a, represents x a → represents y (a+n)) : shifts x y n := by
  intro a ha
  have t := h _ ha.back
  unfold represents at t
  unfold representsOn
  rw [on_mod,ZMod.natCast_mod,Nat.cast_add,←t]
  push_cast
  ring

inductive Turned (i : Ten.Input (Control.S s)) (z : Control.D s) : Prop
  | stay (h : shifts (cells i).center z.repair.toCell 0) : Turned i z
  | rise (h : shifts (cells i).center z.repair.toCell 1) (bare : (cells i).center.frozen.val = 0)
      (due : i.center.2.marchWait.val = 1) (full : z.marchWait.val = 132) : Turned i z
  | pull (h : shifts (cells i).center z.repair.toCell (sign i.center.2.raise))
      (mark : (cells i).center.frozen.val ≠ 0) (paid : permitted i)
      (go : Seventeen.moves (pulseRead i) i.center.2.depth) (full : 65 ≤ z.marchWait.val) : Turned i z

theorem shifts_zero {x y : Cell s} (h : y.age = x.age) : shifts x y 0 := by
  intro a ha
  unfold representsOn at *
  rw [h,add_zero]; exact ha

omit [Gacs.Paper.Frontier.Shift] in
theorem march_form (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) :
    z.marchWait = if Control.ending i then loaded p₁ else Control.marchClock i := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have stay : Control.continuing i (Control.change i) := ⟨old,step.kind ▸ live⟩
  obtain ⟨w,rfl⟩ := step.on live.1
  rw [put_march]
  change (if Control.continuing i (Control.change i) then
    if Control.ending i then loaded p₁ else Control.marchClock i
    else Control.startMarch (Control.change i).kind) = _
  rw [ite_eq_left stay]

theorem turned (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) : Turned i z := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have head := step.head live.1
  have clock := march_form step here now
  have top : (loaded p₁).val = 132 := rfl
  have big := Fifteen.long_age s
  rcases (step.survivor old live).2 with ⟨no,e⟩|⟨f,q,e⟩
  · rw [e] at head
    have age : z.repair.age = ageOut i := congrArg Head.age head
    rw [ite_eq_right no] at clock
    by_cases cold : (cells i).center.frozen.val = 0
    · rw [ageOut,ite_eq_right (fun h => h.2 cold),movement,marchStep_eq] at age
      change _ = (march (cells i) i.center.2.marchWait).1.age at age
      unfold march at age
      split_ifs at age with go
      · have one := (fires _).mp go.1
        rw [march_fires i one go.2] at clock
        refine .rise (shifts_of ?_) cold one (by rw [clock,top])
        intro a ha
        have v := (plus_age go.2.2.1).1
        unfold represents at *
        change _ = ((z.repair.age.val:ℕ):ZMod s.U)
        rw [age,v,Int.cast_add,ha]
        push_cast; rfl
      exact .stay (shifts_zero age)
    have wait := Lasting.paused step here now cold
    rw [ageOut,ite_eq_left ⟨here,cold⟩,rephase] at age
    split_ifs at age with go paid
    · exact .pull (fun a ha => advancesOn (y:=z.repair.toCell) ha age) cold paid go wait
    · exact .stay (shifts_zero age)
    exact .stay (shifts_zero age)
  rw [e] at head
  rw [ite_eq_left f] at clock
  have doom : (cells i).center.doomed = false := by
    by_contra h
    exact q (.inl (by simpa using h))
  refine .rise (shifts_of ?_) (f.still doom) (f.2.2.2.2.2.1 here doom) (by rw [clock,top])
  have age : z.repair.age = zeroAge s := congrArg Head.age head
  have last : (cells i).center.age.val = s.U-1 := f.1
  intro a ha
  unfold represents at *
  rw [age,Int.cast_add,ha]
  change (((cells i).center.age.val:ℕ):ZMod s.U)+_ = _
  rw [last]
  have v : (zeroAge s).val = 0 := rfl
  rw [v,Nat.cast_zero,Int.cast_one]
  have : ((s.U-1+1:ℕ):ZMod s.U) = 0 := by rw [show s.U-1+1 = s.U by omega,ZMod.natCast_self]
  push_cast at this
  exact this

/-- A countdown of 64 or less came from an unmarked state one count higher with the same age, at any age. -/
theorem low_call (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) (low : z.marchWait.val ≤ 64) :
    (cells i).center.frozen.val = 0 ∧ i.center.2.marchWait.val = z.marchWait.val+1 ∧
      z.repair.age = (cells i).center.age := by
  have clock := march_form step here now
  have top : (loaded p₁).val = 132 := rfl
  have no : ¬Control.ending i := fun h => by rw [ite_eq_left h] at clock; rw [clock] at low; omega
  have mark : (cells i).center.frozen.val = 0 := by
    by_contra h
    have := Lasting.paused step here now h
    omega
  rw [ite_eq_right no] at clock
  have count : i.center.2.marchWait.val = z.marchWait.val+1 := by
    have wait : ∀ w : Counter p₁, (waitStep true w).2.val ≤ 64 →
        w.val = (waitStep true w).2.val+1 := by
      intro w form
      have pos : w.val ≠ 0 := by
        intro zero
        simp only [waitStep,zero] at form
        simp at form
        omega
      simp only [waitStep] at form ⊢
      split_ifs at form ⊢ <;> simp at form ⊢ <;> omega
    rw [clock,march_member i here] at low ⊢
    split_ifs at low ⊢ with paid
    · exact wait _ low
    rw [movement,marchStep_eq] at low ⊢
    have free : mayMarch (cells i) := by
      by_contra h
      have := (bypass (cells i) i.center.2.marchWait h).2
      have mid : pause = 65 := rfl
      omega
    have form : (shoulderMarch (cells i) i.center.2.marchWait).2 = (waitStep true i.center.2.marchWait).2 := by
      simp only [shoulderMarch,resumed,free,not_true_eq_false,and_false,ite_false,march]
    rw [form] at low ⊢
    exact wait _ low
  refine ⟨mark,count,?_⟩
  rcases (step.survivor (by rw [here]; trivial) (by rw [now]; trivial)).2 with ⟨_,e⟩|⟨f,_,_⟩
  swap
  · exact (no f).elim
  have age := congrArg Head.age (step.head (by rw [now]; decide))
  rw [e] at age
  change z.repair.age = ageOut i at age
  rw [age,ageOut,ite_eq_right (fun h => h.2 mark),movement,marchStep_eq]
  change (march (cells i) i.center.2.marchWait).1.age = _
  unfold march
  rw [ite_eq_right (fun h => by
    have := (fires _).mp h.1
    have pos : z.marchWait.val ≠ 0 := by
      intro zero
      have := (fires i.center.2.marchWait).mpr (by omega)
      have fire := march_fires i (by omega) h.2
      rw [fire] at clock
      rw [clock,top] at zero
      omega
    omega)]

/-- A running meter was read marked, with the same mark and the same sign. -/
theorem meter_call (step : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member) (run : 0 < z.syncWait.val) :
    Gate.eligible i (slots i) ∧ z.syncWait.val ≤ i.center.2.syncWait.val+1 ∧
      z.repair.frozen = (cells i).center.frozen ∧ z.raise = i.center.2.raise := by
  have live : z.kind.live := by rw [now]; trivial
  have w := meter_write step now
  have w' : z.syncWait = syncClock i := (ite_eq_left now).symm.trans w
  have c : (slots i).center = i.center.2.syncWait := ite_eq_left here
  have ok : Gate.eligible i (slots i) := by
    by_contra no
    rw [w',syncClock,Gate.clock,Gate.charge,decide_eq_false no] at run
    exact absurd run (lt_irrefl 0)
  refine ⟨ok,?_,?_,?_⟩
  · rw [w',syncClock,Gate.clock,Gate.charge,decide_eq_true ok,c]
    exact min_le_right _ _
  · have f := step.freeze here live
    rw [f]
    have g := ok.2.1.symm
    simpa only [freezeStep,pinWrite_eq] using g
  obtain ⟨r,rfl⟩ := step.on live.1
  rw [put_raise]
  change (if i.center.2.kind = .member then (freezeStep i).rise else _) = _
  rw [ite_eq_left here]
  exact ok.2.2.1.symm
end
end Gacs.Paper.Frontier.Stage.LipCount
#print axioms Gacs.Paper.Frontier.Stage.LipCount.turned
#print axioms Gacs.Paper.Frontier.Stage.LipCount.low_call
#print axioms Gacs.Paper.Frontier.Stage.LipCount.meter_call
