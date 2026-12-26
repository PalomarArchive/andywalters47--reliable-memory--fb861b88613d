module

public import Finish.Mark
public import Gacs.Paper.S17.RidgeMinimum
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

/-! §17.2. The next actual death cannot borrow credit from a protected former life. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- Adapt starts a new member's own two-part Die timer at full charge.
The arbitrary old state of the dormant recipient does not matter. -/
theorem birth_meter {s : Level} {input : Ten.Input (Control.S s)} {z : Control.D s}
    (f : Control.Follows input z) (old : input.center.2.kind = .latent)
    (new : z.kind = .member) : Fourteen.left z.death = 264 := by
  have each {e : Control.Edit s} (w : Control.Wake input e) (m : e.kind = .member) :
      e.death = Fourteen.fresh p₁ := by
    cases w with
    | hold =>
      change input.center.2.kind = .member at m
      exact False.elim (Kind.noConfusion (old.symm.trans m))
    | _ => rfl
  have init := each (Control.change_latent input f.clean old) (f.kind.symm.trans new)
  obtain ⟨v,rfl⟩ := f.on (by simp [new])
  rw [Control.put_death]
  change Fourteen.left (Control.change input).death = _
  rw [init]
  rfl

/-- A contact with an ordinary old member whose age is positive
and far from Finish keeps this member out of the terminal phase. -/
theorem clock_neighbor {s : Level} {c d : Cell s}
    (near : siblings c d r) (zero : 0 < c.age.on)
    (away : c.age.on+4*s.Q < s.U) :
    d.age.on < s.U-1 ∧ d.age.on+2*s.Q ≤ s.U := by
  have diff := on_upper (sibling_offset near)
  have room := (stages s).1
  omega

/-- Rebirth is a fresh meter. The first death following a physical
contact must afford a further 260 high periods unless it is an old-age
termination, which the retained neighbor test here excludes. -/
theorem grant_duration (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (birth : Ingress j.A x u t r) (start : switch j.A.h x t)
    (before : t < b) (lost : switch j.A.h x b) (gone : ¬member j.A x b)
    (test : ∀ z ∈ Set.Icc t b, guard j.M j.h x z true)
    (old : ∀ z ∈ Set.Ico t b, member j.A x z)
    (short : b ≤ t+100000*j.s.high) :
    ∃ w, t+260*j.s.high < w ∧ w < b ∧ PhysicalRead j.A x w b ∧
      j.dieLeft x w = 1 ∧ MemberRun j.A x t w := by
  obtain ⟨w,step,m⟩ := outgoing before (test _ ⟨before.le,le_rfl⟩) lost old
  have tw : t ≤ w := le_of_not_gt (fun e => step.stable t e before start)
  have run : MemberRun j.A x t w := ⟨j.ground,tw,
    fun _ z => old _ ⟨z.1,z.2.trans_lt step.before⟩,
    fun _ z => test _ ⟨z.1,z.2.trans step.before.le⟩⟩
  obtain ⟨dead,wait,_⟩ := (departure (j.physical (atTime j.h w) x _ step.called) m gone).resolve_left
    (fun h => child_open f size birth run (step.before.le.trans short) h.2 h.1.1)
  have due := final_bill (j:=j) (x:=x) (u:=w) dead wait
  have live := old t ⟨le_rfl,before⟩
  have latent := (birth.issued live (j.protocol f).heal).1
  have initial : j.dieLeft x t = 264 :=
    birth_meter (j.physical (atTime j.h u) x _ birth.1) latent live
  exact ⟨w,last_margin run initial.ge due,step.before,step,due,run⟩

end Stage

end
end Gacs.Paper.Frontier
