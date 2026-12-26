module

public import Gacs.Paper.S17.GateTip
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

/-! §17.2. A true long-lived discrepancy discharges both
Death guards and the two inward-depth thresholds. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}


open Control

/-- When the old and new decay flags are clear, the only
unaired death caller is Purge, disabled by the rear depth. -/
theorem reset_tip {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (p : Follows i z) (v : Bool) (m : i.center.2.kind = .member)
    (w : z.kind = .member) (old : i.center.2.decaying = false)
    (new : z.decaying = false) (open₀ : anyExposed (Control.read i))
    (back : supportsAt (cells i) (!v)) (depth : delta < (i.center.2.depth (!v)).val) :
    z.death.dying = false := by
  have ld : i.center.2.kind.live := by simp [m,Kind.live]
  have ln : z.kind.live := by simp [w,Kind.live]
  have eq := congrArg (fun a => a.2.1) (p.service ld ln)
  rw [← Control.service_eq] at eq
  change (controlStep i).2.1 = z.decaying at eq
  have ex : ¬exhausted (Control.read i).center := by
    intro t
    simp [controlStep,Control.service,show slowMark (Control.read i) i.center.2.markWait from .inl open₀,new,t] at eq
  have off : ¬Control.charged i := by
    rintro (h|⟨_,h⟩|⟨r,h,_,a⟩|h|h|⟨⟨_,h⟩,_⟩|old₁)
    · exact h.1 m
    · have g : i.center.2.kind = .germ := h.1.1
      exact Kind.noConfusion (m.symm.trans g)
    · rcases show r = v ∨ r = (!v) by cases r <;> cases v <;> decide with rfl|rfl
      · rcases a with a|a|a
        · exact depth.not_ge a
        · exact a m
        exact ex ⟨m,.inr a⟩
      exact h back
    · exact Bool.noConfusion (old.symm.trans h.1)
    · exact member_priority m h
    · exact Kind.noConfusion (m.symm.trans h)
    exact old₁.1.2.1 m
  have g := (p.survivor ld ln).1
  rw [timerOut,ite_eq_right off] at g
  rw [← Option.some.inj g]
  rfl

namespace Duel
variable (q : Duel j x k a b)
include q

/-- Both disputed endpoints are truly exposed to their opposite. -/
theorem exposed_tip (r : Bool) (w : t ∈ Set.Icc a b) :
    rawEdge j (pointAt j x k r 0) t :=
  ⟨r,(q.seed r w).2.1⟩

/-- Read the actual member and its two statutory death tests.
All three answers hold with the stated end margin. -/
theorem public_tip (r : Bool) (l : a+46*j.s.high ≤ t) (z : t+266*j.s.high ≤ b) :
    let i := eye j x k r 0 t
    i.center.2.decaying = false ∧ i.center.2.death.dying = false ∧
      delta < (i.center.2.depth (!r)).val := by
  have end₀ : t ≤ b := le_self_add.trans z
  have room : a+j.s.high ≤ a+44*j.s.high := by
    exact add_le_add_right (by simpa using (mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 44) (zero_le : 0 ≤ j.s.high))) _
  have late : a+44*j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]; norm_num; exact l
  have after : a+44*j.s.high ≤ t := le_self_add.trans late
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by decide : 0 ≤ 44)).2)
  have good := paid_tip life (fun _ h => q.exposed_tip r h) (room.trans after) z
  refine ⟨good,?_,q.charged_depth (l:=21) r (by decide)
    ((le_of_eq (by push_cast; ring)).trans after) end₀⟩
  have q₀ : a ≤ a+44*j.s.high := le_self_add
  have run := life.during q₀ after end₀
  obtain ⟨u,h,ut,_,out⟩ := run.latest late
  have point : u ∈ Set.Icc a b := ⟨q₀.trans h, ut.le.trans end₀⟩
  have before := paid_tip life (fun _ h => q.exposed_tip r h) (room.trans h)
    ((add_le_add_left ut.le _).trans z)
  have w := j.physical (atTime j.A.h u) (pointAt j x k r 0) _ out
  exact reset_tip w r (life.live _ point) (run.live _ ⟨after,le_rfl⟩)
    before good (q.exposed_tip r point)
    ⟨(q.rear r (by decide) point).1,fun _ => (q.paired_back r (by decide) point).that.1⟩
    (q.charged_depth (l:=21) r (by decide) ((le_of_eq (by push_cast; ring)).trans h) point.2)

/-- Both reads needed by the trigger occur on any
actual disputed pair with 44 prior and 266 following high dwells. -/
theorem supported_tip (r : Bool) (l : a+46*j.s.high ≤ t) (z : t+266*j.s.high ≤ b) :
    Control.Gate.witness (eye j x k r 0 t) r := by
  have when₀ : t ∈ Set.Icc a b := ⟨le_self_add.trans l,le_self_add.trans z⟩
  have p := q.public_tip r l z
  have far := q.public_tip (!r) l z
  have peer := q.life _ (Nat.lt_of_succ_lt (q.inside (!r) (n:=0) (by decide)).2)
  have here := q.life _ (Nat.lt_of_succ_lt (q.inside r (n:=0) (by decide)).2)
  have home : member j.A (pointAt j x k r 0) t := here.live t when₀
  have near : member j.A (Gap15.near j.A (pointAt j x k r 0) r) t :=
    (q.face r when₀).1.symm ▸ peer.live t when₀
  have port : (eye j x k r 0 t).side r = (eye j x k (!r) 0 t).center := by
    have seen := (j.contact_at home near (here.tests _ when₀)).2
    rw [(q.face r when₀).1] at seen
    exact seen
  obtain ⟨fa,fb,fc⟩ := far
  rw [Bool.not_not] at fc
  refine ⟨(q.tip r when₀).1,(q.seed r when₀).2,?_,p.1,?_,p.2.1,?_,p.2.2,?_⟩
  · change Matched (signal j x k r 0 t).center.toCell ((signal j x k r 0 t).side r).toCell r
    rw [(q.tip r when₀).2]
    exact (q.face r when₀).2.1
  · rw [port]; exact fa
  · rw [port]; exact fb
  rw [port]; exact fc

end Duel
end
end Gacs.Paper.Frontier.Stage.Chain

