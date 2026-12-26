module

public import Gacs.Paper.Frontier.BirthGoal

/-! 10.12,10.16(d). The source uses a clean test sender only when there is
no observed left issuer. In particular no test sender supplies origin. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open MeasureTheory Eleven Twelve Thirteen Fourteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 3456
set_option maxHeartbeats 800000
variable {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born)

/-- An explicit test input for the existential legal-step question only.
A legal upper letter with a single rightward request and the observed
color; never used to prove a parent was actually present. -/
def testSender : j.U.S :=
  let s := j.s.next
  let c : Cell s := {(Control.blankData s).core.val with
    kind := .germ, color := (decoded j.r j.h e.x e.v).2.1.core.val.color}
  let z : Control.D s := {Control.blankData s with
    core := ⟨c,trivial⟩
    req := fun k => {unloaded with on := k}}
  (false,z,fun _ => false)

def survives (side : Bool) :=
  standing j.r j.h (Ten.shift e.x side j.s.next.B) e.v

/-- Pick a witness in the joint event if there is one. This is only
the existential sender of §10.16(d), never a computed output. -/
def pick (h : ∃ w, LeftArm j e w) : Bool × j.U.S :=
  if k : ∃ w, LeftArm j e w ∧ survives j e w.1 then k.choose else h.choose

theorem picked (h : ∃ w, LeftArm j e w) : LeftArm j e (pick j e h) := by
  unfold pick
  split
  next k => exact k.choose_spec.1
  exact h.choose_spec

def sender : Bool × j.U.S :=
  if h : ∃ w, LeftArm j e w then pick j e h else (false,testSender j e)

def input : Ten.Input j.U.S :=
  ⟨j.U.L.vacancy.vac,
    fun k => if k = (sender j e).1 then (sender j e).2 else j.U.L.vacancy.vac,
    fun _ => false⟩

def row : j.SourceRow :=
  let v := Nineteen.block j.s j.L j.h e.x e.v
  ⟨input j e, Nineteen.unpack j.r.tracks.util v,
    fun i => Nineteen.unpack (j.r.tracks.pay i) v⟩

theorem clean : Ten.clean j.U.L (input j e) := by
  have k : (sender j e).2 ∉ j.U.L.bad := by
    rw [sender]
    split
    next h => exact (picked j e h).1
    intro h
    exact Kind.noConfusion (show Kind.germ = .vac from h.1)
  have vac := j.r.tracks.vacancy
  refine ⟨vac,fun i => ?_⟩
  simp only [input]
  split
  · exact k
  exact vac

def readback : Readback j e where
  src := row j e
  vacant := rfl
  clearInput := clean j e
  identified h := by
    refine ⟨pick j e h,picked j e h,?_,?_⟩
    · change (input j e).side _ = _
      simp only [input,sender,dite_eq_left h,ite_true]
    change (input j e).side _ = _
    simp only [input,sender,dite_eq_left h,Bool.not_eq_self,ite_false]
  control := rfl
  packets _ := rfl
  observed := e.hit.2.2.2.trans (congrArg (j.r.tracks.paint (j.r.tracks.hue (Nineteen.block j.s j.L j.h e.x e.v))) (ite_eq_left e.hit.1.2.1))

theorem reconstructed : Goal := fun j e => ⟨readback j e⟩

end
end Gacs.Paper.Frontier.Newborn

