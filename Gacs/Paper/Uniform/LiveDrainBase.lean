module

public import Gacs.Paper.Uniform.LiveMailSeam

/-! §§18.1–19.12. Extend the visible-port equalities from the initial Process bound to every fully tiled row. This retains the physical modulo-U ages, even across the staggered Finish. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Drainage
open Nine Twelve Thirteen Seventeen Template Frontier Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t T : ℕ} {k l : Bool} {f : Field}

variable (clock : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t)
include clock

private theorem visible (x i : ℤ) (j : Bool) :
    ((d.site v x t i).old.side j).2.kind.live := by
  have h : ((d.site v x t i).old.side j).2.kind = .member :=
    (clock _).here
  rw [h]; decide

theorem portSide (x i : ℤ) (j : Bool) :
    (d.port v x t i).side j = (d.port v x t (i+sign j)).center := by
  let u := (d.site v x t i).blur
  let r := d.site v x t (i+sign j)
  have raw : ((Control.masked (ports (Access.input u) Cell.raw)).side j).2 =
      r.data.center.2.1 := by
    rw [Access.old]
    change (u.seen.side j).2 = _
    rw [Access.seen,Sample.seen,Control.masked]
    simp only [ite_eq_left (visible (d := d) (v := v) clock x i j)]
    change (d.line v t (x+i+sign j)).2.1 = (d.line v t (x+(i+sign j))).2.1
    rw [add_assoc]
  have e : (Access.side j u).old = (current r).old :=
    Seed.neighbor clock x i j
  change Card.mk (face ((Control.masked (ports (Access.input u) Cell.raw)).side j).2
      (Access.side j u).old.fresh) (Access.side j u).old.rack = _
  rw [e,raw]
  rfl

theorem adjacent (x i : ℤ) (j : Bool) : (d.port v x t i).adjacent j = true := by
  let u := (d.site v x t i).blur
  change (Control.masked (ports (Access.input u) Cell.raw)).adjacent j = true
  rw [Access.old]
  change u.seen.adjacent j = _
  rw [Access.seen,Sample.seen,Control.masked]
  have active : (d.site v x t i).old.center.2.kind ≠ .vac := by
    change (d.site v x t i).data.center.2.1.kind ≠ .vac
    rw [Seed.member clock]
    decide
  simp only [ite_eq_left (And.intro active (visible (d := d) (v := v) clock x i j))]
  rfl

theorem front (r : Turn.seat s.next x = 0) (b : inside s.next i) :
    let h := (d.port v x t i).center.here
    h.addr = i ∧ h.age = count s.next i t % s.next.U ∧
      h.live = true ∧ h.member = true ∧ h.germ = false ∧ h.doomed = false := by
  have f := Seed.located clock r b
  refine ⟨f.1,f.2,?_,?_,?_,(clock _).live⟩
  · change decide ((d.site v x t i).data.center.2.1.kind.live) = true
    rw [Seed.member clock]; decide
  · change decide ((d.site v x t i).data.center.2.1.kind = .member) = true
    rw [Seed.member clock]; decide
  change decide ((d.site v x t i).data.center.2.1.kind = .germ) = false
  rw [Seed.member clock]; decide



end
end Gacs.Paper.Uniform.Live.Desk.Wave.Drainage

