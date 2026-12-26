module

public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveScalarPulse

/-! §§19.7–11. Untouched local storage at a real call of the parity program. Only nonshared scalar coordinates outside the actual pending job are covered. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def spare (job : Task) (k : ℕ) :=
  ∀ U, job.pending = some U → clearAt (scalarJob U (Syntax.program U).narrow) k

theorem quietZero (k : ℕ) {q : Task} (n : q.pending = none) : spare q k := by
  intro _ l; rw [n] at l; contradiction

theorem directPin (w : Visit) (q : Scope) (a b : Track) (t : ℕ)
    (off : k ≠ Systematic.pin b) (scope : q.number ≠ 6) :
    spare (w.work q true a b t) k := by
  intro u e; cases e
  let U := Need.mk w.s w.addr t q true a b
  change clearAt (scalarJob U (Syntax.narrow U)) k
  rw [Syntax.narrow,ite_eq_left (.inl (show U.decode = true from rfl)),wires,
    ite_eq_right (show U.scope.number ≠ 6 from scope)]
  have e : clearAt (Systematic.direct U) k := by
    change clearAt (({} : Orders).act (Systematic.pin b) (.copy (Systematic.source a))) k
    exact ⟨rfl,rfl,by simp only [Orders.act,ite_eq_right off]⟩
  cases q <;> first | exact e | exact ⟨rfl,rfl,rfl⟩

theorem decoder (w : Visit) (a b t : ℕ) (off : k ≠ 2*b) : spare (w.comp true a b t) k :=
  directPin w .complement (whole a) (whole b) t off (by decide)

theorem encoder (w : Visit) (input : Track) (q : Scope) (a z : ℕ)
    (vld : Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)
    (kind : scalarKind q) (l : a < 30 ∨ a = drawSlot) (free : Warp.away k a) :
    spare (w.work q false input (whole a) z) k := by
  intro u h; cases h
  let U := Need.mk w.s w.addr z q false input (whole a)
  have e : clearAt (Syntax.program U).narrow k :=
    (Warp.headers U ok (by change w.addr.toNat < w.s.Q; unfold Wave.inside at vld;omega) kind rfl l free).2
  rcases kind with rfl|rfl|rfl <;> exact e

theorem bulk (w : Visit) (dec : Bool) (a b : Track) (t : ℕ) : spare (w.payload dec a b t) k := by
  intro u e;cases e;exact ⟨rfl,rfl,rfl⟩

theorem untouched {z : Sample} (codec : p.codec = Syntax.program) (hidden : sharedSlot k = false) (g : Ribbon.stored k = true) (f : spare (Access.job p z) k)
    (late : z.s.compute ≤ (current z).head.age)
    (out : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z))) :
    (p.call z).effect.mail.narrow k = (current z).old.narrow k := by
  have e : clearAt (Access.narrowOps p z) k := by
    rw [Access.narrowOps,Access.codecRows,Access.pending,codec]
    cases l : (Access.job p z).pending with
    | none => exact ⟨rfl,rfl,rfl⟩
    | some u => exact f _ l
  rw [Access.wovenBits p z k (.inl (cold_late late)),Protection.outside out];simp [weave,g,Live.visible,Live.merge,mirror,e.2.1,e.2.2,actBit,screen,hidden,Access.current]

theorem saved (cl : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t)
    (c : Funded v (task y)) (codec : p.codec = Syntax.program)
    (bound : k < Slot.boxes) (hidden : sharedSlot k = false)
    (f : spare (Access.job p (d.site v x t i).blur) k)
    (late : s.next.compute ≤ (current (d.site v x t i).blur).head.age)
    (out : ¬(Protection.begin (Access.visit p (d.site v x t i).blur) ≤
        (current (d.site v x t i).blur).head.age ∧
      (current (d.site v x t i).blur).head.age <
        Protection.endAt (Access.visit p (d.site v x t i).blur))) :
    (d.memo v x (t+1) i).narrow k = (d.memo v x t i).narrow k := by
  have w : k < Ribbon.count := by unfold Ribbon.count;unfold Slot.boxes at bound;omega
  exact ((Seed.returned cl x i c).narrow k w).trans (untouched codec hidden (decide_eq_true (Or.inl bound)) f late out)


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

