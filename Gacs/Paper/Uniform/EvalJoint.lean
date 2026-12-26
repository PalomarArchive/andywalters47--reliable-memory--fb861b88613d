module

public import Gacs.Paper.Uniform.EvalFanout

/-! I and J → F, 19.5–7. Two serviced repetitions on one
argument feed the real controller through the actual utility
projection of the common program. There is no hypothesis
on the third repetition. Triggering an arm still uses all
the legal donor and timing checks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (z : Sample) {α : Type} [Fintype α] [Nonempty α]
  (b : Adjunct α) (f : Feeder) (s : Table.Spare) (A : ℕ)
  (x : Sample)

/-- At one addressed lower site the two retained panels
are projections of their served broadcasts. The service
and alignment are obligations on histories. -/
structure Two where
  bad : Fin 3
  pass : ∀ r, r ≠ bad → Pass z b f s A r
  level : x.s = z.bottom
  inside : member z.bottom.Q (address x)
  present : Proper Uniform.device (Buffer α) x
  close : lastAge x
  saved : ∀ r h l, let a := pass r h
    panel Uniform.device α .center x.blur (r,l) = a.bits a.stop (address x) (r,l)

variable (priceOK : Fabric.affordable A z.bottom z.slots.utility)
  (fund : Eleven.funded z.bottom.plan)
  (cost : Fabric.threshold ((self b f s).rules calls) A z.bottom.plan.h ≤ z.bottom.plan.R)
  (clean : Table.clean z) (w : Two z b f s A x)

include priceOK fund cost clean w in
theorem installed :
    (Table.output (self b f s) x).1.result = marked (Table.output (self b f s) z).1 := by
  have o := (Fabric.paid ((self b f s).rules calls) A z.bottom z.slots priceOK fund cost).1
  apply elected _ _ _ _ _ _ w.present w.close w.bad
  intro r h l
  exact (w.saved r h l).trans ((w.pass r h).delivered priceOK o clean _ w.inside l)

variable {u : Level} {i : Ten.Input (Control.S u)} {d : Control.D u}

/-- On the normal member branch the actual controller
consumes its old latch at process. Neither retirement nor
the right to create a neighbor follows from the latch. -/
theorem consumed (a : Control.Follows i d) (atAge : Control.decision i)
    (live : (Control.timerOut i).isSome) :
    d.core.val.doomed = i.center.2.result.doomed ∧
    d.core.val.growing = (fun j => !i.center.2.result.doomed && i.center.2.result.growing j) := by
  have on : i.center.2.kind.live := by rw [atAge.2.2]; decide
  have s : ¬Control.ending i := fun e => atAge.2.1 e.1
  obtain ⟨t,v⟩ := Option.isSome_iff_exists.mp live
  obtain ⟨q,k⟩ := a.on (a.remains on)
  rw [Control.change,ite_eq_right on.1,ite_eq_right on.2,Control.living,v] at k
  simp only [ite_eq_right s] at k
  rw [k]
  rw [Control.put_core]
  exact ⟨ite_eq_left atAge,ite_eq_left atAge⟩

include priceOK fund cost clean w in
theorem applied {i : Ten.Input (Control.S x.s)} {d : Control.D x.s}
    (a : Control.Follows i d) (atAge : Control.decision i)
    (live : (Control.timerOut i).isSome)
    (read : i.center.2 = (Table.output (self b f s) x).1) :
    let upper := (Table.output (self b f s) z).1
    d.core.val.doomed = decide (z.data.center.2.1.kind = .vac ∨ upper.kind = .vac) ∧
      d.core.val.growing = (fun j => !(decide (z.data.center.2.1.kind = .vac ∨ upper.kind = .vac)) && upper.approval j) := by
  have t := consumed a atAge live
  rw [read,installed z b f s A x priceOK fund cost clean w] at t
  let v := self b f s
  have eq : (Table.output v z).1 = v.updated z :=
    Binary.injective z.s ((Table.executed v z clean).1.trans (v.control calls z))
  rw [eq] at t ⊢
  simp only [marked,v.retire_updated] at t
  exact t

end
end Gacs.Paper.Uniform.Template.Eval
