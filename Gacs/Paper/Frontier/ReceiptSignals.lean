module

public import Gacs.Paper.Uniform.LiveMailLocal

/-! §18.1. Local send and receive rules on the actual old rack. The downstream operation may not create a fresh incoming stamp, and the rear launch only requires seeing the next-address target. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform.Live
variable {s : Level} {p : Ten.Input Card} {k : Bool} {z : Stamp} {f : Field}

theorem emitter (active : p.center.here.member = true)
    (young : p.center.here.age < s.growing) (openSlot : p.center.mail k false f = none)
    (ahead : forward s p k false f = some z)
    (address : (z.target:ℤ) = p.center.here.addr + dir k) :
    sent s .guarded p k false f = some (issued p.center.here f) := by
  have e : post s .guarded p k f = some (.post (issued p.center.here f)) := by
    simp [post,active,young.not_ge,openSlot,ahead,address,show (Reading.guarded == Reading.literal) = false from rfl]
  simp [sent,edit,e,Mutation.replace]

theorem arrival (before : p.center.mail k true f ≠ some z)
    (arrived : sent s .guarded p k true f = some z) :
    (incoming s p k true f).letter = some z := by
  change (move s .guarded p k true f).replace (p.center.mail k true f) = some z at arrived
  rw [move] at arrived
  split_ifs at arrived
  · contradiction
  · cases eq : (incoming s p k true f).letter <;> rw [eq] at arrived
    · contradiction
    exact arrived
  exact (before arrived).elim

theorem acknowledged (a : Stamp) :
    ack s p k false f a = true ↔
      forward s p k false f = some (stamped (edge s p.center.here (p.side k).here k (p.adjacent k)) a) := by
  rw [ack]
  generalize stamped _ _ = q
  cases forward s p k false f with
  | none => exact iff_of_false (by change ¬ false = true;decide) (by simp)
  | some z =>
    change instBEqStamp.beq z q = true ↔ some z = some q
    cases z;cases q
    simp [instBEqStamp.beq]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


