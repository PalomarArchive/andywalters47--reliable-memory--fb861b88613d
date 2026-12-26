module

public import Gacs.Paper.Uniform.LiveResumeEntry
public import Gacs.Paper.Uniform.LiveParityInputs

/-! §§18–19. Carry all three input bits from the one actual common observation to the evaluator. Each adjacency pin uses the real latch throughout Compute on the resumed line. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled
open Twelve Seventeen Template Access Mail Drainage
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t T n r : ℕ}


namespace Ready
variable (cfg : Ready v d n) (root : Turn.seat s.next x = 0)
include root

theorem pins : Parity.Warp.Linked v cfg.nextSeed x := by
  intro i b t lo hi j
  have e := cfg.mark root b (t:=zeroAt s.next n+t) (Nat.add_le_add_left lo _) (Nat.add_le_add_left hi _) j
  rw [Systematic.line,cfg.seedSite]
  cases j <;> exact e

theorem bits (b : inside s.next i) :
    let read := Systematic.line v cfg.nextSeed x i (date s.next i s.next.compute)
    let r := Drainage.startAt s.next n
    read 2 = (d.memo v x r i).narrow 2 ∧
    read 4 = (d.memo v (peer s.next x false) r i).narrow 2 ∧
    read 6 = (d.memo v (peer s.next x true) r i).narrow 2 := by
  intro read r
  unfold read Systematic.line
  rw [cfg.seedSite]
  exact cfg.words root b

end Ready

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Scheduled

