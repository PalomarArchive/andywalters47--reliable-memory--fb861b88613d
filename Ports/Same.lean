module

public import Ports.FiveEcho
public import Gacs.Paper.Uniform.LiveBank23

/-! CLAUDE_1, 24 December 2026. **The installed selector is the selector of Ports/FiveEcho.lean**, once the mail is written in its record. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.FiveEcho
open Twelve

/-- One record as the other. -/
def carry (p : Seal23.Pair) : Pair := ⟨p.lo,p.hi,p.adj⟩

/-- The mail in the record of this file. -/
def recast (tap : Seal23.Tap) : Tap := fun j => (tap j).map carry

theorem receive_carry (old : Memory) (reset listen : Bool) (tap : Seal23.Tap) (j : Bool) :
    receive old reset listen (recast tap) j = carry (Seal23.receive old reset listen tap j) := by
  unfold receive Seal23.receive recast
  cases old.latch.receiving <;> cases reset <;> cases listen <;> cases tap j <;> rfl

theorem select_same (q step i age : ℕ) (v : Ten.Input View) (tap : Seal23.Tap) (raw : Memory) :
    select q step i age v (recast tap) raw = Seal23.select q step i age v tap raw := by
  unfold select
  simp only [receive_carry]
  rfl

end Gacs.Paper.Uniform.Live.FiveEcho
