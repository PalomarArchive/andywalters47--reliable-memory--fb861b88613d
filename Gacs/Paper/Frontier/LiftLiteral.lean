module

public import Gacs.Paper.Uniform.LiveReaderLiteral

/-! §19.13. Germ color uses the physical receiver instruction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Emergence
open Twelve Template Parity Frontier
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {m n : ℕ} {D : Sample → Need}
open Access
abbrev program := Receiver.program

theorem inside (s : Level) (i : ℤ) (t : ℕ) :
    let u : Need := ⟨s,i,t,.color,false,.color,whole Slot.util⟩
    (program u).narrow = HomeBand.write u := by
  dsimp only [program,Receiver.program,Receiver.narrow]
  exact ite_eq_right (fun h => (by decide : (7:ℕ) ≠ 0) h.1) |>.trans (ite_eq_left rfl)
end
end Gacs.Paper.Uniform.Live.Recover.Emergence
