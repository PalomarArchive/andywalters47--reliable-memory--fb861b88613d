module

public import Gacs.Paper.Uniform.LiveParityRand
public import Gacs.Paper.Uniform.LiveLocalPacket

/-! §§19.1,19.8. At the physical bit bus each legal
local instruction is the old-source Boolean operation at the
very same base index. No inter-bit shift or data query is used. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

variable (B : Bus s) (V : Strong.Word B.count) (g : Ten.Input (Packets s B.packet))
    (bit : Fin B.packet) (read : Ref → Bool)

def realizes (r : Ref) :=
  ∃ b, Orders.source s r = some b ∧ Command.source g b bit = read r

theorem operator (u : Orders) (h : Box s) (a : Act)
    (nil : u.put = none) (move : u.move h = none) (row : u.action h = a)
    (l : inputs (realizes B g bit read) a) :
    (expected B V u).sent g h bit =
      actBit read (g.center (mailAt h) bit) a := by
  rw [Command.sent,LocalCopy.noOffer _ _ _ _ (by simp only [LocalCopy.without,nil];simp)]
  simp only [expected,move,row]
  cases a with
  | keep => rfl
  | fill b => rfl
  | copy i =>
    rcases l with ⟨m,h₁,r⟩
    simp only [Orders.gate,h₁];exact r
  | and i j =>
    rcases l with ⟨⟨m,h₁,r⟩,⟨n,h₂,t⟩⟩
    simp only [Orders.gate,h₁,h₂]
    exact congrArg₂ Bool.and r t
  | xor i j =>
    rcases l with ⟨⟨m,h₁,r⟩,⟨n,h₂,t⟩⟩
    simp only [Orders.gate,h₁,h₂]
    exact congrArg₂ Bool.xor r t
  | vote i j k =>
    rcases l with ⟨⟨m,h₁,r⟩,⟨n,h₂,t⟩,⟨q,h₃,u⟩⟩
    simp only [Orders.gate,h₁,h₂,h₃]
    rw [actBit,← r,← t,← u];rfl


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

