module

public import Gacs.Paper.Frontier.BirthSource
public import Gacs.Paper.Frontier.BirthSealGoal

/-! §§19.13,20.3. A candidate birth must read as the printed
letter, including all nonrandom auxiliary coordinates. On the
actual upper program this suffices for the full legal transition. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open Eleven Twelve Thirteen Fourteen Nineteen Gacs.Paper.Uniform
open Template Live Live.Access Live.Desk
open scoped Classical
noncomputable section
variable {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born)

def Impression : Prop :=
  let z := decoded j.r j.h e.x e.v
  z.2 = (Control.Natal.print j.s.next z.2.1.core.val.color,fun _ => false)

def EchoGoal : Prop :=
  ∀ {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born)
    {q : Plan} {m : ℕ} (v : Literal q m),
    p.program.rules = (machine v).rules Template.calls →
    Impression j e →
    let o := (readback j e).src
    j.U.L.det (j.r.tracks.paint (j.r.tracks.hue (Nineteen.block j.s j.L j.h e.x e.v)) (j.r.tracks.pack o.control o.pkts)) =
      j.U.Tr o.input

end
end Gacs.Paper.Frontier.Newborn

