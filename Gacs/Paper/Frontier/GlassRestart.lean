module

public import Gacs.Paper.Frontier.GlassCapture
public import Gacs.Paper.Uniform.LiveDrainClock

/-! §§18–20. A prepared positive floor supplies the next launch band on the exact same line. Every actual outgoing packet and the restart conditions hold jointly. A second execution theorem still has to consume the staggered band. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

open Live.Desk.Wave.Drainage
variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {u : UpperRow (P.lev n)} {t : ℕ}

theorem restartFloor (a : EmptyMail v d) (h : Colonies v d) :
    ∀ t, t < 132*((P.lev n).next.U+(P.lev n).next.process) → Aligned v d t :=
  fun t b => (h.original a.cold t b).clock

theorem reload (g : Goal) (n : ℕ) (z : Clean.Higher ((frame305 g).frame.lev n))
    {b : Bool} (live : Clean.live b z) (coins : ℕ → ℤ → Bool)
    (spare : Extra ((frame305 g).frame.lev n)) :
    let a := frame305 g
    let v := Syntax.literal 305 128
    let d := enter (P:=a.frame) (n:=n) a.scale (Clean.expand z) b coins spare
    let s := (a.frame.lev n).next
    Passage a.frame n v d a.scale (a.headerWidth (n+1)) z ∧
      ∀ t, t < 132*(s.U+s.process) → Aligned v d t := by
  intro a v d s
  have clean := clean305 g n z live coins spare
  refine ⟨clean,?_⟩
  have cap : Slot.boxes ≤ mailCount (a.frame.lev n) := Store.slots _ (show 129 ≤ a.layout.h from a.width.ge)
  have empty := started (P:=a.frame) (n:=n) v a.scale (Clean.expand z) b coins spare (a.funded n) rfl
  refine restartFloor (P:=a.frame) (n:=n) empty ?_
  exact fun _ root => ⟨_,receipt a.scale rfl rfl rfl cap (a.funded n) (Clean.allowed live) empty
    (supplies (a.headerWidth (n+1)) clean.1) root⟩


end Ribbon
end
end Gacs.Paper.Frontier

