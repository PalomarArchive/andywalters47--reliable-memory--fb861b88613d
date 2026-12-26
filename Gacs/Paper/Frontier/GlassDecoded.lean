module

public import Gacs.Paper.Frontier.GlassWindow

/-! §§19.5–12. At the actual common row the installed mathematical reader decodes to the projected next upper rule, even after two further arbitrary 21-column substitutions. This does not claim recovery by the in-world program from prior damage. -/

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

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {y : Wave.Triple (P.lev n)}

def advance (P : Tower) (n : ℕ) (v : Literal p m) (b : Bool)
    (y : Wave.Triple (P.lev n)) : (P.floor (n+2)).S :=
  (b,Upper.tr (P.lev (n+1)) (P.slots (n+1)) ((Desk.machine v).rules Template.calls)
    (P.args (n+1)) (WidthZero.input _ _ y))

theorem commute (b : Bool) :
    projecting P n (Clean.oneStep v b y) = advance P n v b y := by
  exact Prod.ext rfl (WidthZero.transition ((Desk.machine v).rules Template.calls)
    (Template.settings (P.lev n).next (Desk.slots Access.fixed (P.lev n).next)) y)

theorem nonbadOfKept (b : Bool) (live : Kept (task y)) :
    projecting P n (Clean.oneStep v b y) ∉ (P.floor (n+2)).L.bad := by
  intro bad
  have e : (Table.output (machine v) (task y)).1.kind = .vac := bad.1
  rw [Table.output,Upper.kind] at e
  exact live.1 e

theorem occupiedOfKept (b : Bool) (live : Kept (task y)) :
    (projecting P n (Clean.oneStep v b y)).2.1.kind = .vac → projecting P n (Clean.oneStep v b y) = Upper.vacancy _ _ := by
  intro gone
  have e : (Table.output (machine v) (task y)).1.kind = .vac := gone
  rw [Table.output,Upper.kind] at e
  exact (live.1 e).elim

theorem occupied (b : Bool) (live : Boot.live (task y)) :
    (projecting P n (Clean.oneStep v b y)).2.1.kind = .vac → projecting P n (Clean.oneStep v b y) = Upper.vacancy _ _ :=
  occupiedOfKept b (Kept.of_live live)

theorem nonbad (b : Bool) (live : Boot.live (task y)) :
    projecting P n (Clean.oneStep v b y) ∉ (P.floor (n+2)).L.bad :=
  nonbadOfKept b (Kept.of_live live)

variable {root : Turn.seat (P.lev n).next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount (P.lev n)) (ok : Scale P.plan r)
    (codec : p.codec = Syntax.program)
    (room : Ribbon.Room (P.lev (n+1)) r)
include h reads md setup cap ok codec

theorem decoded {w : Block (P.floor (n+1)).S (P.lev (n+1)).Q}
    (hit : burst 21 2 w (window P n v d x (Rest.common (P.lev n).next))) :
    Nineteen.letter (wires P (n+1) ok room).reader.tracks w =
      advance P n v (Draw.coin p d x) y := by
  rw [← commute]
  exact read_damaged ok room _ (occupiedOfKept _ reads.kept) (coded h reads md setup cap ok codec) hit

theorem readCommon :
    Nineteen.letter (wires P (n+1) ok room).reader.tracks
      (window P n v d x (Rest.common (P.lev n).next)) =
      advance P n v (Draw.coin p d x) y :=
  decoded h reads md setup cap ok codec room ⟨fun _ => 0,fun _ e => (e rfl).elim⟩


end Ribbon
end
end Gacs.Paper.Frontier

