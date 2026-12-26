module

public import Gacs.Paper.Frontier.GlassRead

/-! §§18–19.12. On a prepared tiling at any positive simulated floor, relative to the literal program, the reader sees the given line then its real upper switch. Both observed rows are redundantly encoded. Only the old row must be live. A successor may be dormant. -/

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
  {d : Seed (P.lev n)} {x : ℤ} {u : UpperRow (P.lev n)} {t : ℕ}
open Systematic.Clean

def coinPlane (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n)) (i : ℤ) :=
  (operating (P:=P) (n:=n) v d (Draw.first p (P.lev n).next) (Clean.anchor (P.lev n) i)).1

theorem coinPlaneEq (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n)) :
    coinPlane P n v d = Clean.draws p (d.line v) := by
  funext i
  erw [coinPlane,operating,← acts]
  rfl

def switched (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (ok : Scale P.plan r) (room : Ribbon.Room (P.lev (n+1)) r) (z : Higher (P.lev n)) :=
  let read := readers P n v d ok room
  read 0 = reduce z ∧
    read (Rest.common (P.lev n).next) =
      Turn.Powered.run (machine v) (reduce z) (fun _ => coinPlane P n v d) 1

theorem execute (ok : Scale P.plan r) (room : Ribbon.Room (P.lev (n+1)) r)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (codec : p.codec = Syntax.program) (cap : Slot.boxes ≤ mailCount (P.lev n))
    (fund : ∀ y : Wave.Triple (P.lev n), Funded v (task y))
    {z : Higher (P.lev n)} (live : Clean.live d.paint z)
    (mail : EmptyMail v d) (e : intact P n v d (Clean.expand z) 0 ok) :
    intact P n v d (outgoing v d (Clean.expand z)) (Rest.common (P.lev n).next) ok ∧
    switched P n v d ok room z := by
  have post := restore ok md setup codec cap fund (Clean.allowed live) mail room e
  refine ⟨post,incoming room e live,?_⟩
  funext i
  let k := Clean.anchor (P.lev n) i
  have b := Clean.anchor_root (P.lev n) i
  have good := occupied (P:=P) (n:=n) (v:=v) (Draw.coin p d k)
    (Systematic.valid _ (Clean.allowed live) b).2
  have endStep := read_damaged ok room _ good (post k b)
    (v:=window P n v d k (Rest.common (P.lev n).next))
    ⟨fun _ => 0,fun _ a => (a rfl).elim⟩
  rw [coinPlaneEq,← stepProjection,readers,← observe P n v d _ k]
  exact endStep


end Ribbon
end
end Gacs.Paper.Frontier

