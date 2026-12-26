module

public import Gacs.Paper.Frontier.GlassLoaded

/-! §§18–19.5. On the exact prepared control row, low Util through the trailer and the retrieved-mail initialization suffice for the intact outgoing code. Old scratch, parity and stack may be arbitrary. The clock and the initial mail assumptions still have to be separately justified at a later start. -/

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

def outgoing {p : Access.Plan} {m : ℕ} (v : Literal p m) (d : Seed s)
    (u : UpperRow s) : UpperRow s :=
  fun x => Clean.oneStep v (Draw.coin p d x) (Systematic.triple u x)

variable (ok : Scale P.plan r) (md : p.mode = .guarded) (setup : p.setup = 305)
    (codec : p.codec = Syntax.program) (cap : Slot.boxes ≤ mailCount (P.lev n))
    (fund : ∀ y : Wave.Triple (P.lev n), Funded v (task y)) (live : honest u d.paint)
    (mail : EmptyMail v d)
include ok md setup codec cap fund live mail

theorem receipt (ini : loaded v d u 0) (root : Turn.seat (P.lev n).next x = 0) :
    TwoReads v d root (Systematic.triple u x) := by
  obtain ⟨clean,b⟩ := Systematic.valid u live root
  apply Warp.pinned ok codec (fund _) root md setup cap mail clean b (live.ink root)
  intro i
  have a : Wave.inside (P.lev n).next i.val :=
    ⟨by omega,Int.ofNat_lt.mpr (i.isLt.trans (fund (Systematic.triple u x)).narrow)⟩
  have got := Systematic.travel mail x root _ a
  refine ⟨fun e => got.1.trans (lowBit ini root e),
    fun e => (got.2 false).trans (lowBit ini (peer_root root false) e),
    fun e => (got.2 true).trans (lowBit ini (peer_root root true) e),?_⟩
  exact fun j => sideReady mail root a le_rfl (Systematic.limit a) j

theorem generates (ini : loaded v d u 0) :
    intact P n v d (outgoing v d u) (Rest.common (P.lev n).next) ok := by
  have f {k : ℤ} := receipt (x:=k) ok md setup codec cap fund live mail ini
  have h : Colonies v d := fun k b => ⟨Systematic.triple u k,f b⟩
  exact fun _ b => coded h (f b) md setup cap ok codec

theorem restore (room : Ribbon.Room (P.lev (n+1)) r) (e : intact P n v d u 0 ok) :
    intact P n v d (outgoing v d u) (Rest.common (P.lev n).next) ok :=
  generates ok md setup codec cap fund live mail (supplies room e)


end Ribbon
end
end Gacs.Paper.Frontier

