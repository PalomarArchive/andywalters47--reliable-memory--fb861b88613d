module

public import Gacs.Paper.Frontier.GlassLaunch

/-! §§18–20. At any intact row of the executed trajectory the mathematical observation at each root is correct for the stored nonbad letter. The postcondition applies to the same physical bank as the initial condition. -/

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

def readers (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (ok : Scale P.plan r) (room : Ribbon.Room (P.lev (n+1)) r) (t : ℕ) :
    ℤ → (P.floor (n+2)).S :=
  fun i => Nineteen.letter (wires P (n+1) ok room).reader.tracks
    (fun j => operating (P:=P) (n:=n) v d t (Clean.anchor (P.lev n) i+j.val))

theorem original {ok : Scale P.plan r} (room : Ribbon.Room (P.lev (n+1)) r)
    (e : intact P n v d u t ok) (live : honest u d.paint) (i : ℤ) :
    readers P n v d ok room t i =
      projecting P n (u (Clean.anchor (P.lev n) i)) := by
  let k := Clean.anchor (P.lev n) i
  have a : Turn.seat (P.lev n).next k = 0 := Clean.anchor_root _ _
  have good : (projecting P n (u k)).2.1.kind = .vac → projecting P n (u k) = Upper.vacancy _ _ :=
    fun h => ((live k a).1.1 h).elim
  rw [readers,← observe P n v d t k]
  exact read_damaged ok room _ good (e k a) ⟨fun _ => 0,fun _ b => (b rfl).elim⟩

theorem incoming {ok : Scale P.plan r} {z : Higher (P.lev n)}
    (room : Ribbon.Room (P.lev (n+1)) r)
    (e : intact P n v d (Clean.expand z) 0 ok) (live : Clean.live d.paint z) :
    readers P n v d ok room 0 = reduce z := by
  funext i
  rw [original room e (Clean.allowed live),Clean.expand_anchor]
  rfl

theorem stepProjection (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (z : Higher (P.lev n)) (i : ℤ) :
    projecting P n (outgoing v d (Clean.expand z) (Clean.anchor (P.lev n) i)) =
      Turn.Powered.run (machine v) (reduce z) (fun _ => Clean.draws p (d.line v)) 1 i := by
  rw [← acts]
  change _ = projecting P n (Clean.stepped v z (d.line v) i)
  rw [Clean.upper,Clean.trueDraw]
  rfl


end Ribbon
end
end Gacs.Paper.Frontier

