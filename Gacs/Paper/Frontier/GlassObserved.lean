module

public import Gacs.Paper.Frontier.GlassViable
public import Gacs.Paper.Uniform.LiveResumeEarly

/-! §19.5 → §20. At an actual captured word compare each agreeing position with its own clock. The observed one-period and low-band tests bound every observed age, even if the center pitch itself is damaged. -/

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

open Systematic.Clean
open Live.Desk.Wave.Drainage

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {z : Higher (P.lev n)} {k : ℕ}
variable {ok : Scale P.plan r} {room : Ribbon.Room (P.lev (n+1)) r}
  {u w : Time} {y : ℤ} {t : ℕ}
  {h : Gacs.Paper.History ℤ (P.floor (n+1)).S}


def rowBlock (P : Tower) (n : ℕ) (h : Gacs.Paper.History ℤ (P.floor (n+1)).S) (y : ℤ) (u : Time) :=
  Nineteen.block (P.lev (n+1)) (P.floor (n+1)) h y u

theorem observedLow
    (actual : Nineteen.captures (wires P (n+1) ok room).reader h y u)
    (i : Fin (P.lev (n+1)).Q) :
    ((wires P (n+1) ok room).reader.state (rowBlock P n h y u i)).age.val ≤ 3*(P.lev (n+1)).Q := by
  have b := actual.2.1.now
  exact Scheduled.allLow b.1.2.1 b.2 i i.isLt

theorem matchedLow
    (actual : Nineteen.captures (wires P (n+1) ok room).reader h y u)
    (awake : Aligned v d t) (root : Turn.seat (P.lev n).next x = 0)
    (i : Fin (P.lev (n+1)).Q)
    (same : rowBlock P n h y u i = window P n v d x t i) :
    Wave.count (P.lev n).next i t % (P.lev n).next.U ≤ 3*(P.lev n).next.Q := by
  have b := observedLow actual i
  rw [same] at b
  have a : Wave.inside (P.lev n).next i.val := ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr i.isLt⟩
  exact (Seed.located awake root a).2.symm.trans_le b

/-- A comparison block used only in the coding proof. Its agreeing pitches come
from this capture. The remainder use the already proved registration row. -/
def mosaic {A : Type} {N : ℕ} (observed real registered : Block A N) : Block A N :=
  fun i => if observed i = real i then real i else registered i

theorem keepBursts {A : Type} {N : ℕ} (a b c : Block A N) (hit : burst 21 2 a b) :
    burst 21 2 a (mosaic a b c) := by
  obtain ⟨f,e⟩ := hit
  refine ⟨f,fun i changed => e i ?_⟩
  intro eq
  exact changed (by rw [mosaic,ite_eq_left eq];exact eq)


end Ribbon
end
end Gacs.Paper.Frontier

