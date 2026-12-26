module

public import Gacs.Paper.Frontier.GlassObserved

/-! §19.5. On a capture the agreeing columns retain every stored scalar rail from their own reset. The code comparison fills exactly the unmatched positions. It need not assume a jointly empty rack, a correct center observation or a common Finish. -/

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

namespace AtPeriod
variable (step : AtPeriod P n v d z ok k)
    (actual : Nineteen.captures (wires P (n+1) ok room).reader h y u)
    (awake : Aligned v d t) (root : Turn.seat (P.lev n).next x = 0)
    (lo : zeroAt (P.lev n).next k ≤ t) (hi : t < zeroAt (P.lev n).next (k+1))
include step actual awake root lo hi

theorem onSite (i : ℕ) (a : i < (P.lev n).next.Q) (b : Bool) :
    let now := window P n v d x t
    let ref := window P n v d x (Drainage.startAt (P.lev n).next k)
    let obs := rowBlock P n h y u
    (sites P (n+1) (mosaic obs now ref) i).narrow (Slot.box Slot.util b) =
      (sites P (n+1) ref i).narrow (Slot.box Slot.util b) := by
  intro now ref obs
  let j : Fin (P.lev (n+1)).Q := ⟨i,a⟩
  have jump := (show i < (P.lev (n+1)).Q from a)
  by_cases e : obs j = now j
  · have eq : sites P (n+1) (mosaic obs now ref) i = sites P (n+1) now i := by
      rw [sites,sites,dite_eq_left jump,dite_eq_left jump,mosaic,ite_eq_left e]
    rw [eq]
    refine (congrFun (atWindow P n v d x t i a) _).trans (Eq.trans ?_
      (congrFun (atWindow P n v d x (Drainage.startAt (P.lev n).next k) i a) _).symm)
    have matched := matchedLow (P:=P) (n:=n) (v:=v) (d:=d) actual awake root j e
    have inside : Wave.inside (P.lev n).next i := ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr a⟩
    exact step.opens.ordinary root inside matched lo hi b
  rw [sites,sites,dite_eq_left jump,dite_eq_left jump,mosaic,ite_eq_right e]

theorem comparison :
    encoded (p:=P) (n:=n+1) ok
      (mosaic (rowBlock P n h y u) (window P n v d x t)
        (window P n v d x (Drainage.startAt (P.lev n).next k)))
      (projecting P n (Clean.expand (upperHistory v d.coins z k) x)) := by
  apply installed
  intro g j
  have fit := Scalar.inside (s:=P.lev (n+1)) ok g j
  exact (step.onSite actual awake root lo hi _ fit _).trans (laid (step.word x root) g j)

theorem atCapture
    (good : (projecting P n (Clean.expand (upperHistory v d.coins z k) x)).2.1.kind = .vac →
      projecting P n (Clean.expand (upperHistory v d.coins z k) x) = Upper.vacancy _ _)
    (hit : burst 21 2 (rowBlock P n h y u) (window P n v d x t)) :
    let w := (wires P (n+1) ok room).reader.tracks
    Nineteen.accepted w (rowBlock P n h y u) ∧
      Nineteen.letter w (rowBlock P n h y u) =
        projecting P n (Clean.expand (upperHistory v d.coins z k) x) :=
  agrees room good (step.comparison actual awake root lo hi) (keepBursts _ _ _ hit)

end AtPeriod

end Ribbon
end
end Gacs.Paper.Frontier

