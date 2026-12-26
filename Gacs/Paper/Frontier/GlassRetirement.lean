module

public import Gacs.Paper.Frontier.GlassPending
public import Gacs.Paper.Gap15.ClockDoomDecision

/-! §§16.4,19.12 → §20.2. Every actual site of the iterated clean tile carries Doom=false, including all terminal calls. The observation comparison here permits a different represented physical time for each pitch. It requires each represented control, without any unmatched damaged control positions. -/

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


theorem AtPeriod.active (step : AtPeriod P n v d z ok k)
    (room : Ribbon.Room (P.lev (n+1)) r) (j : ℤ)
    (lo : t < Scheduled.untilAt (P.lev n).next k) :
    ((wires P (n+1) ok room).reader.state (operating (P:=P) (n:=n) v d t j)).doomed = false := by
  have eq := (congrFun (acts v (d.line v 0) (fun i => d.coins (i+1)) t) j).symm
  exact (congrArg (fun x => ((wires P (n+1) ok room).reader.state x).doomed) eq).trans
    (step.paid t lo j).live

def controlRows (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (ok : Scale P.plan r) (room : Ribbon.Room (P.lev (n+1)) r)
    (h : Gacs.Paper.History ℤ (P.floor (n+1)).S) (x y : ℤ) (k : ℕ) (u : Time) :=
  let r := (wires P (n+1) ok room).reader
  ∀ i < (P.lev (n+1)).Q, ∃ t < Scheduled.untilAt (P.lev n).next k,
    Nineteen.stateRow r h y u i = r.state (operating (P:=P) (n:=n) v d t (x+i))

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Syntax.literal 305 128))
    {δ : ℝ} {j : Stage a.design δ}
    {z : Higher (a.frame.lev n)} {d : Seed (a.frame.lev n)}

theorem holdsDoom (level : j.n = n+1)
    (step : AtPeriod a.frame n (Syntax.literal 305 128) d z a.scale k)
    (matchRow : controlRows a.frame n (Syntax.literal 305 128) d a.scale (a.headerWidth (n+1))
      (a.design.history (n+1) j.w) x y k u) :
    j.undoomed y u ∧ ¬Stage.Doom.dissent j y u := by
  suffices steady : j.undoomed y u by
    refine ⟨steady,?_⟩
    rintro ⟨i,h,diff⟩
    exact diff ((steady i (Nat.lt_of_succ_lt h)).trans (steady (i+1) h).symm)
  cases j with
  | mk trial index word start legal =>
    change index = n+1 at level
    subst index
    intro i hi
    obtain ⟨t,b,h⟩ := matchRow i hi
    exact (congrArg (fun q => q.doomed) h).trans (step.active (a.headerWidth (n+1)) (x+i) b)


end Ribbon
end
end Gacs.Paper.Frontier

