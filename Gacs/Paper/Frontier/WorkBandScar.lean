module

public import Gacs.Paper.Frontier.WorkBandInlet

/-! §16.4. Locate the strike that remains after excluding a completely dry period. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

open Stage.Pending
variable (e : j.Pending)

def scar (w z : Time) :=
  ∃ x u, j.strike e.y (leadIn j.s w) z x u ∧
    ∀ y v, j.strike e.y (leadIn j.s w) e.v y v →
      Restore.near (12*(j.s.B:ℤ)) x y ∧ v < u+15*j.s.high ∧ u < v+15*j.s.high

theorem located {z : Time} (guarded : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (last : z ≤ e.v) (wet : ¬j.clearBand e.y (leadIn j.s w) z) : scar e w z := by
  unfold Stage.clearBand at wet
  push Not at wet
  obtain ⟨x,hit,u,lt,le,d⟩ := wet
  exact ⟨x,u,⟨hit,lt,le,d⟩,fun _ _ other =>
    j.near_hit guarded (x:=x) (u:=u)
      ⟨hit,lt,le.trans (add_le_add_left last _),d⟩ other⟩

end Loading

end
end Gacs.Paper.Frontier.WorkBand
