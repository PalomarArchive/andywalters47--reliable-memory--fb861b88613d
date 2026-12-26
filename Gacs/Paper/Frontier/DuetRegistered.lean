module

public import Gacs.Paper.Frontier.DuetRegisterPass

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

theorem studio (init : j.startBirth) (arc : Dry (g:=g) j o u)
    (warm : a+j.s.high < u) (full : Cradle.Splice.Voted j o a u dye) :
    ∃ v, Studio j o v u dye ∧ Cradle.Glass.Two (a:=Ribbon.receiver305 g) j o v u := by
  obtain ⟨v,row⟩ := firstPass init arc warm full
  have book : Studio j o v u dye := by
    refine ⟨row,?_⟩
    intro i site r date
    have area : Search j.s j.L j.h (pitch j o i) r r :=
      ⟨arc _ date.2 i site,row.floor.trans date.1,le_self_add⟩
    exact j.see area (by simp) le_rfl le_rfl
  refine ⟨v,book,Cradle.Glass.two _ j book (Ridge.Sprout.funds j) ?_⟩
  intro b t opens pay stop i site
  refine ⟨arc _ stop i site,row.floor.trans opens,?_⟩
  rw [←pay]
  have units : (1:Time) ≤ j.s.Q :=
    by exact_mod_cast (show 1 ≤ j.s.Q by have := (Twelve.stages j.s).1;omega)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    ((by norm_num : (268:Time) ≤ 10000000).trans
      (le_mul_of_one_le_right zero_le units)) zero_le) _

theorem safeAt (clear : FirstShield (g:=g) j o t scar)
    (cap : captures j.r j.h o t) (floor : 2*j.s.high ≤ a)
    (ready : a+267*j.s.high < w) (stop : w ≤ t) (span : t ≤ a+reachSpan j.s)
    (voted : Cradle.Splice.Voted j o a w dye) :
    Shelters (g:=g) j o w t scar := by
  have known := (cap.2.1 t le_rfl le_self_add).1.cohort
  have start : a+3*j.s.high < w := (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 267) zero_le) _).trans_lt ready
  have wide : a+8*j.s.high < w := (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (8:Time) ≤ 267) zero_le) _).trans_lt ready
  have loss := Ridge.Barrier.noErasure clear floor wide stop span voted known
  have quiet := Ridge.lastRisk clear floor start stop span voted known loss
  exact Ridge.narrow clear floor start stop span voted quiet

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

