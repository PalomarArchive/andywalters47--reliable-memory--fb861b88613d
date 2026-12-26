module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactLast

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

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

theorem Peak.interval (peak : Peak (g:=g) j o t q i n)
    (init : j.startBirth) (birth : j.startNear o t) (cap : captures j.r j.h o t) :
    5000000*j.s.high ≤ q ∧
    ∃ b ≤ t, q ≤ b ∧ b ≤ q+4000000001*j.s.high ∧ belonging j.A o (pitch j o i) b := by
  have unit := oneHigh j
  have floor : 5000000*j.s.high ≤ q := by
    by_contra! small
    have next : q+1 ≤ 5000001*j.s.high := by
      rify at unit small ⊢;linarith only [unit,small]
    by_cases some : ∃ y z, hitAt j.s j.L j.h o 0 false y z
    · obtain ⟨y,z,hit⟩ := some
      obtain ⟨v,date,l,ok,m,near,st⟩ := high_exists init birth cap hit
      exact peak.last l ok m near v ⟨next.trans date.1,date.2⟩ st
    push Not at some
    have late := firstLag init birth cap
    have cost : 5000001*j.s.high + 4000000000*j.s.high ≤ reachSpan j.s := by
      unfold reachSpan
      rw [←add_mul]
      apply mul_le_mul_of_nonneg_right _ zero_le
      have size : (44100:Time) ≤ j.s.Q := by exact_mod_cast reach_modulus j.s
      rify at size ⊢;linarith only [size]
    obtain ⟨v,vt,_,short,mem⟩ := peak.zone.early cap
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) ((le_self_add.trans cost).trans late.le)
      (fun m close v date => peak.last _ peak.zone m close v ⟨next.trans date.1,date.2⟩)
    have ctr := peak.zone.interior
    have dry := dryPrefix birth some v vt i (by unfold Stage.inside at ctr;omega)
    exact (captureLag (y:=o) init dry mem.2 (fun _ _ => mem)).not_ge (short.trans cost)
  refine ⟨floor,?_⟩
  rcases le_total t (q+1) with fast|slow
  · have row := (cap.2.1 t le_rfl le_self_add).1.cohort
    have ctr := peak.zone.interior
    refine ⟨t,le_rfl,peak.date,fast.trans (add_le_add le_rfl ?_),
      Sprout.stamped row (by unfold Stage.inside at ctr;omega)⟩
    exact unit.trans (le_mul_of_one_le_left zero_le (by norm_num))
  obtain ⟨b,bt,first,stop,mem⟩ := peak.zone.early cap
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le) (floor.trans le_self_add))
    slow (peak.last _ peak.zone)
  refine ⟨b,bt,le_self_add.trans first,?_,mem⟩
  rify at unit stop ⊢;linarith only [unit,stop]
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

