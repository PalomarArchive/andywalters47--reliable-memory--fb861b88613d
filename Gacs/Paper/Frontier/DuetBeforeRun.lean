module

public import Gacs.Paper.Frontier.DuetBeforeRamp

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

theorem beforeRun (init : j.startBirth) (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z) (space : u+20*j.s.high ≤ z)
    (stop : u ≤ t) (warm : a+j.s.high < u) (full : Ink (g:=g) j o a u dye)
    (ready : BeforeCut (g:=g) j o u l) : ∃ v, ReadyPass (g:=g) j o dye l v u := by
  obtain ⟨v,inside,floor,low,active⟩ := beforeRamp init birth hit space warm full ready
  have funds := Gap15.affordable (room_of_width j.s (Assembly.receiver.room g))
  have band : Wing.Band j o v u dye l :=
    ⟨inside,floor,active,fun i site => (sideColumn birth hit floor stop i site (.inl space)).2,
      fun i on => (low i on).trans_le (Nat.le_add_right _ _),ready⟩
  refine ⟨v,band,Wing.aligned (a:=Ribbon.receiver305 g) band funds ?_⟩
  intro p q after eq last i site
  refine ⟨beforeDry birth hit ((add_le_add_left last _).trans space) i site,
    floor.trans after,eq.ge.trans ?_⟩
  have size : (1:Time) ≤ j.s.Q := by
    exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    ((by norm_num : (268:Time) ≤ 10000000).trans
      (le_mul_of_one_le_right zero_le size)) zero_le) _

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

