module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineWard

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


namespace Spine

variable {y : ℤ}
namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

/-- A recently installed outer member keeps its inward donor. -/
theorem giftCase (cnt : i+1 ≤ 75) (done : v ≤ b)
    (warded : Ward (g:=g) j o y D i c v)
    (grant : Taken j.A (site j y D i) (startRim j.s a) v o u w D)
    (giver : belonging j.A o (site j y D (i+1)) u)
    (paid : c ≤ w) : belonging j.A o (site j y D (i+1)) v ∧ j.contact (site j y D i) D v := by
  have restore : Restored j.A (site j y D i) D u w v :=
    ⟨grant.prior,grant.early,grant.change,grant.grant,grant.latest,fun z h => (grant.kept z h).2⟩
  have aw : a < w := le_self_add.trans_lt (grant.first.trans grant.prior)
  have first := (restore.parent j.ground (j.protocol (Sprout.funds j))
    (R.safe _ (by omega)) aw (grant.latest.trans done)).1
  rw [R.nextPitch] at first
  have start := stillHere first giver
  have hold : MemberRun j.A (site j y D (i+1)) w v := by
    apply warded w ⟨paid,grant.latest⟩ start
    intro r wr on
    have arc := R.carryGift (by omega) (wr.2.trans done) (grant.earlier wr.1 wr.2) giver on
    exact arc.during grant.prior.le wr.1 le_rfl
  refine ⟨stillHere hold start,R.grantLink (by omega) done grant ⟨grant.latest,le_rfl⟩ ?_⟩
  exact (first.paste hold).live

/-- If the root on the inward side has since changed, the shorter
ancestry already protects the first meeting. -/
theorem olderCase (cnt : i+1 ≤ 75) (warm : beginRim j.s a ≤ w)
    (wc : w+42*j.s.high ≤ c) (cv : c ≤ v) (done : v ≤ b)
    (warded : Ward (g:=g) j o y D i w v)
    (left : ∀ z ∈ Set.Icc w v, belonging j.A o (site j y D i) z)
    (prior : shored (g:=g) j o y D i w c) :
    belonging j.A o (site j y D (i+1)) v ∧ j.contact (site j y D i) D v := by
  have le := le_self_add.trans wc
  have av := le.trans cv
  have aw : a ≤ w := le_self_add.trans warm
  have start := (prior w ⟨le_rfl,le⟩ (left w ⟨le_rfl,av⟩)).1
  have hold : MemberRun j.A (site j y D (i+1)) w v := by
    apply warded w ⟨le_rfl,av⟩ start
    intro r wr on
    rcases le_total r c with rc|cr
    · apply R.run (by omega) aw wr.1 (wr.2.trans done)
      intro z h
      exact (prior z ⟨h.1,h.2.trans rc⟩ (left z ⟨h.1,h.2.trans wr.2⟩)).1.2
    exact R.carryOld (by omega) aw wc cr (wr.2.trans done)
      (fun z h => left z ⟨h.1,h.2.trans wr.2⟩) prior on
  have w' : w+41*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans wc
  exact ⟨stillHere hold start,R.pairHeld (by omega) aw w' cv done left hold.live
    (prior c ⟨le,le_rfl⟩ (left c ⟨le,cv⟩)).2⟩

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

