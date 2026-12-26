module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineStay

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

/-- A sufficient condition to use inward protection without assuming
it at the installation read of the final visible member. -/
def Ward (j : MachineStage g) (o y : ℤ) (D : Bool) (i : ℕ) (a b : Time) :=
  ∀ w ∈ Set.Icc a b, belonging j.A o (site j y D (i+1)) w →
    (∀ r ∈ Set.Icc w b, shored (g:=g) j o y D (i+1) w r →
      MemberRun j.A (site j y D (i+1)) w r) →
    MemberRun j.A (site j y D (i+1)) w b

def Paid (j : MachineStage g) (o y : ℤ) (D : Bool) (a b : Time) (h : ℕ) :=
  ∀ {i n : ℕ} {t : Time}, n ≤ 75 → t ≤ b → n-i ≤ h →
    Heir j.fields (ray j.s y D) o (startRim j.s a) (i+1) t n →
    shored (g:=g) j o y D i (charge j.s a h) t

theorem warmCharge (s : Level) (a : Time) (h : ℕ) : beginRim s a ≤ charge s a h := by
  induction h with
  | zero =>
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 100) zero_le) _
  | succ h ih => exact ih.trans le_self_add

namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

/-- Prove the support obligation by going to the last parent read.
The occupant at that read was latent. Thus a still active, protected
member either persists to the required date or excludes that grant. -/
theorem ward (ih : Paid (g:=g) j o y D a b h) (cap : n ≤ 75)
    (done : t ≤ b) (dim : n-i ≤ h+1)
    (future : Heir j.fields (ray j.s y D) o (startRim j.s a) (i+1) t n)
    (vt : v ≤ t) : Ward (g:=g) j o y D i (charge j.s a h) v := by
  intro w paid present alive
  have cnt := future.distance.1.trans cap
  have warm := (warmCharge j.s a h).trans paid.1
  have aw := le_self_add.trans warm
  cases future with
  | old date mem whole =>
    apply R.run (by omega) aw paid.2 (vt.trans done)
    intro z date
    exact (R.tests.oldMember (j.protocol (Sprout.funds j)) (by omega)
      (warm.trans date.1) (date.2.trans vt) done mem whole).2
  | @child _ _ _ u z gift _ _ _ prev =>
    by_cases zw : z ≤ w
    · exact R.run (by omega) aw paid.2 (vt.trans done)
        (fun r e => (gift.kept _ ⟨zw.trans e.1,e.2.trans vt⟩).2)
    have idle := (gift.grant.issued (gift.kept _ ⟨le_rfl,gift.latest⟩).2
      (j.protocol (Sprout.funds j)).heal).1
    have ban (r) (ur : u ≤ r) (rz : r < z) :
        ¬Seventeen.member j.A (site j y D (i+1)) r := by
      unfold Seventeen.member
      change (j.A.F (j.A.h ((ray j.s y D).place (i+1)) r)).kind ≠ .member
      rw [gift.grant.2.2.2 _ ⟨ur,rz⟩,idle]
      decide
    have wu := lt_of_not_ge fun p => ban _ p (lt_of_not_ge zw) present.2
    have inside := ih cap (gift.prior.le.trans (gift.latest.trans done)) (by omega) prev
    have run (r : Time) (wr : w ≤ r) (rv : r ≤ v) (ru : r ≤ u) :=
      alive r ⟨wr,rv⟩ (fun y date => inside y ⟨paid.1.trans date.1,date.2.trans ru⟩)
    rcases le_total v u with k|k
    · exact run v paid.2 le_rfl k
    exact (ban u le_rfl gift.prior ((run u wu.le k le_rfl).live u ⟨wu.le,le_rfl⟩)).elim

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

