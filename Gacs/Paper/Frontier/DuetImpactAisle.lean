module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactMissing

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

theorem Poll.cut (P : Poll (g:=g) j o z q a w dye) :
    q+1 ≤ a+2*j.s.high+3000*(j.s.Q:Time)*j.s.high := by
  have warm := P.warm
  have recent := P.recent
  have hi := oneHigh j
  have qa := width j
  rw [mul_assoc] at warm recent ⊢
  rify at warm recent hi qa ⊢;linarith only [warm,recent,hi,qa]

theorem Poll.aisle (P : Poll (g:=g) j o z q a w dye)
    (clear : FirstShield (g:=g) j o t scar) (peak : Peak (g:=g) j o t q i n)
    (f : Scalar.Symbols j.s) (away : Twenty.outside scar f.val)
    (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :
    Aisle (g:=g) j o (pitch j o (Caller.offset j.s f k)) (a+2*j.s.high) w t := by
  have stopW : w ≤ t := le_self_add.trans (P.paid.trans peak.date)
  have ready := P.warmAt
  have voted := P.vote
  have floor := P.floor
  have start₀ : a+3*j.s.high < w := (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 267) zero_le) _).trans_lt ready
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have early : a+j.s.high < a+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact lt_add_of_pos_right _ pos
  have start : a+2*j.s.high+j.s.high < w := by
    rw [add_assoc,←add_one_mul,show (2:Time)+1=3 by norm_num]
    exact start₀
  have mark (q : Time) (range : q ∈ Set.Icc (a+2*j.s.high) w) :
      Cradle.Splice.Mark j o q dye (lossJ j.s) := by
    intro k site
    have high := (voted k site).1
    have old := high.1 q (early.trans_le range.1) range.2
    exact ⟨old.1,old.2.1,high.2 q (early.trans_le range.1) range.2⟩

  have limit : q+1 ≤ a+2*j.s.high+reachSpan j.s :=
    P.cut.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le))
  let i := Caller.offset j.s f k
  have mid : Stage.inside j.s i Curtain.radius := (clear.2 f away k).1
  have safe : j.cleanStrip o i Curtain.radius 0 t := (clear.2 f away k).2
  have wide : a+2*j.s.high+4*j.s.high ≤ w := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ready.le
  refine ⟨start,stopW,fun x near u done base old =>
    (lt_of_not_ge (fun h => peak.missing (protectedSide clear f away k)
      near h done base old)).le.trans limit,?_,⟨dye,wide,dyedAt mid mark⟩⟩
  rintro x ⟨e,small,rfl⟩
  have buffer : 703 ≤ Curtain.radius := by decide
  unfold Stage.inside at mid
  rw [abs_le] at small
  let l := ((i:ℤ)+e).toNat
  have cast : (l:ℤ) = (i:ℤ)+e := by unfold l;omega
  have eq : pitch j o i + e*j.s.B = pitch j o l := by
    unfold pitch Nineteen.place
    rw [cast]
    ring
  change Seventeen.Locus.Column j.A (pitch j o i + e*j.s.B) (a+2*j.s.high) t ∧ _
  rw [eq]
  have side : Stage.inside j.s l 1 := by unfold Stage.inside;omega
  have clean : j.cleanStrip o l 1 0 t := by
    intro h within
    apply safe h
    unfold Stage.around at *
    omega
  obtain ⟨c,seen⟩ := localClean (j:=j) side clean (floor.trans le_self_add) le_rfl
  have site : l < j.s.Q := by unfold Stage.inside at side;omega
  exact ⟨c,seen,fun q h => (mark q h l site).1.live,
    (mark w ⟨le_self_add.trans start.le,le_rfl⟩ l site).2.1⟩

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

