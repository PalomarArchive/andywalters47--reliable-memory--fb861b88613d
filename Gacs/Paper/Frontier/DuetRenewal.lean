module

public import Gacs.Paper.Frontier.DuetRenewalGoal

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

theorem Edition.slice (e : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 530) :
    Slices j.A o x true (a+3000*(j.s.Q:Time)*j.s.high) t ∧ belonging j.A o x t := by
  have left := e.left
  have right := e.right
  obtain ⟨z,d,rfl⟩ := near
  have paid := abs_le.mp d
  let l := ((i:ℤ)+z).toNat
  have cast : (l:ℤ) = (i:ℤ)+z := by unfold l;omega
  have same : pitch j o i+z*j.s.B = pitch j o l := by
    unfold pitch Nineteen.place
    rw [cast];ring
  have on : l < j.s.Q := by unfold Twelve.center at right;omega
  have col : sector j.s o (pitch j o i + z*j.s.B) true := by
    rw [same]
    refine ⟨(l:ℤ),rfl,⟨by omega,by omega⟩,?_⟩
    simp only [ite_true];omega
  constructor
  · intro u v early order stop span
    have look (k : ℕ) (small : k ≤ 120) :=
      e.stretch.sc _ (Ridge.extend (j:=j) (n:=700) (x:=pitch j o i+z*j.s.B)
        (h:=530) ⟨z,d,rfl⟩ (Ridge.inward (j:=j) (D:=true) small) (by decide))
    have start : a ≤ u := le_self_add.trans early
    refine ⟨col,order,span,?_,?_,?_⟩
    · intro k small
      exact sectionOf (j:=j) (look k small).1 start stop
    · intro k small τ range
      exact (look k small).2.1 τ ⟨start.trans range.1,range.2.trans stop⟩
    intro k small τ range y base old
    exact e.threshold y
      (Ridge.extend (j:=j) (n:=700) (x:=pitch j o i+z*j.s.B)
        (h:=530) ⟨z,d,rfl⟩ (Ridge.inward (j:=j) (D:=true) small) (by decide)) τ ((early.trans le_self_add).trans range.1)
      (range.2.trans stop) base old
  rw [same]
  exact Sprout.stamped e.row on

theorem renewal : Renewal := by
  intro g j o x i a w t q ed near prior endAt
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 44100*j.s.high ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast reach_modulus j.s) zero_le
  unfold reachSpan at prior
  rw [mul_assoc] at prior
  change a+10000000*M < q at prior
  obtain ⟨h,hh⟩ := exists_add_of_le (show 5000000000*j.s.high ≤ q by
    rify at high wide prior ⊢;linarith only [high,wide,prior,NNReal.coe_nonneg a])
  have after : a+3000*(j.s.Q:Time)*j.s.high ≤ h := by
    rw [mul_assoc];change a+3000*M ≤ h
    rify at high wide prior hh ⊢;linarith only [high,wide,prior,hh]
  have room : h+4000000000*j.s.high ≤ t := by
    apply le_trans _ endAt
    rify at high hh ⊢;linarith only [high,hh]
  obtain ⟨scan,final⟩ := ed.slice near
  obtain ⟨u,start,stop,yes⟩ := scan.earlier (j.slice_bound (Sprout.funds j)) final after room
  have low := ed.low
  rw [mul_assoc] at low
  change w ≤ a+500*M at low
  refine ⟨u,?_,?_,?_,yes⟩
  · rify at wide high prior hh low start ⊢;linarith only [wide,high,prior,hh,low,start]
  · rify at high hh stop ⊢;linarith only [high,hh,stop]
  rw [hh,add_comm];exact add_le_add_left start.le _

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

