module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactAcross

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

theorem separated (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (floor : 2*j.s.high ≤ v) (warm : v+267*j.s.high < u)
    (pay : u+40000*j.s.high = z)
    (span : z+1000*j.s.high ≤ v+reachSpan j.s) (endAt : z+1000*j.s.high ≤ t)
    (mark : Cradle.Splice.Mark j o (z+1000*j.s.high) dye (12000*j.s.Q))
    (pre : Ink (g:=g) j o v u dye) :
    ∃ l m : Fin 3, l ≠ m ∧ ∀ h, h = l ∨ h = m →
      BeforeCut (g:=g) j o u h ∨ AfterCut (g:=g) j o z h := by
  refine separatedWindows ?_
  have pos := positive j
  have past : v+j.s.high < u := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm
  have space : u+20*j.s.high ≤ z := by
    rw [←pay]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have before : u ≤ z+1000*j.s.high := le_self_add.trans (space.trans le_self_add)
  have earlier (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o v u := by
    obtain ⟨col,seen⟩ := sideColumn birth hit floor (before.trans endAt) i site (.inl space)
    exact ⟨(pre i site).1,col,seen,before.trans span⟩
  have vz : v ≤ z := (le_self_add.trans past.le).trans (le_self_add.trans pay.le)
  have paid := post birth hit endAt (a:=z+20*j.s.high) le_rfl
    (span.trans (add_le_add_left (vz.trans le_self_add) _))
  have later (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o (z+20*j.s.high) (z+1000*j.s.high) := by
    have view := paid.check i site (pitch j o i) (by simp)
    exact ⟨(flow mark site paid.span view).1,view.1,view.2,paid.span⟩
  obtain ⟨i,site,safe,_,_⟩ := shortBridge (g:=g) j o y 0 (by have := stockWidth j;omega)
  have clean := sideColumn birth hit floor endAt i site (.inr safe)
  have used := flow mark site span clean
  have watch : Cradle.Splice.Watched j (pitch j o i) o v (z+1000*j.s.high) :=
    ⟨used.1,clean.1,clean.2,span⟩
  have postWarm : z+20*j.s.high+267*j.s.high < z+288*j.s.high := by
    rify at pos ⊢;linarith only [pos]
  have last : z+288*j.s.high ≤ z+1000*j.s.high :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have price := inGap watch past pay last
  intro n loc m first
  have back := neighboursBound earlier warm le_rfl i m site first
  have forward := neighboursBound later postWarm last n i loc site
  omega

theorem joinedSheet (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (stop : w ≤ t) (start : z+1000*j.s.high ≤ w)
    (line : MatureLine (g:=g) j o (z+1000*j.s.high) w dye) :
    ∀ p ∈ Set.Icc (z+288*j.s.high) w, Cradle.Splice.Mark j o p dye (lossJ j.s) := by
  intro p date
  rcases le_total p (z+1000*j.s.high) with prev|late
  · have pos := positive j
    have paid := post birth hit (start.trans stop) (a:=z+20*j.s.high) le_rfl
      (le_trans (add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
        (add_le_add_right (shortSpan j) _))
    have warm : z+20*j.s.high+267*j.s.high < z+288*j.s.high := by
      rify at pos ⊢;linarith only [pos]
    exact (backMark paid (line _ ⟨le_rfl,start⟩) (warm.trans_le date.1) prev).1
  intro i site
  obtain ⟨m,addr,col⟩ := line _ ⟨late,date.2⟩ i site
  have fee : 12000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

