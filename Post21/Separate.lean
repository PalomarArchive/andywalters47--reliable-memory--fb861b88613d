module

public import Post21.Across

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
open Live.Desk Stage.Doom WorkBand.Loading WorkBand.Loading.Adj Stage.RecoveryWindow Spread Impact
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c : Time} {l : Fin 3} {m : ℕ} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

theorem Prefix.separate (window : Prefix j o c z v u p)
    (cluster : Cluster j o c t X z) (endAt : z+1000*j.s.high ≤ t)
    (mark : Cradle.Splice.Mark j o (z+1000*j.s.high) dye (12000*j.s.Q))
    (pre : Ink (g:=g) j o v u dye) :
    ∃ l m : Fin 3, l ≠ m ∧ ∀ h, h = l ∨ h = m →
      BeforeCut (g:=g) j o u h ∨ AfterCut (g:=g) j o z h := by
  refine separatedWindows ?_
  have pos := Impact.positive j
  have warm := window.warm
  have pay := window.pay
  have span := window.span
  have past : v+j.s.high < u := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm
  have space : u+20*j.s.high ≤ z := by
    rw [←pay]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have before : u ≤ z+1000*j.s.high := le_self_add.trans (space.trans le_self_add)
  have earlier (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o v u := by
    have paid : Splice.Survey j o v u := window.window.survey le_self_add
      (window.paid.trans ((le_self_add.trans past.le).trans le_self_add)) window.floor (before.trans span)
    obtain ⟨col,seen⟩ := paid.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
    exact ⟨(pre i site).1,col,seen,before.trans span⟩
  have vz : v ≤ z := (le_self_add.trans past.le).trans (le_self_add.trans pay.le)
  have paid := postBank cluster endAt (a:=z+20*j.s.high) le_rfl
    (span.trans (add_le_add_left (vz.trans le_self_add) _))
  have later (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o (z+20*j.s.high) (z+1000*j.s.high) := by
    have view := paid.check i site (pitch j o i) (by simp)
    exact ⟨(flow mark site paid.span view).1,view.1,view.2,paid.span⟩
  obtain ⟨i,site,safe,_,_⟩ := shortBridge (g:=g) j o X 0 (by have := stockWidth j;omega)
  have clean := window.remote cluster endAt site safe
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


end
end Gacs.Paper.Frontier.Cradle.Glass.Post
