module

public import Sound23.Sea
public import Sound23.Side
public import Wait.Through

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w w₀ d d₀ l s z E E₀ T A o' p q r : Time}
    {i k n m N M K : ℕ}

private theorem blocksWindow (Q : ℕ) (big : 100000000000000000000000000000000 ≤ Q) :
    ∃ n : ℕ, 2*Q+30000000100 ≤ n*131000000 ∧ 65*(n*1000000) ≤ Q+19500000000 := by
  have h := Nat.div_add_mod Q 65000000
  have m := Nat.mod_lt Q (show 0 < 65000000 by decide)
  obtain ⟨q,hq⟩ : ∃ q, q = Q/65000000 := ⟨_,rfl⟩
  rw [←hq] at h
  obtain ⟨c,hc⟩ : ∃ c : ℕ, c = 300 := ⟨_,rfl⟩
  refine ⟨q+c,?_,?_⟩
  · rw [Nat.add_mul]; omega
  rw [Nat.add_mul]; omega

/-- **Through the strike.** A site away from the strike that is warm at N was a warm member at the
last full row E₀ before the strike, and hardly younger. -/
theorem throughWindow {e : LocalWindow j} (band : j.protectedBand e.y e.a o' e.v)
    (hit : j.strike e.y o' e.v X c) (oa : o'+5*j.s.high ≤ a)
    (before : Spent (g:=g) j e.y a E₀) (row : cohort j.r j.h e.y E₀)
    (aE : a+20000000000*j.s.high ≤ E₀)
    (f : Strip j e.y u (u+200000*j.s.high) E) (Ev : E ≤ e.v)
    (Eu : E₀ ≤ u) (uE : u ≤ E₀+3*halfRead j.s) (uN : u ≤ (N:Time)) (NE : (N:Time) ≤ E)
    (near : (N:Time) ≤ E₀+2*halfRead j.s+30000000100*j.s.high)
    (inside : Dusk.Bulk j.s i) (far : 460*(j.s.B:ℤ) ≤ |X-pitch j e.y i|)
    (warm : heated j e.y N i) (up : j.s.Q < 7*posAge j (pitch j e.y i) N) :
    belonging j.A e.y (pitch j e.y i) E₀ ∧
      posAge j (pitch j e.y i) E₀ ≤ posAge j (pitch j e.y i) N ∧
      65*posAge j (pitch j e.y i) N ≤ 65*posAge j (pitch j e.y i) E₀+j.s.Q+19500000000 := by
  have wide := Debit.broadWidth j
  have pos := Damage.positive j.s
  have half := Span.wide j
  obtain ⟨m,lo,hi,dir,rfl⟩ := (bulk inside).position
  have aE' : a ≤ E₀ := le_self_add.trans aE
  have ed : Phase.Flank.Side j e.y dir m a E := by
    refine side_of_hit_window band hit oa Ev lo hi far f.row ?_
    intro k on off z date home old
    rcases le_total z E₀ with h|h
    · exact before z ⟨date.1,h⟩ _ home old
    rcases le_total (u+200000*j.s.high) z with h'|h'
    · exact f.spent z ⟨h',date.2⟩ _ home old
    obtain ⟨l,ll⟩ := exists_add_of_le (show 2*j.s.high ≤ E₀ by
      rify at aE pos ⊢; linarith only [aE,pos,NNReal.coe_nonneg a])
    rw [add_comm] at ll
    have base : o'+2*j.s.high ≤ l := by
      rify at oa aE ll pos ⊢; linarith only [oa,aE,ll,pos]
    have floor : 2*j.s.high ≤ l := le_add_self.trans base
    have quiet := hit_columns_at band hit base (date.2.trans Ev) k on off
    have col := j.quiet_column quiet floor
    have past : l+j.s.high < E₀ := by
      rify at ll pos ⊢; linarith only [ll,pos]
    have seen := j.quiet_see quiet floor (le_self_add.trans past.le) h
    have span : z ≤ l+reachSpan j.s := by
      unfold reachSpan
      rw [mul_assoc]
      change _ ≤ l+10000000*halfRead j.s
      rify at h' uE ll half pos ⊢; linarith only [h',uE,ll,half,pos]
    have was := col.old_role (j.table (funds j)) j.orders span old (by
      change 15000000*j.s.Q ≤ 6*attribUnits*j.s.Q+3*delta+3
      rw [show attribUnits = 846302829 by decide]
      omega) past h seen
    exact was.2 (row.2 k on).2
  obtain ⟨n,pay,cheap⟩ := blocksWindow j.s.Q wide
  have hot := warm.2
  change _ ≤ 8*min (posAge j (Phase.Flank.P j e.y dir m) N)
    (j.s.U-posAge j (Phase.Flank.P j e.y dir m) N) at hot
  change j.s.Q < 7*posAge j (Phase.Flank.P j e.y dir m) N at up
  have pay' : (2*j.s.Q+30000000100:Time)*j.s.high ≤ ((n:Time)*131000000)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast pay) zero_le
  have got := side_back ed n aE (Eu.trans uN) NE (by
    unfold Pace.block
    unfold halfRead at near
    rify at near pay' ⊢; linarith only [near,pay']) warm.1 (by omega) (by omega)
  exact ⟨got.1,got.2.1,by
    have := got.2.2
    change posAge j (pitch j e.y (Spine.edge j.s dir m)) N ≤
      posAge j (pitch j e.y (Spine.edge j.s dir m)) E₀+n*1000000 at this
    omega⟩



end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
