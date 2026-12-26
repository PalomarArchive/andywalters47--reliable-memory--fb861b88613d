module

public import Wait.Between

/-! CLAUDE_1, 22 December 2026. §15.4 → §17.5. The members on either side of a
single strike survive it. They exclude old strays 60 million dwells later at
every site, unless the strike falls within ten thousand ages of the cut. -/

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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T : Time}
    {i k n m : ℕ}

/-- The general price: 533 dwells for each site between the member and the stray. -/
theorem stray_at (dry : j.clearBand o d E) (early : d+12*j.s.high ≤ z)
    (_ : n < j.s.Q) (on : k < j.s.Q) (mem : belonging j.A o (pitch j o k) z)
    (close : k ≤ n+100000 ∧ n ≤ k+100000)
    (after : z+53300000*j.s.high ≤ v) (near : v ≤ z+1000000*halfRead j.s) (done : v ≤ E)
    (base : Twelve.colony (pitch j o n) (atCell j.A ⟨pitch j o n,v⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨pitch j o n,v⟩) (15000000*j.s.Q) := by
  intro old
  have pos := Damage.positive j.s
  have wide := Span.wide j
  obtain ⟨a,aa⟩ := exists_add_of_le (show 2*j.s.high ≤ z by
    rify at early pos ⊢; linarith only [early,pos,NNReal.coe_nonneg d])
  have da : d+10*j.s.high ≤ a := by
    rify at early aa ⊢; linarith only [early,aa]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*halfRead j.s
    rify at aa near wide pos ⊢; linarith only [aa,near,wide,pos]
  have floor : 2*j.s.high ≤ a := by
    rify at da pos ⊢; linarith only [da,pos,NNReal.coe_nonneg d]
  have scan : PaidRow (g:=g) j o a v := (Damage.checked_from dry).paid da done floor span
  have past : a+j.s.high < z := by
    rify at aa pos ⊢; linarith only [aa,pos]
  let x := pitch j o n
  let f := Locus.residue j.A x v
  have here : innerAddr j.s f := (located x _).1
  have eq : f = (n:ℤ) := by
    have q : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    have h : x-f*j.s.B = o := base
    have g : x = o+(n:ℤ)*j.s.B := rfl
    rw [g] at h
    have : ((n:ℤ)-f)*j.s.B = 0 := by linarith only [h]
    rcases mul_eq_zero.mp this with h|h
    · linarith only [h]
    · exact absurd h q.ne'
  obtain ⟨i,dir,e⟩ := signed_reach f k
  have path : Locus.Approach j.A o x (Nineteen.place j.s o k) v dir i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*j.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr j.s (f+(i:ℤ)*sign dir)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ 100000 := by
    rw [eq] at e
    cases dir <;> simp [sign] at e <;> omega
  have inspected : Sight j.A (Nineteen.place j.s o k) dir i a v := by
    intro n' low
    have inside : innerAddr j.s ((k:ℤ)-(n':ℤ)*sign dir) := by
      unfold innerAddr at here ⊢
      cases dir <;> simp [sign] at e ⊢ <;> omega
    have z := scan.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have qbig := stockWidth j
  have room : 15000000*j.s.Q+1203*i+15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have date : z+oldLag j.s i ≤ v := by
    refine le_trans (add_le_add_right ?_ _) after
    unfold oldLag
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i*533 ≤ 53300000 by omega)) zero_le
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed j) (j.table (Sprout.funds j))
    j.orders (realClock j) (actualPurge j) inspected scan.span path old room past date le_rfl
  exact (bank.1 z past le_rfl).1.former mem.2

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.stray_at
