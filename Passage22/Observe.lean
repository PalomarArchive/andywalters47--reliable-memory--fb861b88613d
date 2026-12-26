module

public import Passage22.Call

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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

/-- The latest live switch is strictly less than one dwell behind
the reading. This also handles visits after a long vacancy. -/
theorem latest (dry : j.clearBand o a b) (deep : a+2*j.s.high < v)
    (stop : v ≤ b) (res : resident j.r j.h o ⟨x,v⟩) :
    ∃ r, r ≤ v ∧ switch j.h x r ∧ j.h x v = j.h x r ∧ v < r+j.s.high := by
  have size := deep
  rw [two_mul,←add_assoc] at size
  obtain ⟨_,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view dry _ _ deep.not_ge stop res) res.1 (le_add_self.trans size.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  exact ⟨s,sv,sw,eq,rem.trans_le (add_le_add_left (last _ lt stamp) _)⟩

theorem observe (dry : j.clearBand o a b) (deep : a+2*j.s.high < v)
    (stop : v ≤ b) (res : resident j.r j.h o ⟨x,v⟩) (sw : switch j.h x v) :
    ∃ r u, switch j.h x r ∧ Seven.nextSwitch j.h x r v ∧ v ≤ r+j.s.high ∧
      j.h x u = j.h x r ∧ r ≤ u ∧ u+j.s.low/4 ≤ v ∧ PhysicalRead j.A x u v := by
  obtain ⟨r,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt deep) sw
  obtain ⟨here,lag,_⟩ := j.late_prior dry deep.not_ge stop res next
  obtain ⟨_,guard⟩ := j.clear_view dry _ _ deep.not_ge stop res v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  obtain ⟨u,wu,un,lim,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next here guard
  have early : u < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
  refine ⟨r,u,stamp,next,lag,eq,wu.le,un,early,lim,hit,fun _ d z =>
    (throughout j.ground.regular.right next (wu.le.trans d) z).trans eq.symm,?_⟩
  exact fun q p z h => z.not_ge (next.2.2 q (wu.trans p) h)

def Initial (j : MachineStage g) (o : ℤ) (a s : Time) :=
  ∀ x v k, start j.s s ≤ v → v ≤ EarlyStrip.margin j (start j.s s) →
    v ≤ s+2*length j.s → j.liftOK o a ⟨x,v⟩ k →
      j.liftPrice (pay j o s v) ⟨x,v⟩ k (j.calls x v)

namespace Coast
variable (f : Coast j o d w t s)
include f

theorem dryThrough : j.clearBand o (start j.s s) (s+2*length j.s) :=
  f.toStrip.subdry (le_self_add.trans (f.first.trans le_self_add)) (le_self_add.trans f.tail)

theorem consult (base : Initial j o a s) (lo : start j.s s ≤ v) (hi : v ≤ s+2*length j.s)
    (now : j.liftOK o a ⟨x,v⟩ k)
    (seen : ∀ r, start j.s s ≤ r → r ≤ v → switch j.h x r →
      j.liftOK o a ⟨x,r⟩ k → j.liftPrice (pay j o s r) ⟨x,r⟩ k (j.calls x r)) :
    j.liftPrice (pay j o s v) ⟨x,v⟩ k 0 := by
  by_cases h : v ≤ EarlyStrip.margin j (start j.s s)
  · exact j.lift_read now rfl le_rfl le_self_add (fun ok => base x v k lo h hi ok)
  have deep := lt_of_not_ge (EarlyStrip.deep (lt_of_not_ge h))
  obtain ⟨r,rv,sw,eq,near⟩ := latest f.dryThrough deep hi now.1
  have before : start j.s s ≤ r := le_self_add.trans (EarlyStrip.old (lt_of_not_ge h) near.le).le
  exact j.lift_raise (j.lift_read now eq rv near.le (seen r before rv sw)) (pay_mono j o s rv)

theorem carry (as₀ : a ≤ s) (base : Initial j o a s)
    (lo : start j.s s ≤ v) (hi : v ≤ s+2*length j.s) (sw : switch j.h x v)
    (now : j.liftOK o a ⟨x,v⟩ k) :
    j.liftPrice (pay j o s v) ⟨x,v⟩ k (j.calls x v) := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x k with
  | ind n ih =>
    rcases le_or_gt (n:Time) (EarlyStrip.margin j (start j.s s)) with small|late
    · exact base x n k lo small hi now
    have deep := lt_of_not_ge (EarlyStrip.deep late)
    obtain ⟨r,u,stamp,next,lag,same,ru,un,hit⟩ := observe f.dryThrough deep hi now.1 sw
    have before : start j.s s ≤ r := le_self_add.trans (EarlyStrip.old late lag).le
    have prev (y : ℤ) (m : Time) (l : ℕ) (first : start j.s s ≤ m) (short : m < n)
        (h : switch j.h y m) (p : j.liftOK o a ⟨y,m⟩ l) :
        j.liftPrice (pay j o s m) ⟨y,m⟩ l (j.calls y m) := by
      obtain ⟨i,rfl⟩ := switches_integer j.gridline h
      exact ih i (by exact_mod_cast short) first (short.le.trans hi) h p
    refine f.call lo hi stamp next before lag same ru un hit now
      (as₀.trans_lt ((le_self_add.trans (before.trans ru)).trans_lt hit.before))
      (fun l => prev x r l before next.1 stamp) ?_
    intro y l ok
    exact f.consult base (before.trans ru) (hit.before.le.trans hi) ok
      (fun m l₀ h => prev y m l l₀ (h.trans_lt hit.before))

theorem balance (as₀ : a ≤ s) (base : Initial j o a s)
    (lo : start j.s s ≤ v) (hi : v ≤ s+2*length j.s) (now : j.liftOK o a ⟨x,v⟩ k) :
    j.liftPrice (pay j o s v) ⟨x,v⟩ k 0 :=
  f.consult base lo hi now (fun _ l h => f.carry as₀ base l (h.trans hi))

end Coast

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
