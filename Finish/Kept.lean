module

public import Finish.Ballot
public import Finish.Near

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.7, 20.2. A column that lives from the start of the period keeps the vote:
its clock stays within a colony's length of a protected column's clock, which never goes back. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.RecoveryWindow}
  {r : Fin 3} {i k : ℕ} {w T : Time} {s : Six.Schedule e} {p : Duet.Any.Record e r}

open WorkBand.Ballots

/-- After a pass, every living column is past that pass and before its turnover. -/
theorem after_pass (hp : Duet.Any.fitsSix e s r p) (yes : clear e i) (first : members j.r j.h e.y e.u)
    (on : k < j.s.Q) (life : MemberRun j.A (point j e.y k) e.u T) (top : T < s.summit)
    (date : w ∈ Set.Icc p.b T) : endAge j.s r ≤ heightAt j e.y k w ∧ heightAt j e.y k w < j.s.U-1 := by
  obtain ⟨paid,hot,bt,_⟩ := prepared hp yes
  have room := p.run.passage.room
  have oi : i < j.s.Q := lt_of_le_of_lt (Nat.le_add_right i _) (Nat.lt_of_succ_lt yes.1.2)
  have pivot : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have shore : 1000000000 ≤ i ∧ i+1000000000 < j.s.Q := by
    have h := yes.1
    unfold Stage.inside Curtain.radius at h
    omega
  have ub : e.u ≤ p.b := p.within.1.trans p.within.2.1.le
  have uw := ub.trans date.1
  have wσ := date.2.trans_lt top
  obtain ⟨c,uc,cw,short,row⟩ := s.above.base_row first (t:=w) ⟨uw,wσ.le⟩
  have big := compute j.s room
  have early : j.s.compute ≤ endAge j.s r := by
    have h := (roundRange j.s r room).1
    have q := (WorkBand.interval j.s r room).2.2.2
    unfold beginRound at h
    unfold endAge
    unfold Eval.unit at *
    omega
  -- the protected column at the end of the pass
  have from₀ : heightAt j e.y p.i p.b ≤ heightAt j e.y i p.b+(j.s.Q-1000000000) :=
    pitch_distance (s:=j.s) (n:=j.s.Q-1000000000)
      (p.run.passage.strip.rows p.b ⟨p.within.2.1.le,le_rfl⟩).2.1 oi _ pivot (by omega) (by omega)
  rw [p.late] at from₀
  have grown := Curtain.clock paid hot date.1 wσ.le
  -- the same column at the last whole row
  have ac : p.a ≤ c := by
    have gap : p.a+62000000*j.s.high < p.b := by
      rw [hp.2.1,hp.2.2.1]
      exact Gate.distant s.above (s.compute r).left (s.compute r).right (by
        have h := (WorkBand.interval j.s r room).2.2.2
        have size := (stages j.s).1
        unfold beginRound endRound
        unfold Eval.unit at *
        omega)
    have cw' := date.1.trans short
    have pos : 0 ≤ (j.s.high:ℝ) := NNReal.coe_nonneg _
    rify at gap cw' ⊢
    linarith only [gap,cw',pos]
  have ri := paid.1.during ac cw wσ.le
  have di := j.body_drift ri short (fun t h => paid.2.1 t ⟨ac.trans h.1,h.2.trans_lt wσ⟩)
  change heightAt j e.y i w ≤ heightAt j e.y i c+2*61000000+2 at di
  have hi := s.above.top row uc (cw.trans_lt wσ) oi
  have hk := s.above.top row uc (cw.trans_lt wσ) on
  have size := (stages j.s).1
  unfold endRound at from₀
  unfold endAge at early ⊢
  have near := pair_near (n:=j.s.Q-1000000000) row short ri (life.during uc cw date.2) oi on
    (by omega) (by omega) (by omega) (by omega)
  have lk := self_near (k:=k) short (life.during uc cw date.2) (by
    have := pitch_distance (s:=j.s) (n:=j.s.Q) row.2.1 on i oi (by omega) (by omega)
    change heightAt j e.y i c ≤ heightAt j e.y k c+j.s.Q at this
    omega) (by omega)
  omega

/-- **Every column that lives from the start keeps the votes of the row.** -/
theorem Upto.of_life (yes : clear e i) (first : members j.r j.h e.y e.u) (on : k < j.s.Q)
    (life : MemberRun j.A (point j e.y k) e.u T) (top : T < s.summit)
    (past : ∀ {r} {q : Duet.Any.Record e r}, Duet.Any.fitsSix e s r q → q.a ≤ T) : Upto s k T where
  on := on
  life {r q} hq := life.during q.within.1 (past hq) le_rfl
  below {r q} hq w hw := by
    rcases le_total w q.b with before|after
    · have row := q.run.passage.strip.rows w ⟨hw.1,before⟩
      have := s.above.top row (q.within.1.trans hw.1) (hw.2.trans_lt top) on
      omega
    exact (after_pass hq yes first on life top ⟨after,hw.2⟩).2
  cool {r q} hq w hw := (after_pass hq yes first on life top hw).1

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove.Upto.of_life
