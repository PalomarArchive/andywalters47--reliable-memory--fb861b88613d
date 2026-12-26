module

public import Ports.Rechecks
public import Ports.Sides

/-! CLAUDE_1, 24 December 2026. §§8.4, 17.2, 20.2. **A neighbour rewrites its lanes at most twice while the receiver listens.** On a
clean stretch one side meets the turning ages of one recheck in at most one of the separated dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open WorkBand.Cycle
open WorkBand (heightAt)
open Gacs.Paper.Uniform.Live (margin)
open WorkBand.Cycle.Shelter.Duet.Any (Turning)
variable {g : Goal} {j : MachineStage g} {o p x : ℤ} {a b c d s t u v w T : Time} {i k n : ℕ} {h : Fin 6} {side : Bool}

/-- A row that is ready throughout is a clean whole row. -/
theorem ready_strip (dry : j.clearBand o d T) (da : d+j.s.high ≤ a) (two : a+2*j.s.high ≤ b) (bT : b ≤ T)
    (ready : ∀ t ∈ Set.Icc a b, Ready j o t) : j.BodyStrip o a b (j.s.Q/2) := by
  have L := large j
  have wide := Debit.broadWidth j
  have on : j.s.Q/2 < j.s.Q := by omega
  obtain ⟨_,_,s3,s4⟩ := shares j
  have gate (t) (ht : t ∈ Set.Icc a b) : (stateRow j.r j.h o t (j.s.Q/2)).age.val+margin j.s ≤ j.s.process := by
    have := (ready t ht).2 _ on
    simp only [Uniform.Live.safe,decide_eq_true_eq] at this
    exact this.2
  have ab : a ≤ b := le_self_add.trans two
  rcases body_from (dry_to dry bT) da two (fun v dv => (ready v ⟨dv.1,dv.2.trans two⟩).1) (by
    have := gate a ⟨le_rfl,ab⟩
    unfold openAge; omega) with body|⟨h,ah,hb,_,high⟩
  · exact body
  refine absurd ?_ high
  have := gate h ⟨ah.le,hb⟩
  unfold belowAt
  omega

/-- **One recheck, one date.** -/
theorem turn_once (nearO : Ten.nearSide j.s.next.B x side o) (nearP : Ten.nearSide j.s.next.B x side p)
    (dry : j.clearBand o d T) (da : d+j.s.high ≤ a) (at' : a+3000*j.s.high ≤ t) (tb : t ≤ b) (tu : t+1000*arc j.s ≤ u)
    (uT : u ≤ T) (short : 16*u ≤ 16*a+j.s.next.low) (ready : ∀ v ∈ Set.Icc a b, Ready j o v) (there : Ready j p u)
    (home : cohort j.r j.h x u) (oni : i < j.s.Q) (onk : k < j.s.Q)
    (one : Legal.ballot j.s h ≤ heightAt j o i t ∧
      heightAt j o i t < Legal.leave j.s h)
    (two : Legal.ballot j.s h ≤ heightAt j p k u ∧
      heightAt j p k u < Legal.leave j.s h) : False := by
  have L := large j
  have wide := Debit.broadWidth j
  have mid : j.s.Q/2 < j.s.Q := by omega
  obtain ⟨o1,half,big,_⟩ := arc_sizes j
  obtain ⟨s1,s2,s3,s4⟩ := shares j
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  rw [Legal.spanEnd] at one two
  obtain ⟨b1,b2⟩ := WorkBand.Cycle.Shelter.Duet.Any.ballot_low j h (shares j).2.2.1
  generalize Legal.ballot j.s h = B at *
  have ab : a ≤ b := (le_self_add.trans at').trans tb
  have tT : t ≤ T := (le_self_add.trans tu).trans uT
  have two' : a+2*j.s.high ≤ t := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans at'
  have near (y : ℤ) (m : ℕ) (v : Time) (row : members j.r j.h y v) (on : m < j.s.Q) :
      heightAt j y m v ≤ heightAt j y (j.s.Q/2) v+j.s.Q ∧ heightAt j y (j.s.Q/2) v ≤ heightAt j y m v+j.s.Q :=
    ⟨pitch_distance (n:=j.s.Q) row.2.1 mid _ on (by omega) (by omega),
      pitch_distance (n:=j.s.Q) row.2.1 on _ mid (by omega) (by omega)⟩
  have dt := near o i t (ready t ⟨le_self_add.trans at',tb⟩).1 oni
  have late : EarlyStrip.margin j a ≤ t := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans at'
  have tu' : t ≤ u := le_self_add.trans tu
  -- the row stands until `u`
  have body : j.BodyStrip o a u (j.s.Q/2) := by
    rcases body_from (dry_to dry uT) da (two'.trans tu') (fun v dv => (ready v ⟨dv.1,dv.2.trans (two'.trans tb)⟩).1) (by
      have := (ready a ⟨le_rfl,ab⟩).2 _ mid
      simp only [Uniform.Live.safe,decide_eq_true_eq] at this
      have := this.2
      unfold openAge; omega) with body|⟨e,ae,eu,body,high⟩
    · exact body
    exfalso
    unfold belowAt at high
    have te : t ≤ e := by
      by_contra! lt
      have := (ready e ⟨ae.le,lt.le.trans tb⟩).2 _ mid
      simp only [Uniform.Live.safe,decide_eq_true_eq] at this
      have := this.2
      omega
    obtain ⟨K,rise,time⟩ := body.climbs mid late te le_rfl
    obtain ⟨f,eq,le,_⟩ := next_dwells j
    have pos : 0 < j.s.low := (limits j.s).2.2.1
    have : 16*K ≤ f := by
      have s1 : 16*((K:Time)*j.s.low) ≤ (f:Time)*j.s.low := by
        rw [←eq]
        have t1 := time.trans eu
        have t2 := (le_self_add.trans at')
        rify at t1 t2 short ⊢
        linarith only [t1,t2,short]
      rw [←mul_assoc] at s1
      exact_mod_cast le_of_mul_le_mul_right s1 pos
    change 132*(stateRow j.r j.h o e (j.s.Q/2)).age.val ≤ 132*heightAt j o (j.s.Q/2) t+400+K at rise
    omega
  have rowO := body.rows u ⟨(le_self_add.trans at').trans tu',le_rfl⟩
  -- one colony on this side
  have same : p = o := by
    have rowP := there.1
    rcases lt_trichotomy p o with lt|eq|lt
    · exfalso
      have gap : p+(j.s.next.B:ℤ) ≤ o := separate_members j.r j.h j.ground.regular rowP.cohort rowO.cohort lt
      cases side <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at nearO nearP
      · have : o+(j.s.next.B:ℤ) ≤ x := separate_members j.r j.h j.ground.regular rowO.cohort home nearO.2; omega
      have : x+(j.s.next.B:ℤ) ≤ p := separate_members j.r j.h j.ground.regular home rowP.cohort nearP.1; omega
    · exact eq
    exfalso
    have gap : o+(j.s.next.B:ℤ) ≤ p := separate_members j.r j.h j.ground.regular rowO.cohort rowP.cohort lt
    cases side <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at nearO nearP
    · have : p+(j.s.next.B:ℤ) ≤ x := separate_members j.r j.h j.ground.regular rowP.cohort home nearP.2; omega
    have : x+(j.s.next.B:ℤ) ≤ o := separate_members j.r j.h j.ground.regular home rowO.cohort nearO.1; omega
  subst same
  have du := near p k u rowO onk
  have stop : stopAt j.s+shrinkAges*j.s.Q = j.s.U := by have := body.fund.fit; omega
  rw [show shrinkAges = 10200000000 from rfl] at stop
  have price := body.risen mid late (by change heightAt j p (j.s.Q/2) t ≤ _; omega) (by
    unfold halfRead at big half; rify at tu big half ⊢
    have := NNReal.coe_nonneg j.s.high
    nlinarith only [tu,big,half,this,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.s.Q) this]) le_rfl
  have nat : 1000*blindAges j.s+132*(j.s.U-(stateRow j.r j.h p u (j.s.Q/2)).age.val) ≤
      1900*j.s.Q+132*(j.s.U-(stateRow j.r j.h p t (j.s.Q/2)).age.val) := by
    have : ((1000*blindAges j.s+132*(j.s.U-(stateRow j.r j.h p u (j.s.Q/2)).age.val):ℕ):Time)*j.s.high ≤
        ((1900*j.s.Q+132*(j.s.U-(stateRow j.r j.h p t (j.s.Q/2)).age.val):ℕ):Time)*j.s.high := by
      unfold arc at tu
      push_cast at price ⊢
      rify at tu price ⊢
      nlinarith only [tu,price]
    exact_mod_cast le_of_mul_le_mul_right this H
  change 1000*blindAges j.s+132*(j.s.U-heightAt j p (j.s.Q/2) u) ≤ 1900*j.s.Q+132*(j.s.U-heightAt j p (j.s.Q/2) t) at nat
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.turn_once
