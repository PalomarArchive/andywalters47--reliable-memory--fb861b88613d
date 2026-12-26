module

public import Ports.Filled

/-! commonLatch on the joint tree, 24 Dec. **An old word, for a strike in the band of the colony or none.** Band twins
of `Ports.Late.clean_before` and `Ports.Late.late_word` (CLAUDE_1's proofs): the hit lies in the padded window of the
guarded centre and in the band of the colony itself. `late_word_dry`: the same with the clean stretches given. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage Gacs.Paper.Frontier.Start.LiftSlot
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x y : ℤ} {a b c d p t u v₀ : Time} {scar : Fin 2 → ℕ}

/-- One late strike in the padded window of a wide guard and in the band of the colony leaves that band clean for
five dwells before it. Band twin of `clean_before`. -/
theorem clean_before_band {q : j.RecoveryWindow} (wide : Twenty.guarded j.r j.h x a true)
    (hit : hitAt j.s j.L j.h x a true y v₀) (band : Stage.reach j q.y y)
    (old : 4*q.u+9*j.s.next.high < 4*v₀) (lo : v₀+3*j.s.high ≤ d+5*j.s.next.high) : j.clearBand q.y d q.u := by
  obtain ⟨one,half,next⟩ := sizes j
  intro z near w l r bad
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have grip : |y-z| < Ten.grip (j.s.next.B:ℤ) := by
    unfold Stage.reach at near band
    unfold Ten.grip
    rw [abs_lt]
    omega
  have narrow := (Any.lone_near wide hit grip
    (by rify at lo l ⊢; linarith only [lo,l]) (by rify at r old half one next ⊢; linarith only [r,old,half,one,next,NNReal.coe_nonneg v₀,NNReal.coe_nonneg q.u]) bad).2
  have := (abs_lt.mp narrow).2
  rify at r old half one next this
  linarith only [r,old,half,one,next,this]

/-- **An old word is a codeword**, off any mask that covers the window; the late strike lies in the padded window
and in the band of the colony. Band twin of `late_word`. -/
theorem late_word_band (init : j.startBirth) {q : j.RecoveryWindow} (wide : Twenty.guarded j.r j.h x a true)
    (hit : hitAt j.s j.L j.h x a true y v₀) (band : Stage.reach j q.y y) (cov : Curtain.Covers q scar)
    (s : Six.Schedule q) (cap : captures j.r j.h q.y q.u) (old : 4*q.u+9*j.s.next.high < 4*v₀)
    (tight : a+1000000000000000000000000000000000000000*halfRead j.s ≤ q.u+j.s.next.high) :
    ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
  obtain ⟨one,half,next⟩ := sizes j
  have Z := NNReal.coe_nonneg (halfRead j.s)
  have act : v₀ ≤ a+3*j.s.next.high := hit.2.1.2
  have spell (dye : Bool) (ink : Duet.Letters (g:=g) j q.y q.u dye (fun _ => 0)) :
      ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) :=
    ⟨asleep j.s dye,Any.asleep_clean j dye,
      Any.Spells.ofRails fun f away k => ink f (fun l => cov.1 ▸ away 0) k⟩
  have finish {d c : Time} (dry : j.clearBand q.y d q.u) (dc : d+1000000000000*j.s.high ≤ c) (cu : c < q.u)
      (first : captures j.r j.h q.y c) (lead : q.u ≤ c+2*j.s.next.high) :
      ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
    rcases captured_before init cap first cu dry dc lead with previous|⟨dye,ink⟩
    · obtain ⟨w,z,b,cut⟩ := cut_within cap s dry first cu dc previous
      obtain ⟨x,b,_,live,_,word⟩ := cut.existing init cov s cap
      exact ⟨_,fun gone => (live gone).elim,word⟩
    exact spell dye ink
  rcases le_total (j.s.next.high+100000000000000000000000000000000000000*halfRead j.s) q.u with late|early
  · obtain ⟨d,hd⟩ : ∃ d, d+(j.s.next.high+100000000000000000000000000000000000000*halfRead j.s) = q.u :=
      ⟨_,tsub_add_cancel_of_le late⟩
    have dry : j.clearBand q.y d q.u := clean_before_band wide hit band old (by
      rify at hd act tight half one ⊢; linarith only [hd,act,tight,half,one,Z])
    rcases clean_capture init cap dry (by rw [add_assoc]; exact hd.le) with ⟨dye,ink⟩|⟨c,dc,cu,first⟩
    · exact spell dye ink
    refine finish dry dc cu first ?_
    rify at hd dc next one ⊢; linarith only [hd,dc,next,one,Z]
  have dry : j.clearBand q.y 0 q.u := clean_before_band wide hit band old (by
    rify at early act tight half one ⊢; linarith only [early,act,tight,half,one,Z])
  rcases dawn_capture init cap dry with ⟨dye,ink⟩|⟨c,dc,cu,first⟩
  · exact spell dye ink
  refine finish dry dc cu first ?_
  rify at early next ⊢; linarith only [early,next,Z,NNReal.coe_nonneg c]

/-- **An old word is a codeword**, off any mask that covers the window; the band of the colony is not hit at all,
its clean stretches being given. Twin of `late_word` with what its two `clean_before` calls produce as hypothesis. -/
theorem late_word_dry (init : j.startBirth) {q : j.RecoveryWindow} (act : v₀ ≤ a+3*j.s.next.high)
    (dry : ∀ d, v₀+3*j.s.high ≤ d+5*j.s.next.high → j.clearBand q.y d q.u) (cov : Curtain.Covers q scar)
    (s : Six.Schedule q) (cap : captures j.r j.h q.y q.u)
    (tight : a+1000000000000000000000000000000000000000*halfRead j.s ≤ q.u+j.s.next.high) :
    ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
  obtain ⟨one,half,next⟩ := sizes j
  have Z := NNReal.coe_nonneg (halfRead j.s)
  have spell (dye : Bool) (ink : Duet.Letters (g:=g) j q.y q.u dye (fun _ => 0)) :
      ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) :=
    ⟨asleep j.s dye,Any.asleep_clean j dye,
      Any.Spells.ofRails fun f away k => ink f (fun l => cov.1 ▸ away 0) k⟩
  have finish {d c : Time} (dry : j.clearBand q.y d q.u) (dc : d+1000000000000*j.s.high ≤ c) (cu : c < q.u)
      (first : captures j.r j.h q.y c) (lead : q.u ≤ c+2*j.s.next.high) :
      ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
    rcases captured_before init cap first cu dry dc lead with previous|⟨dye,ink⟩
    · obtain ⟨w,z,b,cut⟩ := cut_within cap s dry first cu dc previous
      obtain ⟨x,b,_,live,_,word⟩ := cut.existing init cov s cap
      exact ⟨_,fun gone => (live gone).elim,word⟩
    exact spell dye ink
  rcases le_total (j.s.next.high+100000000000000000000000000000000000000*halfRead j.s) q.u with late|early
  · obtain ⟨d,hd⟩ : ∃ d, d+(j.s.next.high+100000000000000000000000000000000000000*halfRead j.s) = q.u :=
      ⟨_,tsub_add_cancel_of_le late⟩
    have dry : j.clearBand q.y d q.u := dry d (by
      rify at hd act tight half one ⊢; linarith only [hd,act,tight,half,one,Z])
    rcases clean_capture init cap dry (by rw [add_assoc]; exact hd.le) with ⟨dye,ink⟩|⟨c,dc,cu,first⟩
    · exact spell dye ink
    refine finish dry dc cu first ?_
    rify at hd dc next one ⊢; linarith only [hd,dc,next,one,Z]
  have dry : j.clearBand q.y 0 q.u := dry 0 (by
    rify at early act tight half one ⊢; linarith only [early,act,tight,half,one,Z])
  rcases dawn_capture init cap dry with ⟨dye,ink⟩|⟨c,dc,cu,first⟩
  · exact spell dye ink
  refine finish dry dc cu first ?_
  rify at early next ⊢; linarith only [early,next,Z,NNReal.coe_nonneg c]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.clean_before_band
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.late_word_band
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.late_word_dry
