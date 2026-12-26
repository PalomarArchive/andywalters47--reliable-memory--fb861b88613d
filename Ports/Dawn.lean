module

public import Ports.DawnHit
public import Ports.Calm
public import Ports.Prior
public import Gacs.Paper.Frontier.Startup

/-! CLAUDE_1, 24 December 2026. §§5, 19.5, 21.3. **The first word of a colony captured in the first upper dwell.** The
startup observer marks every strike after the first hundred dwells, so a guard which reaches back to date 0 leaves only
strikes earlier than that. The colony then forms on a clean band. No statement about displayed letters is needed. -/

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
open Damage
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk WorkBand.Cycle.Shelter.Duet.FirstInk.Impact
open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x y z' : ℤ} {c d a b f u z t v₀ : Time} {dye : Bool} {scar : Fin 2 → ℕ}

/-- Under a guard at date 0 every strike comes in the first hundred dwells. -/
theorem early_strike (wide : Twenty.guarded j.r j.h x 0 true) (inz : z' ∈ Ten.I j.s.next.B x true)
    (last : u ≤ 3*j.s.next.high) (bad : j.h z' u ∈ j.L.L.bad) : u < 102*j.s.high := by
  by_contra! late
  obtain ⟨one,half,nx⟩ := sizes j
  have act : Ten.active j.s.next.high 0 u := by
    refine ⟨?_,by rw [zero_add]; exact last⟩
    rify at one half nx ⊢; linarith only [one,half,nx,NNReal.coe_nonneg u]
  refine wide u act ⟨z',inz,(marked_iff j.r j.h z' u).mpr (Ten.band_boot ((Ten.damage_iff ..).mpr bad) ?_)⟩
  have lo : (1:ℝ) ≤ upper j.s.plan.R j.s.n := by exact_mod_cast (scales_pos j.s.plan.large j.s.n).2.2
  rw [← NNReal.coe_le_coe] at late last
  simp only [Level.high,Level.next] at late last
  push_cast at late last
  simp only [Ten.band,Eleven.size,Ten.point,neg_neg]
  constructor
  · linarith! only [Nat.lt_floor_add_one (u:ℝ),late,lo]
  · linarith! only [last,Nat.floor_le u.prop]

/-- The first word at start-up when nothing hits the own home. -/
theorem dawn_quiet {q : j.RecoveryWindow} (init : j.startBirth) (cap : captures j.r j.h q.y q.u)
    (early : q.u ≤ j.s.next.high) (dry : j.clearBand q.y (105*j.s.high) q.u) (quiet : NoHit (g:=g) j q.y) :
    Any.Prior q ∨ ∃ dye, Duet.Letters (g:=g) j q.y q.u dye (fun _ => 0) := by
  obtain ⟨one,half,nx⟩ := sizes j
  have pos : 0 < j.s.high := Damage.positive j.s
  have big := capture_late cap
  have calm : Glass.Calm (g:=g) j q.y q.u := by
    intro z' inz u hi bad
    refine quiet z' u ⟨inz,⟨?_,?_⟩,bad⟩
    · rify at one half nx ⊢; linarith only [one,half,nx,NNReal.coe_nonneg u]
    · rify at hi early one half nx ⊢; linarith only [hi,early,one,half,nx]
  have room : 1200*j.s.high ≤ q.u := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans big
  have lead : 105*j.s.high+10*j.s.high ≤ 1200*j.s.high := by
    rify at pos ⊢; linarith only [pos]
  have entry := startEntry_calm init calm dry lead room
  have stocked := startStocked_calm init calm cap.1.2.2
  rcases entry.split init cap.2.1 (fun s => absurd s stocked) with recent|⟨e,pe,eq,stamp,rows⟩
  · obtain ⟨dye,ink⟩ := recent.letters cap.1.2.2
    exact .inr ⟨dye,ink⟩
  left
  have wq := Debit.broadWidth j
  have wide' : (56000106:Time)*j.s.high ≤ 1200*(j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 56000106 ≤ 1200*j.s.Q by omega)) zero_le
  have paid : 105*j.s.high+56000001*j.s.high ≤ e := by
    refine le_trans ?_ pe
    rify at wide' pos ⊢; linarith only [wide',pos]
  have lead' : q.u ≤ e+2*j.s.next.high := by
    rify at early ⊢; linarith only [early,NNReal.coe_nonneg e,NNReal.coe_nonneg j.s.next.high]
  exact linked_prior cap stamp eq lead' (link_rows stamp dry paid rows)

/-- **The first word at start-up is a codeword**, or an earlier capture is linked. -/
theorem dawn_letters {q : j.RecoveryWindow} (init : j.startBirth) (wide : Twenty.guarded j.r j.h x 0 true)
    (near : |q.y-x| ≤ 2*(j.s.next.B:ℤ)) (cov : Curtain.Broad j x v₀ scar q.y) (cap : captures j.r j.h q.y q.u)
    (after : v₀ ≤ q.u) (early : q.u ≤ j.s.next.high) :
    Any.Prior q ∨ ∃ dye, Duet.Letters (g:=g) j q.y q.u dye scar := by
  obtain ⟨one,half,nx⟩ := sizes j
  have pos : 0 < j.s.high := Damage.positive j.s
  have zero (dye : Bool) : Duet.Letters (g:=g) j q.y q.u dye (fun _ => 0) → Duet.Letters (g:=g) j q.y q.u dye scar :=
    fun ink f away k => ink f (fun l => cov.1 ▸ away 0) k
  have home : Twenty.guarded j.r j.h q.y 0 false := side_guard wide near
  have quick {z' : ℤ} {u : Time} (inz : z' ∈ Ten.I j.s.next.B x true) (hi : u ≤ q.u+3*j.s.high)
      (bad : j.h z' u ∈ j.L.L.bad) : u < 102*j.s.high := by
    refine early_strike wide inz ?_ bad
    rify at hi early one half nx ⊢; linarith only [hi,early,one,half,nx]
  have dry : j.clearBand q.y (105*j.s.high) q.u := by
    intro z' reach u lo hi bad
    have inz : z' ∈ Ten.I j.s.next.B x true := by
      unfold Stage.reach at reach
      rw [abs_le] at near
      rw [Ten.in_I]
      simp only [ite_true]
      omega
    have := quick inz hi bad
    rify at lo this ⊢; linarith only [lo,this]
  have big := capture_late cap
  by_cases quiet : NoHit (g:=g) j q.y
  · exact (dawn_quiet init cap early dry quiet).imp_right fun ⟨dye,ink⟩ => ⟨dye,zero dye ink⟩
  unfold NoHit at quiet
  push Not at quiet
  obtain ⟨y,z,hit⟩ := quiet
  have birth : j.startNear q.y q.u := ⟨early,home⟩
  have strip : ∀ f : Gacs.Paper.Uniform.Live.Parity.Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Gacs.Paper.Uniform.Live.Parity.Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      Stage.inside j.s (Caller.offset j.s f k) 1000000000000000 ∧
        j.cleanStrip q.y (Caller.offset j.s f k) 1000000000000000 0 q.u := by
    intro f away k
    refine cov.strip near ?_ ?_ away f.isLt (k.isLt.trans_eq (Gacs.Paper.Uniform.Live.Parity.Height.width j.s (Ribbon.receiver305 g).scale))
    · rify at after early one half nx ⊢; linarith only [after,early,one,half,nx]
    · rify at early one half nx ⊢; linarith only [early,one,half,nx,NNReal.coe_nonneg v₀]
  have mask : FirstShield (g:=g) j q.y q.u scar := by
    refine ⟨cov.1,fun f away k => ?_⟩
    obtain ⟨h,clean⟩ := strip f away k
    have r : Curtain.radius = 1000000063 := rfl
    constructor
    · unfold Stage.inside at h ⊢;omega
    intro n near
    exact clean n (by unfold Stage.around at near ⊢;omega)
  have inz : y ∈ Ten.I j.s.next.B x true := by
    have h := Ten.in_I.mp hit.1
    rw [abs_le] at near
    rw [Ten.in_I]
    simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢
    omega
  have soon : z < 102*j.s.high := early_strike wide inz (by simpa using hit.2.1.2) hit.2.2
  exact dawn_hit init birth cap hit soon dry mask

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.dawn_letters
