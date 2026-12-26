module

public import Ports.Prior
public import Estuary23.Result

/-! CLAUDE_1, 24 December 2026. §§19.5, 20.3. **The first word of a colony that touches the receiver.** The strike came
before its first capture, and no earlier capture is linked to it. The receiver's guard, moved to the capture, is a guard
for a first capture; so the proof for new colonies gives the letters, off the common mask. -/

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
variable {g : Goal} {j : MachineStage g} {o x y : ℤ} {a b f u z v₀ : Time} {scar : Fin 2 → ℕ}

/-- With no linked earlier capture the site reads vacant just before the capture. -/
theorem vacant_before {q : j.RecoveryWindow} (cap : captures j.r j.h q.y q.u) (fresh : ¬Any.Prior q) :
    ∃ n : ℕ, (n:Time)+1 = q.u ∧ ¬j.U.L.present (decoded j.r j.h q.y n) ∧
      ∀ v ∈ Set.Ico (n:Time) q.u, decoded j.r j.h q.y v = decoded j.r j.h q.y n := by
  obtain ⟨d,date⟩ := grid_candidate j.r j.h q.y j.gridline cap.1
  have late := capture_late cap
  have pos := Damage.positive j.s
  cases d with
  | zero =>
    rw [date,Nat.cast_zero] at late
    exact absurd late (not_le.mpr (by positivity))
  | succ n =>
    rw [Nat.cast_succ] at date
    refine ⟨n,date.symm,fun live => ?_,fun v d => ?_⟩
    · obtain ⟨k,last,⟨w,pick,_⟩,_⟩ := Nineteen.actual j.r j.h j.gridline live
      exact fresh ⟨n,k,w,date.symm,last,pick⟩
    have floor : ⌊v⌋₊ = n := (Nat.floor_eq_iff (zero_le : 0 ≤ v)).mpr ⟨d.1,d.2.trans_eq date⟩
    exact (decoded_grid j.r j.h j.gridline q.y v).trans (by rw [floor])

/-- The receiver's guard makes a first capture of the capture at a touching site. -/
theorem first_capture {q : j.RecoveryWindow} (wide : Twenty.guarded j.r j.h x a true)
    (hit : hitAt j.s j.L j.h x a false y v₀) (near : |q.y-x| ≤ (j.s.next.B:ℤ)) (cap : captures j.r j.h q.y q.u)
    (after : v₀ ≤ q.u) (soon : q.u ≤ a+2*j.s.next.high) (late : j.s.next.high < q.u) (fresh : ¬Any.Prior q) :
    ∃ e : j.New, e.x = q.y ∧ e.v = q.u := by
  obtain ⟨n,grid,none,same⟩ := vacant_before cap fresh
  obtain ⟨one,half,nx⟩ := sizes j
  have pos : 0 < j.s.next.high := by
    rify at one half nx ⊢; linarith only [one,half,nx]
  let b := q.u-2*j.s.next.high
  have ub : q.u ≤ b+2*j.s.next.high := le_tsub_add
  have ba : b ≤ a := tsub_le_iff_right.mpr soon
  have act := hit.2.1.1
  have moved : Twenty.guarded j.r j.h x b true := by
    refine Curtain.moved_guard wide hit ?_ ?_
    · rify at after ub pos ⊢; linarith only [after,ub,pos]
    · rify at ba act ⊢; linarith only [ba,act]
  have flank : j.flanked q.y b := ⟨x,near,moved⟩
  have bu : b+j.s.next.high < q.u := by
    rcases le_total (2*j.s.next.high) q.u with l|l
    · have eq : b+2*j.s.next.high = q.u := tsub_add_cancel_of_le l
      rify at eq pos ⊢; linarith only [eq,pos]
    have eq : b = 0 := tsub_eq_zero_of_le l
    rw [eq,zero_add]; exact late
  have bn : b ≤ n := by
    rify at grid bu one half nx ⊢; linarith only [grid,bu,one,half,nx]
  have clear : ¬marked j.s j.L j.h q.y n := fun m =>
    flank.side (o:=q.y) (by simp) n ⟨bn.trans_lt (lt_add_of_pos_right _ (by positivity)),by
        rify at grid ub pos ⊢; linarith only [grid,ub,pos]⟩
      ⟨q.y,Ten.center_in (limits j.s.next).2.1 _ _,(marked_iff j.r j.h q.y n).mpr m⟩
  have std := ((Assembly.receiver.design g).wire j.n).standard
  have empty := Twenty.blank j.r j.h std clear none
  exact ⟨⟨q.y,b,q.u,flank,bu,ub,cap,n,(lt_add_one _).trans_eq grid,fun v l r => (same v ⟨l.le,r⟩).trans empty⟩,rfl,rfl⟩

/-- **The first word is a codeword**, after the first upper dwell. -/
theorem first_letters {q : j.RecoveryWindow} (init : j.startBirth) (seen : MailTime.seen g j)
    (wide : Twenty.guarded j.r j.h x a true) (hit : hitAt j.s j.L j.h x a false y v₀)
    (near : |q.y-x| ≤ (j.s.next.B:ℤ)) (cov : Curtain.Broad j x v₀ scar q.y) (cap : captures j.r j.h q.y q.u)
    (after : v₀ ≤ q.u) (soon : q.u ≤ a+2*j.s.next.high) (late : j.s.next.high < q.u) (fresh : ¬Any.Prior q) :
    ∃ d, Any.Spells g j scar (asleep j.s d) (Any.oldAt q) := by
  obtain ⟨e,ex,ev⟩ := first_capture wide hit near cap after soon late fresh
  obtain ⟨one,half,nx⟩ := sizes j
  have act := hit.2.1.1
  have near2 : |q.y-x| ≤ 2*(j.s.next.B:ℤ) := near.trans (by have := Int.natCast_nonneg j.s.next.B; omega)
  have fits : Fits (g:=g) j e scar := by
    intro c recent
    rw [ev] at recent ⊢
    rw [ex]
    refine ⟨cov.1,fun f away k => ?_⟩
    refine cov.strip near2 ?_ ?_ away f.isLt (k.isLt.trans_eq (Gacs.Paper.Uniform.Live.Parity.Height.width j.s (Ribbon.receiver305 g).scale))
    · rify at recent after one half nx ⊢; linarith only [recent,after,one,half,nx]
    · rify at soon act one half nx ⊢; linarith only [soon,act,one,half,nx]
  obtain ⟨_,d,ink⟩ := seal_at g j init seen e scar fits
  rw [ex,ev] at ink
  exact ⟨d,Any.Spells.ofRails ink⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
