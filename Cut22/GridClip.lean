module

public import Cut22.DryClip
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Restrict the requested blank interval to dates after the warmup. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 RecoveryWindow
open scoped Classical ENNReal
noncomputable section

def clippedLeft (n : ℕ) (c : Bool) : ℤ := if c then (n:ℤ)-108 else n
def clippedSpan (s : Level) := 374999999950 * highN s
/-- The sole temporary obligation. Retained sites use increasing physical order. -/
def MissingDates : Prop :=
  ∀ {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (A n : ℕ) (c : Bool),
    900000000000 ≤ j.s.Q → n < j.s.Q →
    (if c then center j.s ≤ (n:ℤ)+21 ∧ (n:ℤ) ≤ center j.s+86
      else (n:ℤ) ≤ center j.s+21 ∧ center j.s ≤ (n:ℤ)+86) →
    Window j z A (50*highN j.s+clippedSpan j.s) n →
    (∀ r ≤ 50*highN j.s+clippedSpan j.s, ¬claim j z n (date A r)) →
    ∀ r, 370000000004*highN j.s ≤ r → r ≤ clippedSpan j.s →
      ∀ i : ℤ, 0 ≤ i → i < 109 →
        ¬claim j z (clippedLeft n c+i) (date A (50*highN j.s+r))

theorem continuous_clip (kill : MissingDates) : ClipClear := by
  intro p d j fund large O n w b wall on c band A early last kept m m0 m1 t start stop here
  obtain ⟨safe,blank⟩ := ready_window fund wall on (by split at band <;> omega) early last kept
  have rise : 50*highN j.s+clippedSpan j.s = 375000000000*highN j.s := by unfold clippedSpan; omega
  rw [←rise] at safe blank
  have h : 0 < highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have startN : A+374999999997*highN j.s ≤ ⌊t⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact start
  have stopN : ⌊t⌋₊ ≤ A+375000000000*highN j.s := by
    have f := Nat.floor_mono stop
    rw [show (A:Time)+375000000000*j.s.high = ((A+375000000000*highN j.s:ℕ):Time)
      from by push_cast; rfl, Nat.floor_natCast] at f
    exact f
  let r := ⌊t⌋₊ - (A+50*highN j.s)
  let i : ℤ := if c then 108-(m:ℤ) else m
  have ind : 0 ≤ i ∧ i < 109 ∧ clippedLeft n c+i = (n:ℤ)-(m:ℤ)*sign c := by
    cases c <;> simp only [i,clippedLeft,sign,Bool.false_eq_true,ite_false,ite_true,mul_one,mul_neg_one] <;> omega
  have no := kill j O A n c large on band safe blank r
    (by unfold r; omega) (by unfold r clippedSpan; omega) i ind.1 ind.2.1
  have dEq : date A (50*highN j.s+r) = ((⌊t⌋₊:ℕ):Time) := by
    unfold date; congr 1; unfold r; omega
  rw [dEq,ind.2.2] at no
  let k : ℤ := (n:ℤ)-(m:ℤ)*sign c
  let y := pt j O k
  have ini : belonging j.A O y t := here
  have mbr : (j.A.F (j.A.h y t)).kind = .member := ini.2
  have address : (j.markAt y t).addr.val = k := by
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    have f : O+k*j.s.B - (j.markAt y t).addr.val*j.s.B = O := ini.1
    exact mul_right_cancel₀ pos.ne' (by omega)
  apply no
  change (j.A.F (j.A.h y _)).kind = .member ∧ (markedData (j.cell (j.A.h y _)).2).addr.val = k
  rw [←show j.A.h y t = j.A.h y ((⌊t⌋₊:ℕ):Time) from j.gridline y t]
  exact ⟨mbr,address⟩

end
end Gacs.Paper.Contested
