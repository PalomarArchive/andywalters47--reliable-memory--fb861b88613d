module

public import Cover21.Pin
public import Dry21.Capture
public import Renewal21.Opening

/-! §19.5 and §20.2. The first high row after the two early dwells fits
strictly before the queried reading, even after charging the split.
Settlement at the query rules out a retiring vote without a conversion. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 WorkBand
open Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {d w v : Time}

theorem EarlyWindow.high (window : EarlyWindow j o d w v)
    (low : settled j.r j.h o v)
    (ban : ∀ c ∈ Set.Ioc w v, ¬j.physicalConversion o c) :
    ∃ b, w < b ∧ splitEnd j.s b < v ∧ j.clearBand o w v ∧
      w+(lead j.s:Time)*j.s.high ≤ b ∧
      Stretch j o w b (j.s.Q/2) ∧ ¬Doom.agreed j o b := by
  have room := Assembly.receiver.room g
  have fund : funded j.s := affordable (le_trans (by decide) room)
  have funds : d+j.s.high ≤ w :=
    (add_le_add le_self_add (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 56000010))).trans window.paid
  obtain ⟨z,date⟩ := exists_add_of_le funds
  let a := d+z
  have shift : a+j.s.high = w := (add_right_comm d z j.s.high).trans date.symm
  have aw : a ≤ w := le_self_add.trans shift.le
  have bound := (add_le_add_left aw _).trans window.long
  have dry : j.clearBand o a (a+j.s.next.high) :=
    fun y h t l r => window.dry y h t (le_self_add.trans_lt l)
      (r.trans (add_le_add_left bound _))
  have late : w ≤ clockDate j.s a (bridgeLimit j.s) := by
    have q := (stages j.s).1
    apply le_trans shift.ge
    simpa only [clockDate,Nat.cast_one,one_mul] using
      clockDate_mono j.s a (show 1 ≤ bridgeLimit j.s by unfold bridgeLimit;omega)
  obtain ⟨b,later,soon,run,high⟩ := j.dry_high room fund dry rfl shift.le late window.warm
  have open₀ := (window.warm (w+j.s.high) ⟨le_self_add,by
    rw [two_mul]; exact add_le_add_right le_self_add _⟩).2
  have cost := run.reached later.le open₀ high
  have clear : j.clearBand o w v :=
    fun y h t l r => window.dry y h t ((le_self_add.trans funds).trans_lt l) r
  have wb : w < b := le_self_add.trans_lt later
  have stop := soon.trans_le bound
  have size : 400000000 ≤ j.s.plan.R := le_trans (by decide) room
  exact ⟨b,wb,stop,clear,cost,⟨run.localize,size,window.opening,later.le,high⟩,
    Doom.cannot_retire room run.localize cost high (j.outer_rim clear)
      (fun t h => ban t ⟨wb.trans h.1,h.2⟩) low (le_self_add.trans stop.le)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
