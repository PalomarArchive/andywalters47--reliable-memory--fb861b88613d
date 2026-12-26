module

public import Finish.Plain
public import Gacs.Paper.S17.PatchExpiry
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! §20.2. The second switch forces a true late period even with a single removed lower island. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace Closed
variable (e : j.Closed)

/-- A live replacement of the packet requires an intervening high
capture gate. A silent expiry would instead contradict the complete
observation in the protected half of the gap. -/
theorem forced_late (c : Core j.s i) (safe : handover j.r j.h)
    (paid : ∀ t ∈ Set.Icc e.u e.v, (∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w) →
      e.window.costed i t) :
    ∃ t ∈ Set.Icc e.u e.v, ¬j.belowAtOn e.y i t := by
  have discrete₀ := Nineteen.grid p.qread j.w j.n
  have visible : Twenty.protectedReads j.r j.h :=
    fun _ _ => transparent j.r j.h discrete₀ j.ground.regular safe
  obtain ⟨z,uz,w,_,_,action⟩ := DateProof.switch_cases (M:=j.M) (c:=j.c)
    discrete₀ j.ground.regular rfl rfl rfl j.ground visible
    e.centered.1 e.centered.2
  rcases action with h|⟨end',_,b,hb,clean,lost⟩
  · have latest : Nineteen.last j.r j.h e.y e.v e.v :=
      ⟨le_rfl,lt_add_of_pos_right _ (DateProof.positive _),h.1,
        fun _ l g => (l.not_ge g).elim⟩
    have f := captured_first discrete₀ visible e.centered.1 e.centered.2
    have q := captured_final discrete₀ visible e.centered.1 e.centered.2 latest
    have live (t : Time) (l : t ∈ Set.Ico e.u e.v) :
        j.U.L.present (decoded j.r j.h e.y t) := by
      erw [throughout (right_discrete (decoded_grid j.r j.h discrete₀)) e.next l.1 l.2]
      exact e.centered.2.2.1
    have init := (Twenty.first j.r j.h e.centered.2).1
    have p₀ : e.v ≤ e.u+2*j.s.next.high :=
      e.centered.2.2.2.2.trans (add_le_add_left init _)
    have link := covers_end discrete₀ f e.next.1.le p₀ live h.1
    obtain ⟨k,uk,kv,_,_,old,hi⟩ :=
      another_capture discrete₀ f q e.next.1 link.2.2.2
    exact ⟨k,⟨uk.le,kv.le⟩,c.late old hi⟩
  have lo : z ≤ b ∧ b+halfRead j.s ≤ e.v := by
    rw [end',two_halves,←add_assoc]
    rcases hb with h|h
    · rw [h]; exact ⟨le_rfl,le_self_add⟩
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨le_self_add,le_rfl⟩
  by_contra! still
  have at_t := RecoveryWindow.internal_read c b
  have date : b+100000000*j.s.high ∈ Set.Icc e.u e.v :=
    ⟨(uz.trans lo.1).trans le_self_add,le_self_add.trans (at_t.2.trans lo.2)⟩
  exact (lost _ at_t).1 ((e.window.internal_full c clean (paid _ date
    (fun w q => still w ⟨q.1,q.2.le.trans date.2⟩)))).plain

end Closed

end Stage

end
end Gacs.Paper.Frontier
