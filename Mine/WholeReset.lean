module

public import Gacs.Paper.S17.ShoulderStart
public import Finish.RowOn
public import Finish.On.ShoulderLife
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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

/-! Clearing old loads on the WHOLE row, both true ends included.
This is the end-guard copy: a member at its own true end ignores the load
shown across that end, so NO assumption on the outside is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k : ℕ} {a b t : Time}

namespace SolidOn
variable (h : j.SolidOn x a b)
include h

theorem ports_whole {z : ℕ} (g : k < j.s.Q) (i : t ∈ Set.Icc a b)
    (level : ∀ l < j.s.Q,
      (j.fields.repair (j.h (Nineteen.place j.s x l) t)).healing.val ≤ z) (r : Bool)
    (free : ¬endPort (readAt j.fields (Nineteen.place j.s x k) t).center r) :
    ((readAt j.fields (Nineteen.place j.s x k) t).side r).healing.val ≤ z := by
  have outward (edge : endCell r (j.A.F (j.h (Nineteen.place j.s x k) t)).toHead) :
      endPort (readAt j.fields (Nineteen.place j.s x k) t).center r := by
    have m : (j.A.F (j.h (Nineteen.place j.s x k) t)).kind = .member := (h.run g).live _ i
    have act := j.fields.actor (j.h (Nineteen.place j.s x k) t)
    exact ⟨(congrArg (fun z => z.kind) act).trans m,
      Eq.mpr (congrArg (fun z => endCell r z.toHead) act) edge⟩
  rcases j.pitch_linkOn g (h.row t i) r with edge|⟨other,_,_⟩
  · exact (free (outward edge)).elim
  have idx : index (j.A.F (j.h (Nineteen.place j.s x k) t)).toHead = (k:ℤ) :=
    (h.row t i).1.2 k g
  by_cases edge : endCell r (j.A.F (j.h (Nineteen.place j.s x k) t)).toHead
  · exact (free (outward edge)).elim
  obtain ⟨l,w,loc⟩ : ∃ l, l < j.s.Q ∧
      near j.A (Nineteen.place j.s x k) r = Nineteen.place j.s x l := by
    unfold endCell at edge
    rw [idx] at edge
    cases r
    · cases k with
      | zero => exact absurd (by simp [endAddr]) edge
      | succ k => exact ⟨k,by omega,(j.pitch_next x k).2⟩
    · refine ⟨k+1,?_,(j.pitch_next x k).1⟩
      have ne : (k:ℤ) ≠ (j.s.Q:ℤ)-1 := fun q => edge (by rw [q]; rfl)
      have : k < j.s.Q := g
      omega
  rw [(h.port g i other).2,loc]
  exact level l w

theorem layers_whole (n : ℕ) (l : n ≤ healSpan) (g : k < j.s.Q)
    (start : a+(n:Time)*tau (Control.releaseDelay+1) j.s.high ≤ t) (end₁ : t ≤ b) :
    (j.fields.repair (j.h (Nineteen.place j.s x k) t)).healing.val ≤ healSpan-n := by
  induction n generalizing k t with
  | zero => exact Nat.le_of_lt_succ (j.fields.repair _).healing.isLt
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at start
    have life := (h.run g).slice le_self_add (le_self_add.trans start) end₁
    have low := below_ceiling life j.clearClock (healSpan-n) (by decide) (by omega)
      (fun _ i => h.covered g ⟨le_self_add.trans i.1,i.2.trans end₁⟩)
      (fun _ i r o => h.ports_whole g ⟨le_self_add.trans i.1,i.2.trans end₁⟩
        (fun _ u => ih (by omega) u i.1 (i.2.trans end₁)) r o) start
    change (j.fields.repair (j.h (Nineteen.place j.s x k) t)).healing.val < healSpan-n at low
    omega

/-- Every pitch, ends included, enters with empty load, no mark and
a full mark timer. -/
theorem reset_whole (g : k < j.s.Q) (room : a+800000000000*j.s.high ≤ t)
    (end₁ : t ≤ b) : j.standby x k t := by
  have rate : (healSpan:Time)*tau (Control.releaseDelay+1) j.s.high+2*j.s.high ≤
      800000000000*j.s.high := by
    change (43:Time)*((((18195485089:ℕ):Time)+1) * j.s.high)+2*j.s.high ≤ _
    norm_num
    rw [←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have budget : a+(healSpan:Time)*tau (Control.releaseDelay+1) j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc]; exact (add_le_add_right rate _).trans room
  have low := h.layers_whole healSpan le_rfl g (le_self_add.trans budget) end₁
  rw [Nat.sub_self] at low
  obtain ⟨fresh,test⟩ := h.flag g ((add_le_add_left le_self_add _).trans budget) end₁
  suffices calm : ¬∃ w, a ≤ w ∧ w < t ∧ t < w+2*j.s.high ∧
      Fourteen.higher (readAt j.fields (Nineteen.place j.s x k) w) by
    exact ⟨Nat.eq_zero_of_le_zero low,Bool.eq_false_iff.mpr (fun damaged => calm (test damaged)),
      fresh.resolve_right calm⟩
  rintro ⟨w,early,lt,last,r,free,more⟩
  have after := le_of_add_le_add_right (budget.trans last.le)
  have seen := h.ports_whole g ⟨early,lt.le.trans end₁⟩
    (fun _ g => h.layers_whole healSpan le_rfl g after (lt.le.trans end₁)) r free
  rw [Nat.sub_self] at seen
  exact more.not_ge (seen.trans (Nat.zero_le _))
end SolidOn

#print axioms SolidOn.reset_whole
end Stage

end
end Gacs.Paper.Frontier
