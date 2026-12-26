module

public import Mine.OneSeam
public import Gacs.Paper.S17.FinalColor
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

/-! What a calm, full, unlit slot gives towards the library's seam record: exactly one open pair, every
other pair joined, and every pitch a member with its own address, over the two observation dwells.
What is left of SeamFit is local to the seam: its colours, charges, pins and clock gap. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i n : ℕ} {v a b : Time}
  {r : Rims j.s}

theorem Calm.seam (q : e.Urgent i v a b) (f : funded j.s) (shape : e.Lane r) (index : n < 1100)
    (c : e.Calm r a (slot j v n))
    (full : e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r))
    (cut : e.splitPair r (purged j.A (slot j v n)) (j.observeAt (slot j v n) r)) :
    ∃ k, k+1 < j.s.Q ∧ r.L ≤ k+1 ∧ k < r.R ∧
      ∀ t ∈ Set.Icc (j.observeAt (slot j v n) r) (j.warmEnd (slot j v n) r),
        (∀ m < j.s.Q, (Seventeen.row j.A e.y t m).kind = .member ∧
          (Seventeen.row j.A e.y t m).addr.val = (m:ℤ)) ∧
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m := by
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.l
  have h : r.R < j.s.Q := by have := shape.h;omega
  obtain ⟨start,last⟩ := slot_dates (j:=j) v l h index
  have stay : Chain.stays j e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) := by
    by_contra no
    obtain ⟨w,date,k,low,high,sw,gone,old,_⟩ := Chain.losing no
    exact c.held k low high ⟨w,date,sw,gone,old⟩
  have kept := q.ridge_held f shape.l shape.h shape.cover (le_self_add.trans start) last
    c.outside stay
  have safe := watch_attempt q.hit q.room (le_self_add.trans start) last
  obtain ⟨k,on,kl,kr,apart⟩ := cut
  refine ⟨k,on,kl,kr,fun t date => ?_⟩
  have first : purged j.A (slot j v n) ≤ t :=
    le_self_add.trans (after_rounds.trans (le_self_add.trans date.1))
  refine ⟨fun m hm => ?_,fun m hm ne => ?_⟩
  · have live := (full m hm).live t ⟨first,date.2⟩
    exact ⟨live,kept.aligned m hm t first date.2 live⟩
  by_cases out : m+1 < r.L ∨ r.R ≤ m
  · have lo : a ≤ t := le_self_add.trans (q.land.near.le.trans
      (q.land.drySide.le.trans (le_self_add.trans (start.trans (le_self_add.trans first)))))
    exact q.ridge_joint f shape.cover hm out ⟨lo,date.2.trans (last.trans q.room.le)⟩
      (fun n o w y => c.outside n o w ⟨y.1,y.2.trans date.2⟩)
  exact full.single f l h safe kept kl kr apart (by omega) (by omega) ne t date

/-- Each side of the seam carries one colour, that of its own end of the row. -/
theorem seam_hues {x : ℤ} {t : Time} {k : ℕ} (on : k+1 < j.s.Q)
    (joined : ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A x t m) :
    (Seventeen.row j.A x t 0).color = (Seventeen.row j.A x t k).color ∧
    (Seventeen.row j.A x t (k+1)).color = (Seventeen.row j.A x t (j.s.Q-1)).color :=
  ⟨Chain.linked_hue (Nat.zero_le _) fun l _ lk => joined l (by omega) (by omega),
    Chain.linked_hue (by omega) fun l kl lq => joined l (by omega) (by omega)⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Calm.seam
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.seam_hues
