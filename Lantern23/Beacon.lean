module

public import Basin23.AgePaid
public import Soundings23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage Stage.Doom Stage.Ballot
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {b d t a : Time} {X : ℤ}

namespace Beacon
variable {p : Slot r init} {c h v u : Time} {i k m n : ℕ} {o : ℤ} {b₀ : Bool}
theorem registered (run : MemberRun j.A (Nineteen.place j.s o i) a b)
    (start : members j.r j.h o a) (on : i < j.s.Q) (htu : t ∈ Set.Icc a b) :
    (j.data (Nineteen.place j.s o i) t).core.val.addr.val = i := by
  have eq := j.stored (Gap15.affordable (le_trans (by decide) (Assembly.receiver.room g))) run htu.1 htu.2
  change (j.markAt (Nineteen.place j.s o i) t).addr.val = _
  rw [eq]
  have l := (j.registered (run.live _ ⟨le_rfl,run.first⟩)).2
  have w : (j.markAt (Nineteen.place j.s o i) a).addr.val % (j.s.Q:ℤ) = (i:ℤ) := start.1.2 i on
  rwa [Int.emod_eq_of_lt l.1 l.2] at w

def Contact (j : MachineStage g) (o : ℤ) (t : Time) (i : ℕ) :=
  ∀ k, k < j.s.Q → ∀ dir : Bool, (if dir then i+1=k else k+1=i) →
    Control.fieldPort (j.inputAt (Nineteen.place j.s o i) t) dir ∧
    (j.inputAt (Nineteen.place j.s o i) t).side dir = j.cell (j.h (Nineteen.place j.s o k) t)

theorem linked (run : MemberRun j.A (Nineteen.place j.s o i) a b)
    (start : members j.r j.h o a) (on : i < j.s.Q) (htu : t ∈ Set.Icc a b)
    (peer : ∀ k, k < j.s.Q → (i+1=k ∨ k+1=i) →
      member j.A (Nineteen.place j.s o k) t)
    (glue : ∀ k, k < j.s.Q → ∀ dir : Bool, (if dir then i+1=k else k+1=i) →
      siblings (stateRow j.r j.h o t i) (stateRow j.r j.h o t k) dir) : Contact j o t i := by
  intro k ok dir next
  have here := run.live _ htu
  have there := peer _ ok (by split at next <;> tauto)
  have atK : Gap15.near j.A (Nineteen.place j.s o i) dir = Nineteen.place j.s o k := by
    cases dir
    · change k+1=i at next
      subst i
      exact (j.pitch_next o k).2
    change i+1=k at next
    subst k
    exact (j.pitch_next o i).1
  have nearM := there
  rw [←atK] at nearM
  obtain ⟨adj,eq⟩ := j.contact_on (by rw [atK];exact (glue _ ok _ next).2.2.2.1) here nearM (run.tests _ htu)
  change (j.inputAt (Nineteen.place j.s o i) t).side dir = _ at eq
  rw [atK] at eq
  refine ⟨⟨⟨⟨adj,?_⟩,?_⟩,here,?_⟩,eq⟩
  · change siblings (stateRow j.r j.h o t i)
      (((j.inputAt (Nineteen.place j.s o i) t).side dir).2.repair.toCell) dir
    rw [eq]
    exact glue _ ok _ next
  · have reg := registered run start on htu
    change ¬((j.data (Nineteen.place j.s o i) t).core.val.addr.val % (j.s.Q:ℤ) = endAddr j.s dir)
    rw [reg,Int.emod_eq_of_lt (by omega) (by omega)]
    cases dir
    · change k+1=i at next
      change (i:ℤ) ≠ 0
      omega
    change i+1=k at next
    change (i:ℤ) ≠ (j.s.Q:ℤ)-1
    omega
  · rw [eq]
    exact there
#print axioms linked
end Beacon
end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
