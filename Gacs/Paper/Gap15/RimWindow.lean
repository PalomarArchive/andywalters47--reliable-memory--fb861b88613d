module

public import Gacs.Paper.Gap15.RimBudget
public import Gacs.Paper.Gap15.ClockCutOrigin

/-! §20.2. For a continuing cohort, permit arbitrary delays after decision. Every unbroken prefix is checked only on the body and one exterior pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}
namespace WindowCost
open FinishSpan
variable {j : Stage p e}

/-- A member is outside the ages at which this second decision or
an overwrite could happen. The high alternative covers the terminal
2Q ages. The low one is strictly before Compute. -/
def band (s : Level) (age : ℕ) := age < s.compute ∨ s.U ≤ age+2*s.Q

def atPitch (j : Stage p e) (o : ℤ) (v : Time) (i : ℕ) :=
  (stateRow j.r j.h o v i).age.val

def benign (j : Stage p e) (o : ℤ) (v : Time) :=
  ∀ i < j.s.Q, band j.s (atPitch j o v i)

def protectedPrefix (j : Stage p e) (o : ℤ) (b t : Time) :=
  ∀ v ∈ Set.Icc b t, (∀ w ∈ Set.Icc b v, j.continuingRow o w) → benign j o v

structure LiveWindow (j : Stage p e) (o : ℤ) (a b t : Time) (k : ℕ) : Prop where
  start : j.RimStrip o a b k
  mature : a+2817*j.s.high < b
  high : ¬j.belowAt o k b
  dry : j.rimClear o a t
  safe : j.pitchGuard o a t
  span : b ≤ t
  alive : ∀ w ∈ Set.Icc b t, j.continuingRow o w

namespace LiveWindow
variable (h : LiveWindow j o a b t k)
include h

theorem shorten (l : b ≤ v) (r : v ≤ t) : LiveWindow j o a b v k :=
  ⟨h.start,h.mature,h.high,fun y m w c d => h.dry y m w c (d.trans r),
    fun i n w d => h.safe i n w ⟨d.1,d.2.trans r⟩,l,
    fun w d => h.alive w ⟨d.1,d.2.trans r⟩⟩

theorem earlier : a ≤ b := le_self_add.trans h.mature.le

theorem cohort (v : Time) (r : v ∈ Set.Icc a t) :
    Nineteen.cohort j.r j.h o v := by
  rcases le_total v b with l|l
  · exact (h.start.rows _ ⟨r.1,l⟩).cohort
  exact (h.alive _ ⟨l,r.2⟩).1

theorem cold (i : ℕ) (on : i < j.s.Q) (date : v ∈ Set.Icc b t) :
    (j.cell (j.h (Nineteen.place j.s o i) v)).2.core.val.frozen.val = 0 :=
  j.thawed_rim h.dry h.safe h.cohort (h.mature.trans_le date.1) date.2 (j.rim_self on)
    (j.cohort_resident (h.alive _ date).1 on)

theorem run (i : ℕ) (on : i < j.s.Q) (early : b ≤ u) (step : u ≤ v) (late : v ≤ t) :
    MemberRun j.A (Nineteen.place j.s o i) u v :=
  ⟨j.ground,step,fun _ d => ((h.alive _ ⟨early.trans d.1,d.2.trans late⟩).1.2 i on).2,
    fun _ d => h.safe i on _ ⟨h.earlier.trans (early.trans d.1),d.2.trans late⟩⟩

theorem old (on : n < j.s.Q) : j.s.U ≤ atPitch j o b n+2*j.s.Q := by
  have inside := Nat.lt_of_succ_lt h.start.inside.2
  have move := pitch_distance (n:=j.s.Q) (h.start.rows b ⟨h.earlier,le_rfl⟩).2.1
    on k inside (by omega) (by omega)
  have high := h.high
  unfold atPitch
  unfold belowAt at high
  omega

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

