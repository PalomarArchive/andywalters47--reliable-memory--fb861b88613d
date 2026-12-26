module

public import Mine.WideLip
public import Mine.WholeStart

/-! The outside of an opening, reduced to three facts at its two faces: clean lips when the
damage starts, no refilled pitch beside a lip lost again, and no over-age cell beside a lip at age zero.
The clean lips are proved for every strike that comes late enough after the capture. No settled row
before the capture is used beyond the lab's two dwells. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b t u v w T : Time}
namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- A pitch linked to a lip with more load than the lip is a refill, and it is not lost while the
outside stands. -/
def keptFaces (e : j.RecoveryWindow) (r : Rims j.s) (a T : Time) : Prop :=
  ∀ k dir, mouth (j:=j) r k dir → ∀ s ∈ Set.Icc a T,
    j.contact (Nineteen.place j.s e.y k) dir s →
    loadAt j.fields ⟨Nineteen.place j.s e.y k,s⟩ <
      loadAt j.fields ⟨near j.A (Nineteen.place j.s e.y k) dir,s⟩ →
    ∀ t ∈ Set.Icc s T, e.planted r a t → ∃ c, a+2*j.s.high ≤ c ∧ c ≤ s ∧
      j.FreshRun (near j.A (Nineteen.place j.s e.y k) dir) c ∧
      MemberRun j.A (near j.A (Nineteen.place j.s e.y k) dir) c t

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The link of a refill to its lip lasts as long as the refill does. -/
theorem firm_of_kept (f : funded j.s) (cover : e.contained r) (stop : T ≤ e.v)
    (kept : e.keptFaces r a T) : e.firmFaces r a T := by
  intro k dir edge s date meet more t later seen
  obtain ⟨c,ac,cs,fresh,col⟩ := kept k dir edge s date meet more t later seen
  have lip := q.standing cover edge.protected.1
    ⟨date.1.trans later.1,later.2.trans stop⟩ seen
  have back : near j.A (near j.A (Nineteen.place j.s e.y k) dir) (!dir) = Nineteen.place j.s e.y k :=
    opposite_pitch j _ dir
  refine opposite_contact.mp (grant_lock f col (t:=a) (by rw [back]; exact lip) fresh
    (.inl ac) cs date.1 later.1 (opposite_contact.mpr meet))

/-- Lips are clean when the strike comes 800,000,000,020 dwells after the capture. This reads only the
full row since the capture. -/
theorem clean_of_late (late : e.u+800000000020*j.s.high ≤ v) : e.cleanLips r a b := by
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  intro k dir edge
  obtain ⟨n,out,eq⟩ := behind_lip (e:=e) edge
  refine ⟨e.pre_reset_whole q.land q.prefixRow late edge.protected.1.1 ⟨ab,le_rfl⟩,?_⟩
  rw [eq]
  exact (e.pre_reset_whole q.land q.prefixRow late out.1 ⟨le_rfl,ab⟩).1

/-- The outside stands to the date LateSeedL asks for. -/
theorem planted_of_kept (f : funded j.s) (lane : e.Lane r) (clean : e.cleanLips r a b)
    (kept : e.keptFaces r a (slot j v 17+3700*j.s.high))
    (young : e.youngFaces r b (slot j v 17+3700*j.s.high)) :
    e.planted r a (slot j v 17+3700*j.s.high) := by
  refine q.planted_seed f lane clean (q.firm_of_kept f lane.cover ?_ kept) young
  refine le_trans (le_of_eq ?_) ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (975265:Time) ≤ 60000000) zero_le) v).trans q.room.le)
  unfold slot
  push_cast
  ring
end Urgent
end RecoveryWindow
end Stage

namespace GTargets
open Stage Stage.RecoveryWindow Fifteen

/-- What is left of the exterior for one chosen opening. Clean lips are asked only for an early strike. -/
def outerFaces {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow) (r : Rims j.s)
    (v a b : Time) : Prop :=
  (v < e.u+800000000020*j.s.high → e.cleanLips r a b) ∧
    e.keptFaces r a (slot j v 17+3700*j.s.high) ∧
    e.youngFaces r b (slot j v 17+3700*j.s.high)

/-- The planted clause of LateSeedL for one chosen opening, of any width. -/
theorem planted_of_faces {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
    {e : j.RecoveryWindow} {i v a b r} (rem : e.Remaining i v a b r) {r' : Rims j.s}
    (lane : e.Lane r') (faces : outerFaces e r' v a b) :
    e.planted r' a (slot j v 17+3700*j.s.high) := by
  have q := rem.toUrgent
  refine q.planted_of_kept (Stage.paid (Assembly.receiver.room g) j) lane ?_ faces.2.1 faces.2.2
  rcases lt_or_ge v (e.u+800000000020*j.s.high) with soon|late
  · exact faces.1 soon
  exact q.clean_of_late late

/-- What is left of the exterior half of LateSeedL. The opening may be wider than the scar. This is
not asked of a 20 or 21 wide strike: in simulation a 21 wide one can lose a lip. -/
def OuterFaces : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        outerFaces e r' v a b

theorem outer_of_faces (work : OuterFaces) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTipL e) (thin : ¬wide e) (dark : ¬e.lit v) :
    ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
      e.planted r' a (slot j v 17+3700*j.s.high) := by
  obtain ⟨r',lane,lo,hi,faces⟩ := work g j init e req rem tip thin dark
  exact ⟨r',lane,lo,hi,planted_of_faces rem lane faces⟩
end GTargets
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.GTargets.outer_of_faces
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.clean_of_late
