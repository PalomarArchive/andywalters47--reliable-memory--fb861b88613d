module

public import Gacs.Paper.Gap15.ClockCutOne

/-! G · §16.4 → §20.2. The original two-dwell glue proof retains every interior sibling link across the cut. Structural continuity is a consequence of the old doom decisions, with no synchrony assumption. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15
namespace CutStart
variable {j : Stage p e} (cs : j.CutStart o a b k)

include cs


theorem extend (date : b < v) (hi : v ≤ splitEnd j.s b)
    (held : ∀ w ∈ Set.Ico b v, j.continuingRow o w) : j.continuingRow o v := by
  have span := cs.before.trans_lt date
  have seen (w : Time) (h : w ∈ Set.Ico a v) : Nineteen.cohort j.r j.h o w := by
    rcases le_total w b with l|l
    · exact (cs.start.rows _ ⟨h.1,l⟩).cohort
    exact (held w ⟨l,h.2⟩).1
  have sur (i : ℕ) (g : i < j.s.Q) := cs.keep g date hi held
  have run (i : ℕ) (g : i < j.s.Q) : MemberRun j.A (Nineteen.place j.s o i) a v := by
    refine ⟨j.ground,span.le,?_,fun w h => cs.safe i g w ⟨h.1,h.2.trans hi⟩⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|d
    · exact (sur _ g).1
    exact ((seen w ⟨l,d⟩).2 i g).2
  have lives (i : ℕ) (g : i < j.s.Q) : (stateRow j.r j.h o v i).kind.live := by
    have m : (stateRow j.r j.h o v i).kind = .member := (sur i g).1
    rw [m]; trivial
  have bond (i : ℕ) (g : i+1 < j.s.Q) :
      siblings (stateRow j.r j.h o v i) (stateRow j.r j.h o v (i+1)) true := by
    have link := j.glue_at (r:=true) cs.start.fund (run i (Nat.lt_of_succ_lt g))
      (by rw [(j.pitch_next o i).1]; exact run _ g) (cs.warm.trans date.le)
      (fun t y => by rw [(j.pitch_next o i).1]; exact (seen _ y).1.1.2 i g)
    rw [(j.pitch_next o i).1] at link
    exact link
  refine ⟨⟨⟨⟨lives,bond⟩,?_⟩,fun i g => ⟨(j.ground.letters _ (lives i g)).1,
    (sur _ g).1⟩⟩,fun i g => (sur i g).2⟩
  intro i g
  exact ((run i g).fixed (j.table cs.start.fund)).trans ((seen _ ⟨le_rfl,span⟩).1.2 i g)

theorem alive (v : Time) (h : v ∈ Set.Icc b (splitEnd j.s b)) :
    j.continuingRow o v := by
  let P := fun c : Config ℤ j.L.S =>
    Nineteen.cohort j.r (fun z _ => c z) o 0 ∧
    ∀ i < j.s.Q, (j.r.state (c (Nineteen.place j.s o i))).doomed = false
  refine row_induction (g:=j.h) j.gridline P ?_ h
  intro u d old
  rcases d.1.eq_or_lt with rfl|l
  · exact ⟨(cs.start.rows _ ⟨cs.before,le_rfl⟩).cohort,cs.okay⟩
  exact cs.extend l d.2 old

theorem finish : j.FinishSpan o a b k :=
  ⟨cs.room,cs.start,cs.endAt,cs.high,cs.dry,fun v d => (cs.alive v d).1⟩

end CutStart


end Stage

end
end Gacs.Paper.Frontier
