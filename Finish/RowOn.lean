module

public import Finish.Shift
public import Gacs.Paper.S19.Candidate

/-! CLAUDE_1, 23 December 2026. §§16.4, 17.2. A full member row read with the clocks of the present window. In a
late window its sites also carry no mark. With the stored clock this is exactly the old full row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Thirteen Nineteen SelfOrg
open scoped Classical
set_option linter.concreteInstances false
variable {s : Level} {L A : Layer}

def rowOn [Shift] (r : Reader s L A) (h : History ℤ L.S) (x : ℤ) (t : Time) :=
  Thirteen.full (stateRow r h x t) ∧ onePeriodOn true (stateRow r h x t) s.Q ∧
    ∀ i < s.Q, (L.L.present (h (Nineteen.place s x i) t) ∧ serene (stateRow r h x t i)) ∧
      (stateRow r h x t i).kind = .member

theorem members.rowOn {r : Reader s L A} {h : History ℤ L.S} {x : ℤ} {t : Time}
    (m : members r h x t) : @Gacs.Paper.Frontier.rowOn s L A ⟨0⟩ r h x t :=
  ⟨m.1,m.2.1,fun i g => ⟨⟨(m.2.2 i g).1,plain_calm _⟩,(m.2.2 i g).2⟩⟩

theorem rowOn.plain {r : Reader s L A} {h : History ℤ L.S} {x : ℤ} {t : Time}
    (m : @Gacs.Paper.Frontier.rowOn s L A ⟨0⟩ r h x t) : members r h x t :=
  ⟨m.1,m.2.1,fun i g => ⟨(m.2.2 i g).1.1,(m.2.2 i g).2⟩⟩

theorem rowOn.cohort [Shift] {r : Reader s L A} {h : History ℤ L.S} {x : ℤ} {t : Time}
    (m : Gacs.Paper.Frontier.rowOn r h x t) : Nineteen.cohort r h x t :=
  ⟨m.1,fun i g => ⟨(m.2.2 i g).1.1,(m.2.2 i g).2⟩⟩

/-- The row a healed colony shows: whole and in one period. In a late window the scar may keep marks, which no
rule lifts before the turnover, so nothing is said about them. -/
def wholeOn [Shift] (r : Reader s L A) (h : History ℤ L.S) (x : ℤ) (t : Time) :=
  Thirteen.full (stateRow r h x t) ∧ onePeriodOn true (stateRow r h x t) s.Q ∧
    ∀ i < s.Q, L.L.present (h (Nineteen.place s x i) t) ∧ (stateRow r h x t i).kind = .member

theorem rowOn.whole [Shift] {r : Reader s L A} {h : History ℤ L.S} {x : ℤ} {t : Time}
    (m : Gacs.Paper.Frontier.rowOn r h x t) : wholeOn r h x t :=
  ⟨m.1,m.2.1,fun i g => ⟨(m.2.2 i g).1.1,(m.2.2 i g).2⟩⟩

theorem wholeOn.still [z : Shift] {r : Reader s L A} {h : History ℤ L.S} {x : ℤ} {t : Time}
    (m : wholeOn r h x t) (e : z.back = 0) : Gacs.Paper.Frontier.rowOn r h x t :=
  ⟨m.1,m.2.1,fun i g => ⟨⟨(m.2.2 i g).1,.inl e⟩,(m.2.2 i g).2⟩⟩

theorem wholeOn.cohort [Shift] {r : Reader s L A} {h : History ℤ L.S} {x : ℤ} {t : Time}
    (m : wholeOn r h x t) : Nineteen.cohort r h x t := ⟨m.1,m.2.2⟩

end Gacs.Paper.Frontier
