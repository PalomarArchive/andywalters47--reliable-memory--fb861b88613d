module

public import Gacs.Paper.Gap15.ClockDoomRead

/-! G · §16.4 → §20.2. A live continuation of a doomed terminal row cannot update its centre. -/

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
namespace Doom

open Seventeen.Locus
variable {j}


def coldRow (j : Stage p e) (o : ℤ) (a : Time) :=
  (∀ y, belonging j.A o y a → (j.r.state (j.h y a)).frozen.val = 0) ∧
  ∀ u, u ≤ a → a < u+j.s.high → members j.r j.h o u ∧
    (∀ y, belonging j.A o y u → (j.r.state (j.h y u)).doomed = true) ∧
    ∀ y, belonging j.A o y u → (j.r.state (j.h y u)).addr.val = center j.s →
      ∃ d, ((j.data y u).doomDepth d).val = healSpan

/-- In the last dwell of a cold marked row no mark is dropped. -/
theorem coldRow.unclear (g : coldRow j o a) (now : belonging j.A o x u) (ua : u ≤ a) (near : a < u+j.s.high) :
    ¬Control.cleared (j.inputAt x u) :=
  beforeClear now (g.2 u ua near).2.1 ((g.2 u ua near).2.2 x now)

theorem continuation (start : closedRow j o (atTime j.h a)) (cold : coldRow j o a)
    (past : ∀ z ∈ Set.Ico a t, closedRow j o (atTime j.h z))
    (lt : a < t) (sw : switch j.h x t) (safe : guard j.M j.h x t true)
    (old : ∀ w ∈ Set.Ico a t, belonging j.A o x w)
    (after : (atCell j.A ⟨x,t⟩).kind.live) :
    belonging j.A o x t ∧ shut (j.r.state (j.h x t)) ∧
      (j.r.state (j.h x t)).addr.val ≠ center j.s := by
  obtain ⟨u,ut,upper,eq,step⟩ := callAt (j:=j) lt sw safe (fun w h => (old w h).2)
  have prev := old _ ⟨le_max_left a u,max_lt lt ut⟩
  have before : belonging j.A o x u := by
    change Twelve.origin x (j.r.state (j.h x u)).toHead = o ∧
      (j.r.state (j.h x u)).kind = .member
    rw [eq]
    exact prev
  have pair : shut (j.r.state (j.h x u)) ∧ peers (j.inputAt x u) := by
    rcases le_total a u with au|ua
    · exact ⟨past u ⟨au,ut⟩ x before.1 before.2,partners before (past u ⟨au,ut⟩)⟩
    rw [max_eq_left ua] at eq prev
    refine ⟨?_,Or.inl ?_⟩
    · rw [eq];exact start x prev.1 prev.2
    change (j.r.state (j.h x u)).frozen.val = 0
    rw [eq]
    exact cold.1 x prev
  have stay : ¬Control.relief (j.inputAt x u) := by
    rcases le_total a u with au|ua
    · exact beforeSeal before (.inr (fun _ own => past u ⟨au,ut⟩ _ own.1 own.2))
    exact beforeSeal before (.inl (cold.2 u ua (lt.trans upper)).1)
  have quiet : (j.r.state (j.h x u)).addr.val ≠ center j.s → ¬Control.cleared (j.inputAt x u) := by
    intro out
    rcases le_total a u with au|ua
    · exact beforeClear before (fun y own => (past u ⟨au,ut⟩ y own.1 own.2).2.1) fun mid => (out mid).elim
    exact cold.unclear before ua (lt.trans upper)
  obtain ⟨outside,loc,m,stable⟩ := sealed_call step before.2 after pair.1 pair.2 stay quiet
  have same : (j.r.state (j.h x t)).addr = (j.r.state (j.h x u)).addr := loc
  refine ⟨⟨?_,m⟩,stable,?_⟩
  · change x - (j.r.state (j.h x t)).addr.val*j.s.B = o
    rw [same]
    exact before.1
  rw [same]
  exact outside
end Doom


end Stage

end
end Gacs.Paper.Frontier
