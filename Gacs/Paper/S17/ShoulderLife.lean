module

public import Gacs.Paper.S17.WarmRepair
public import Gacs.Paper.S17.Clean

/-! §14.22 → §17.2. Actual service reads along an undamaged completed colony. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- All pitches are members of one ordinary work period at each
date of this guard interval. No outside ports are constrained. -/
structure Solid (j : Stage p d) (x : ℤ) (a b : Time) : Prop where
  order : a ≤ b
  guard : j.pitchGuard x a b
  row : ∀ t ∈ Set.Icc a b, members j.r j.h x t

namespace Solid
variable (h : j.Solid x a b)
include h

/-- A full ordinary row gives an uninterrupted tested member life. -/
theorem run (g : k < j.s.Q) : MemberRun j.A (Nineteen.place j.s x k) a b :=
  ⟨j.ground,h.order,fun w t => ((h.row w t).2.2 k g).2,h.guard k g⟩

/-- When a physical peer is a member, the raw fields at that port
come from this very peer. The adjacency bit is also high. -/
theorem port {r : Bool} (g : k < j.s.Q) (i : t ∈ Set.Icc a b)
    (other : member j.A (near j.A (Nineteen.place j.s x k) r) t) :
    let y := Nineteen.place j.s x k
    let u := readAt j.fields y t
    ((j.A.F (j.A.h y t)).color = (j.A.F (j.A.h (near j.A y r) t)).color → u.adjacent r) ∧ u.side r = j.fields.repair (j.h (near j.A y r) t) := by
  let y := Nineteen.place j.s x k
  let w := Fields.nearby (A:=j.A) y t
  refine ⟨fun link => ?_,congrArg j.fields.repair
    (j.raw_at ((h.run g).live t i) other (h.guard k g t i))⟩
  have seen := (j.contact_at ((h.run g).live t i) other (h.guard k g t i)).1 link
  change (ports j.M.L w).adjacent r = true at seen
  simp only [ports] at seen
  split at seen
  · exact seen
  contradiction

/-- The last raw port at an endpoint is irrelevant to exposure. -/
theorem covered (g : k < j.s.Q) (i : t ∈ Set.Icc a b) :
    ¬anyExposed (readAt j.fields (Nineteen.place j.s x k) t) := by
  rintro ⟨r,_,unpaired,raw⟩
  rcases j.pitch_link g (h.row t i) r with edge|⟨other,link,_⟩
  · exact raw (.inl ⟨(h.run g).live t i,edge⟩)
  obtain ⟨seen,letter⟩ := h.port g i other
  apply unpaired
  refine ⟨seen link.2.2.2.1,?_⟩
  change siblings _ (((readAt j.fields (Nineteen.place j.s x k) t).side r).toCell) r
  rw [letter]
  exact link
end Solid
end Stage

end
end Gacs.Paper.Frontier
