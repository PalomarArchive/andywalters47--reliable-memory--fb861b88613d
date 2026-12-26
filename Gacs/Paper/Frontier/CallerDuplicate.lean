module

public import Gacs.Paper.Frontier.CallerMark

/-! §§16.4,19.5,19.12 → §20.2. A repeated capture cannot follow the old occupied letter if the active program supplied the scalar coordinates for a tick change or a licensed erasure. Only the second capture needs a source trace. This applies at all lower floors, including the physical bottom. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Live.Parity
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (e : j.Pending) {u w t : Time}

theorem failedSource (dup : e.Duplicate u w t) {z : j.U.S}
    (mark : Changed (e.readAt u).2.1 z.2.1) : ¬FromHold a j e.y t z := by
  intro h
  exact different (P:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
    (Nineteen.block j.s j.L j.h e.y t) (e.readAt u) z mark
    (carries a j dup.fresh h) dup.same.symm

/-- No restrictions on neighbors, adjacent bits or the new Rand bit. The claim
is just that this header cannot have been committed to the indicated rails. -/
theorem failedStep (dup : e.Duplicate u w t) (i : Ten.Input j.U.S)
    (center : i.center = e.readAt u) (b : Bool) :
    ¬FromHold a j e.y t (b,j.U.Tr i) := by
  have live : i.center.2.1.kind ≠ .vac := by rw [center]; exact dup.active
  have m := event (a.frame.lev j.n) (a.frame.slots j.n) a.frame.program.rules
    (a.frame.args j.n) i live
  rw [center] at m
  exact failedSource a j e dup m

/-- When the undamaged columns do survive back to Growing, a duplicate
requires a concrete incorrect Hold coordinate on one of them. -/
theorem failedRail (dup : e.Duplicate u w t) {z : j.U.S}
    (mark : Changed (e.readAt u).2.1 z.2.1) (base : Fin 2 → ℕ)
    (earlier : ∀ i < j.s.Q, ¬Hits base i →
      ∃ r, Protected a j (Nineteen.place j.s e.y i) r t ∧
        j.s.growing ≤ (j.cell (j.h (Nineteen.place j.s e.y i) r)).2.core.val.age.val) :
    ∃ (g : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
      let i := offset j.s g k
      let y := Nineteen.place j.s e.y i
      ¬Hits base i ∧ ∃ r, Protected a j y r t ∧
        j.s.growing ≤ (j.cell (j.h y r)).2.core.val.age.val ∧
        (bank a.frame j.n (j.h y r)).narrow (Slot.box Slot.hold (Scalar.rail j.s g)) ≠
          Ribbon.symbols j.s a.scale z g k := by
  by_contra h
  apply failedSource a j e dup mark
  refine ⟨base,fun g k miss => ?_⟩
  obtain ⟨r,p,q⟩ := earlier _ (Scalar.inside (s:=j.s) a.scale g k) miss
  refine ⟨r,p,q,?_⟩
  by_contra ne
  exact h ⟨g,k,miss,r,p,q,ne⟩


end
end Gacs.Paper.Frontier.Caller

