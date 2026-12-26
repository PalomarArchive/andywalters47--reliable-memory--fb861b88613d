module

public import Gacs.Paper.Frontier.CallerEdge

/-! §§16.4, 19.5 → §20.2. Every scalar source pitch is protected from the common late row to the next capture in its Finish interval. A later duplicate forces an incorrect Hold rail already at that row, outside any chosen two damage intervals. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Stage Live.Parity
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable {o : ℤ} {u b t w z : Time} {k i : ℕ}

theorem finish (fs : j.FinishSpan o u b k) (on : i < j.s.Q)
    (lo : b ≤ t) (hi : t ≤ splitEnd j.s b) :
    Protected a j (Nineteen.place j.s o i) b t :=
  ⟨fs.body on le_rfl lo hi,
    fun _ g => cold a j fs on g.1 (g.2.le.trans hi),
    fun _ g => idleAge a j fs on g.1 (g.2.trans hi)⟩

theorem stamp (fs : j.FinishSpan o u b k) (on : i < j.s.Q)
    (lo : b ≤ t) (hi : t ≤ splitEnd j.s b)
    (c : Nineteen.captures j.r j.h o t) (bit : Bool) :
    let x := Nineteen.place j.s o i
    (bank a.frame j.n (j.h x t)).narrow (Slot.box Slot.util bit) =
      (bank a.frame j.n (j.h x b)).narrow (Slot.box Slot.hold bit) :=
  deliverHold a j (finish a j fs on lo hi) (lateStart a j fs on) (young a j c on) bit

variable (e : j.Pending)
theorem afterCut (dup : e.Duplicate w z t) (near : b < z + j.s.high) : b ≤ t := by
  by_contra! h
  have q : t ≤ z+2*j.s.high :=
    (h.trans near).le.trans (add_le_add le_rfl (by rw [two_mul];exact le_self_add))
  exact (dup.fresh.2.1 z dup.step.le q).2.not_high dup.late

theorem incorrect (fs : j.FinishSpan e.y u b k) (dup : e.Duplicate w z t)
    (near : b < z + j.s.high) (hi : t ≤ splitEnd j.s b)
    {out : j.U.S} (mark : Changed (e.readAt w).2.1 out.2.1) (base : Fin 2 → ℕ) :
    ∃ (g : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
      let i := offset j.s g k
      let y := Nineteen.place j.s e.y i
      ¬Hits base i ∧
        (bank a.frame j.n (j.h y b)).narrow (Slot.box Slot.hold (Scalar.rail j.s g)) ≠
          Ribbon.symbols j.s a.scale out g k := by
  have lo := afterCut a j e dup near
  by_contra h
  apply failedSource a j e dup mark
  refine ⟨base,fun g k miss => ?_⟩
  have on : offset j.s g k < j.s.Q := Scalar.inside (s:=j.s) a.scale g k
  refine ⟨b,finish a j fs on lo hi,lateStart a j fs on,?_⟩
  by_contra ne
  exact h ⟨g,k,miss,ne⟩


end
end Gacs.Paper.Frontier.Caller

