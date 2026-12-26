module

public import Gacs.Paper.Frontier.DuetRegrants

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

/-- Only this physical pitch has to stay live. The clock proof permits
losses and regrants at every other address. -/
theorem Watch.span (guard₀ : Watch (a:=a) j o i w h)
    (row : Studio j o u w d) (site : i < j.s.Q) (start : w ≤ h)
    (held : ∀ t ∈ Set.Icc w h, (j.data (pitch j o i) t).kind.live) :
    Span (a:=a) j (pitch j o i) w h := by
  let x := pitch j o i
  have lights (t : Time) (bound : t ≤ h) : arrives j.s i i t h := by simpa [arrives] using bound
  have seen := fun t (k : t ∈ Set.Ioc w h) => guard₀.clear i site t k.1 (lights _ k.2)
  refine ⟨start,held,seen,?_⟩
  intro t range member
  have home : Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o := by
    let P := fun c : j.L.S => Twelve.colony x (j.cell c).2.core.val.toHead = o
    have began : P (j.h x w) := (row.live w ⟨row.inside.le,le_rfl⟩ i site).2.1
    change P (j.h x t)
    by_contra away
    obtain ⟨v,after,vt,sw,bad,good⟩ := Seventeen.firstExit (P:=P) j.ground.regular.right
      j.ground.regular.finite range.1 began away
    have last := vt.trans range.2
    obtain ⟨q,book⟩ := Splice.capture (a:=w) j x (fun y l =>
      held y ⟨l.1,l.2.trans last⟩) (seen v ⟨after,last⟩) after sw
    have late := max_lt after book.before
    have eq : j.h x (max w q) = j.h x q := book.held _ (le_max_right _ _) late
    have prior : P (j.h x q) := eq ▸ good _ (le_max_left _ _) late
    have old : (j.data x q).kind.live := by
      unfold Stage.data;rw [←eq];exact held _ ⟨le_max_left _ _,late.le.trans last⟩
    have live := held _ ⟨after.le,last⟩
    have funds := affordable (s:=j.s) (Stage.Pending.room_of_width j.s a.margins.smallGap)
    have change₀ := (j.table funds).switch _ _ (Table.vertical book.called old live)
    have same := live_index change₀ live
    apply bad
    change x-index (j.A.F (j.A.h x v)).toHead * j.s.B = o
    rw [←same]
    exact prior
  have own : belonging j.A o x t :=
    ⟨((Twelve.placed x _ (j.data x t).core.property).1 member).symm.trans home,member⟩
  have cost := regrants a j guard₀ i site t range.1 (lights t range.2) own
  by_contra! late
  exact (cost.trans_lt (range.2.trans_lt guard₀.soon)).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr late) zero_le) _)
end
end Gacs.Paper.Frontier.Cradle.Glass

