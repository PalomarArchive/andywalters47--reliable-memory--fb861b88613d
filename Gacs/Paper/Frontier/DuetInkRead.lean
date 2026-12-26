module

public import Gacs.Paper.Frontier.DuetInkAction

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


/-- Pay for the actual physical read whether it began in the old
nonmember interval, after a regrant, or in a dormant interval. -/
theorem Watch.paidRead (watch : Watch (a:=a) j o i w h) (row : Polled j o w)
    (left : 0 < i) (right : i+1 < j.s.Q) (span : h ≤ w+reachSpan j.s)
    (read : PhysicalRead j.A (pitch j o i) q t)
    (old : (j.data (pitch j o i) q).kind ≠ .vac) (range : t ∈ Set.Ioc w h)
    (cost : q+j.s.low/4 ≤ t)
    (safe : ¬Exposure (a:=a) j o (pitch j o i) q t) (b : Bool) :
    (j.data (pitch j o i) t).kind ≠ .vac ∧
    (Caller.bank a.frame j.n (j.h (pitch j o i) t)).narrow (Slot.box Slot.util b) =
      (Caller.bank a.frame j.n (j.h (pitch j o i) q)).narrow (Slot.box Slot.util b) := by
  let x := pitch j o i
  have site : i < j.s.Q := by omega
  by_cases lat : (j.data x q).kind = .latent
  · have new : (j.data x t).kind ≠ .vac := fun v => safe (.inl ⟨lat,v⟩)
    exact ⟨new,savedStep read old new (.inl lat) b⟩
  have live : (j.data x q).kind.live := ⟨old,lat⟩
  have new : (j.data x t).kind ≠ .vac := (j.physical _ _ _ read.called).remains live
  refine ⟨new,?_⟩
  rcases le_total q w with le|le
  · have state : j.data x w = j.data x q := by
      exact congrArg (fun c => (j.cell c).2) (read.held w le range.1)
    refine savedStep read old new ?_ b
    change Settled (j.data x q)
    rw [←state]
    exact .inr (.inl ⟨(watch.seed i site).2,.inr (row.high i site)⟩)
  by_cases member : (j.data x q).kind = .member
  · refine savedStep read old new (.inr (.inr ⟨member,?_⟩)) b
    by_contra! late
    have home : belonging j.A o x q :=
      ⟨Classical.byContradiction fun diff => safe (.inr (.inl ⟨member,diff,late⟩)),member⟩
    have watchQ : arrives j.s i i q h := by simpa [arrives] using read.before.le.trans range.2
    have paid := regrants a j watch i site q le watchQ home
    exact (paid.trans_lt (watchQ.date.trans_lt watch.soon)).not_ge
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr late) zero_le) _)
  exact outerPaid read live member safe
    (watch.pollPaid row left right (cost.trans range.2) span le live member) b

end
end Gacs.Paper.Frontier.Cradle.Glass

