module

public import Gacs.Paper.Frontier.RainGlassYoungMove

/-! On all stages, after a common nonmember print, no surviving member can be first to reverse from zero. This supplies the full retention predicate on an intact strip. -/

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
theorem Intact.whole (dry : Intact (a:=a) j o w h) (strip : Studio j o u w d)
    (span : t ∈ Set.Icc w h) (site : i < j.s.Q) :
    DatedCell (a:=a) j o w i t := by
  have initial := strip.live w ⟨strip.inside.le,le_rfl⟩
  have cap : ∃ n : ℕ, ⌊t⌋₊ ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n,cap⟩ := cap
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n less =>
    let x := pitch j o i
    obtain ⟨v,vt,sw,same,last⟩ := Thirteen.latest j.ground.regular.right
      j.ground.regular.finite x t
    by_cases start : w < v
    · refine DatedCell.hold (dry.move site start (vt.trans span.2) sw ?_
        (initial _ site).1.former) vt same
      intro y lo hi k on
      obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
      have mh : m ≤ n := le_trans (Nat.le_floor vt) cap
      exact less ⌊y⌋₊ (lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr hi) mh)
        ⟨lo,hi.le.trans (vt.trans span.2)⟩ on le_rfl
    have held : j.h x t = j.h x w := by
      by_contra ne
      obtain ⟨r,wr,rt,atR⟩ := change_between j.ground.regular.right span.1 ne
      exact start (wr.trans_le (last _ rt atR))
    refine DatedCell.hold ?_ span.1 held
    obtain ⟨m,base,_⟩ := initial i site
    refine ⟨?_,fun mem => (m.former mem).elim⟩
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    apply mul_right_cancel₀ pos.ne'
    change o+(i:ℤ)*j.s.B-index (atCell j.A ⟨pitch j o i,w⟩).toHead*j.s.B = o at base
    omega

theorem youngRail : YoungRailGoal := by
  intro g K a δ j o d u w h strip dry
  refine ⟨fun _ => j.s.Q,fun i site _ =>
    ⟨dry.range,dry.held i site,dry.seen i site,?_⟩⟩
  intro t span
  exact (dry.whole strip span site).early (span.2.trans_lt dry.soon)
end
end Gacs.Paper.Frontier.Cradle.Glass



