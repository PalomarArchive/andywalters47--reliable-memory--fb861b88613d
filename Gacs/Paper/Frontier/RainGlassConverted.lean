module

public import Gacs.Paper.Frontier.RainGlassWriter
public import Gacs.Paper.Frontier.RainGlassTwo

/-! A full uninterrupted fresh conversion decodes to a genuine initial letter of the physical colour. The input specifies no prior ages, program states, registered colour or ballot properties. -/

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
theorem converted : ConvertedGoal := by
  intro g j init o h row c body
  let a := Ribbon.receiver305 g
  have funds := Gap15.affordable (s:=j.s)
    (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have size := (stages j.s).1
  have mark : (j.data o h).kind = .member := by
    have old : (j.data (Nineteen.place j.s o 0) h).kind = .member :=
      (row.2 0 (show 0 < j.s.Q by omega)).2
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using old
  have lag : 1200*(j.s.Q:Time)*j.s.high < h := by
    by_contra! small
    have early := c.tooSoon funds init le_rfl small (by rw [mark];decide)
    exact Kind.noConfusion (mark.symm.trans early.1)
  obtain ⟨v,w,win⟩ := dates j.s lag
  obtain ⟨d,done⟩ := win.writer (a:=a) c body funds row
  have wh := le_self_add.trans win.berth.le
  have past : v+j.s.high < w :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) win.back
  obtain ⟨u,record⟩ := c.record funds init wh past done
  have ok : Checkpoints j o u w := by
    intro start t opens paid ends
    have units : (1:Time) ≤ j.s.Q := by exact_mod_cast (show 1 ≤ j.s.Q by omega)
    apply c.strip (ends.trans wh) (record.floor.trans opens)
    rw [←paid]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((by norm_num : (268:Time) ≤ 10000000).trans
        (le_mul_of_one_le_right zero_le units)) zero_le) _
  have route := youngRail a j record (win.intact c body)
  refine ⟨_,signed g j record (two a j record funds ok) route,d,?_⟩
  intro i site
  obtain ⟨run⟩ := win.suffix (a:=a) c body le_rfl wh site
  exact (Splice.flows (Splice.fixed j) run).symm.trans
    (record.live w ⟨record.inside.le,le_rfl⟩ i site).2.2
end
end Gacs.Paper.Frontier.Cradle.Glass


