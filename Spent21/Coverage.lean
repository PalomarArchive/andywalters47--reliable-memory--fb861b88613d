module

public import Spent21.Stock
public import Gacs.Paper.Frontier.DuetCutoffCoverage
public import Gacs.Paper.Frontier.DuetRegrants

/-! Reversed windows carry empty columns but the front still tests
every requested read. All observed endpoints are late enough for the
local ReturnWindow. Regrants are paid before Compute. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


namespace ReturnRow
variable (seed : ReturnRow j o p b t a w dye)
include seed

theorem web (start : w ≤ u) (done : v ≤ t)
    (after : 4*j.s.high ≤ u) (short : v ≤ u+4000000000*j.s.high) :
    j.watchedRow o u v := by
  have room : p+3*j.s.high ≤ u :=
    (add_le_add seed.start (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 267) zero_le)).trans (seed.ready.le.trans start)
  obtain ⟨h,eu⟩ := exists_add_of_le after
  let l := h+2*j.s.high
  have sum : l+2*j.s.high = u := by unfold l;rw [eu];ring
  have old : 2*j.s.high ≤ l := le_add_self
  have span : v ≤ l+reachSpan j.s := by
    apply short.trans
    rw [←sum,add_assoc,←add_mul]
    unfold reachSpan
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2+4000000000 ≤ 10000000*j.s.Q by have := reach_modulus j.s;omega))
      zero_le) _
  intro i left
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans after,?_⟩
  intro y near z order last
  have small : |y-pitch j o i| ≤ (j.s.B:ℤ) := by
    rcases near with rfl|⟨r,rfl⟩
    · change |pitch j o i - pitch j o i| ≤ _;simp
    change |Ten.shift (pitch j o i) r j.s.B - pitch j o i| ≤ _
    cases r <;> simp [Ten.shift]
  have date : l < z+j.s.high := by
    change u < z+3*j.s.high at order
    rw [←sum,show z+3*j.s.high = z+j.s.high+2*j.s.high by ring] at order
    exact lt_of_add_lt_add_right order
  have late : p ≤ v := (lt_of_add_lt_add_right (room.trans_lt order)).le.trans last
  exact strip_test (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl
    (seed.window.clear _ done (late.trans le_self_add) i left) old span (y:=pitch j o i) (by simp) small date last

theorem coverage (start : w ≤ u) (stop : v ≤ t) :
    Coverage (g:=g) j o u v := by
  constructor
  · intro A B early endAt floor span
    refine ⟨floor,span,?_⟩
    intro i site x near
    rcases le_or_gt A B with order|rev
    · have past : p ≤ B :=
        seed.start.trans (le_self_add.trans (seed.ready.le.trans (start.trans (early.trans order))))
      have area : Search j.s j.L j.h (pitch j o i) A B :=
        ⟨seed.window.clear B (endAt.trans stop) (past.trans le_self_add) i site,floor,span⟩
      exact ⟨strip_scan (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl rfl
        j.ground area.dry floor span _ near,fun y r => j.see area near r.1 r.2⟩
    have enough : j.s.high ≤ A :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans floor
    exact ⟨⟨j.ground,rfl,rfl,rfl,enough,
      fun _ h _ => (rev.not_ge (h.1.le.trans h.2)).elim,
      fun _ _ h => (rev.not_ge (h.1.trans h.2)).elim⟩,
      fun _ h => (rev.not_ge (h.1.trans h.2)).elim⟩
  exact fun first last floor short => seed.web (start.trans first) (last.trans stop) floor short

theorem young (start : w ≤ v) (last : v ≤ t)
    (soon : v < w+(j.s.compute:Time)*j.s.low) (on : i < j.s.Q)
    (mem : belonging j.A o (pitch j o i) v) :
    posAge j (pitch j o i) v < j.s.compute := by
  let A := Ribbon.receiver305 g
  have ahead := seed.floor.trans (le_self_add.trans seed.past.le)
  have pw := seed.start.trans (le_self_add.trans seed.past.le)
  have watch : Watch (a:=A) j o i w v := by
    refine ⟨ahead,soon,?_,?_⟩
    · intro l site z early cone
      exact seed.window.view (cone.date.trans last) ((pw.trans early.le).trans le_self_add)
        (ahead.trans early.le) site
    intro l site
    have stock := ((seed.voted l site).1.1 w seed.past le_rfl).1
    exact ⟨stock.live,stock.former⟩
  have paid := regrants A j watch i on v start (by simp [arrives]) mem
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)

end ReturnRow

end
end Gacs.Paper.Frontier.Cradle.Glass

