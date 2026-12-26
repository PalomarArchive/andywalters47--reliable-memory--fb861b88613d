module

public import Gacs.Paper.Frontier.RainGlassYoungEdges

/-! The exact pre-switch input stays in range. The first switch to membership costs no age. Subsequent increases each pay one lower dwell on that address. -/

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
theorem DatedCell.hold (old : DatedCell (a:=a) j o w i q)
    (up : q ≤ t) (eq : j.h (pitch j o i) t = j.h (pitch j o i) q) :
    DatedCell (a:=a) j o w i t := by
  let X := pitch j o i
  change index (j.cell (j.h X t)).2.core.val.toHead = (i:ℤ) ∧
    ((j.cell (j.h X t)).2.kind = .member →
    w+((j.cell (j.h X t)).2.core.val.age.val:Time)*j.s.low ≤ t)
  rw [show j.h X t = _ from eq]
  exact ⟨old.1,fun mem => (old.2 mem).trans up⟩

theorem Intact.move (dry : Intact (a:=a) j o w h) (site : i < j.s.Q)
    (start : w < t) (finish : t ≤ h) (fired : switch j.h (pitch j o i) t)
    (before : ∀ y, w ≤ y → y < t → ∀ k < j.s.Q, DatedCell (a:=a) j o w k y)
    (former : (j.data (pitch j o i) w).kind ≠ .member) :
    DatedCell (a:=a) j o w i t := by
  let x := pitch j o i
  have seen := dry.seen i site t ⟨start,finish⟩
  have vis := (seen t le_rfl (lt_add_of_pos_right _
    (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨z,atZ,interval,_⟩ := prior j.ground.regular.finite (zero_le.trans_lt start) fired
  have left := max_lt start interval.1
  have eq : j.h x (max w z) = j.h x z :=
    throughout j.ground.regular.right interval (le_max_right _ _) left
  have occupied : j.M.L.present (j.h x z) := by
    rw [←eq]
    exact (a.design.present _ _).mpr
      (dry.held i site _ ⟨le_max_left _ _,left.le.trans finish⟩).1
  obtain ⟨q,zq,k,_,same,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite atZ interval occupied vis
  change j.h x q = j.h x z at same
  have qt : q < t := (lt_add_of_pos_right _ (div_pos j.M.P.pos (by norm_num) :
    0 < j.M.P.lower/4)).trans_le k
  have use : (j.data x q).kind.live := by
    unfold Stage.data
    rw [same,←eq]
    exact dry.held _ site _ ⟨le_max_left _ _,left.le.trans finish⟩
  have now := dry.held i site t ⟨start.le,finish⟩
  have funds := Gap15.affordable (s:=j.s)
    (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have step := (j.table funds).switch _ _ (Table.vertical call use now)
  have addr := (before _ (le_max_left _ _) left _ site).1
  refine ⟨(live_index step now).symm.trans ?_,fun member => ?_⟩
  · change index (j.cell (j.h x q)).2.core.val.toHead = (i:ℤ)
    rw [same,←eq]
    exact addr
  rcases step with stay|cut
  · have old : (j.data x q).kind = .member := stay.1.trans member
    have wz : w < z := by
      by_contra! e
      apply former
      change (j.cell (j.h x w)).2.kind = .member
      rw [←max_eq_left e,eq,←same]
      exact old
    have past := before z wz.le interval.1 i site
    have then₀ : (j.data x z).kind = .member := by
      unfold Stage.data;rw [←same];exact old
    have all := before q (wz.le.trans zq.le) qt
    have young := (all _ site).early ((qt.le.trans finish).trans_lt dry.soon) old
    have less : posAge j x q < j.s.U-1 := by
      have := half j.s
      change posAge j x q < _ at young
      omega
    have bound : posAge j x t ≤ posAge j x q+1 :=
      earlyHeight j (j.physical _ _ _ call) old (dry.youngSide site (qt.le.trans finish) all)
        less member
    have age : posAge j x q = posAge j x z :=
      congrArg (fun c => (j.cell c).2.core.val.age.val) same
    have last : z+j.s.low ≤ t :=
      Fourteen.lower j.ground.tests atZ interval occupied (own_guard _ vis)
    rw [age] at bound
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr bound) zero_le) w) ?_
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left (past.2 then₀) _).trans last
  have zero : posAge j (pitch j o i) t = 0 := (finish_survives cut now).2.1
  rw [zero,Nat.cast_zero,zero_mul,add_zero]
  exact start.le
end
end Gacs.Paper.Frontier.Cradle.Glass

