module

public import Vote.Windows

/-! CLAUDE_1, 22 December 2026. The lab's ChargeJoin for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

structure Joined (h : Plan e) (i : ℕ) (bit value : Bool) (m : Fin 3) (u : Time) : Prop where
  path : Path h i u
  early : ∀ k, u < h.pa k
  day : age e i u < j.s.process
  records : Banks.Patch.Pair j.s m bit value (age e i u) (mem e i u)

theorem joined (left : Found h i bit value (alternative m false) u)
    (right : Found h i bit value (alternative m true) v) :
    Joined h i bit value m (max u v) := by
  have a : age e i u + 1 < j.s.process := left.when.symm ▸ arrived _ (funded j)
  have b : age e i v + 1 < j.s.process := right.when.symm ▸ arrived _ (funded j)
  have p : Path h i (max u v) := left.road.later (le_max_left _ _)
    (max_lt left.road.before right.road.before)
  have high : age e i (max u v) + 1 < j.s.process := by
    rcases le_total u v with l|l
    · rw [max_eq_right l];exact b
    rw [max_eq_left l];exact a
  have both (r : Fin 3) (ok : r ≠ m) :
      stated j.s r bit value (age e i (max u v)) (mem e i (max u v)) := by
    have other : ∀ r m : Fin 3, r ≠ m → r = alternative m false ∨ r = alternative m true := by decide
    rcases other r m ok with rfl|rfl
    · exact left.toLater (le_max_left _ _) p.before high
    exact right.toLater (le_max_right _ _) p.before high
  exact ⟨p,fun k => max_lt (left.early k) (right.early k),by omega,
    fun r ne => (both r ne).1,fun r ne => (both r ne).2.1,fun _ r ne => (both r ne).2.2,
    fun _ => by omega,fun _ => by omega⟩

theorem Joined.atTime (pair : Joined h i bit value m u) (lt : u ≤ t) (last : t < h.summit) :
    Banks.Patch.Pair j.s m bit value (age e i t) (mem e i t) := by
  refine pair.path.advance lt last (Banks.Patch.Pair j.s m bit value) pair.records ?_
  exact fun _ _ _ _ inc up move p =>
    p.next pair.path.on (funded j) (picked g).scale (Crossing.funded (picked g) j) inc up move

theorem Joined.station (pair : Joined h i bit value m u) (seen : Reading h t)
    (lt : t ≤ v) (last : v < h.summit) : Crossing.tag false (mem e i v).votes.order := by
  have day := (pair.early 2).trans ((h.process 2).order.trans seen.past)
  have late := (Crossing.relative j.s).1.trans (seen.available pair.path.on).1
  exact (pair.atTime (day.le.trans lt) last).live
    (late.trans (pair.path.mono _ _ day.le lt last.le))


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
