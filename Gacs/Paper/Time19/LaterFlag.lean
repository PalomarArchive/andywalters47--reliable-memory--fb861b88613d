module

public import Gacs.Paper.Time19.LaterMask

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}
variable {g : Goal} {j : Stage (installed g) g.val} {i : ℕ} {k y : Time}
    (b : Stretch j o lo hi pivot) (h : Later j o lo hi i k t y)

def accurate (j : Stage (installed g) g.val) (bit : Bool) (y date : Time) (x : j.L.S) :=
  (date < y → start j.s < (j.A.F x).age.val →
    (saved (Ribbon.receiver305 g) j x).1 = false) ∧
  (y ≤ date → saved (Ribbon.receiver305 g) j x = (true,bit))

theorem accurate.shift {x : j.L.S} {bit : Bool} (a : accurate j bit y w x)
    (e : y ≤ w ↔ y ≤ q) : accurate j bit y q x :=
  ⟨fun early => a.1 (lt_of_not_ge fun l => early.not_ge (e.mp l)),fun late => a.2 (e.mpr late)⟩

include b h

theorem Later.low {bit : Bool} (stop : q ≤ hi) (young : level j o q ≤ start j.s) :
    accurate j bit y q (j.h o q) := by
  obtain ⟨a,c⟩ := clearTime (s:=j.s) (Frontier.Caller.Field.charge (Ribbon.receiver305 g) j)
  exact ⟨fun _ e => (young.not_gt e).elim,
    fun d => ((a.trans c).not_ge ((h.past b stop d).trans young)).elim⟩

theorem Later.beforeRead (pre : v < y) (stamp : switch j.h o v)
    (early : lo ≤ q) (call : PhysicalRead j.A o q v)
    (old : accurate j (j.L.L.rand (j.h o t)) y q (j.h o q)) :
    (nextPair j.s (level j o q) (saved (Ribbon.receiver305 g) j (j.h o q))
      (j.L.L.rand (j.h o q)) (left j o q)).1 = false := by
  have before : q < t := lt_of_not_ge fun late =>
    pre.not_ge (h.read.2.2 _ (late.trans_lt call.before) stamp)
  unfold nextPair
  by_cases cold : level j o q < cleared j.s
  · rw [ite_eq_left cold]
  rw [ite_eq_right cold,ite_eq_right (fun hint => (h.waiting b early before hint.1).not_ge hint.2.2)]
  exact old.1 (call.before.trans pre)
    ((clearTime (s:=j.s) (Frontier.Caller.Field.charge (Ribbon.receiver305 g) j)).1.trans_le (le_of_not_gt cold))

omit b in
theorem Later.inRead (call : PhysicalRead j.A o q y)
    (old : accurate j (j.L.L.rand (j.h o t)) y q (j.h o q)) :
    nextPair j.s (level j o q) (saved (Ribbon.receiver305 g) j (j.h o q))
      (j.L.L.rand (j.h o q)) (left j o q) = (true,j.L.L.rand (j.h o t)) := by
  have after : t ≤ q := le_of_not_gt fun low => call.stable t low h.read.1 h.second.2.1
  have eq : j.h o q = j.h o t := throughout j.ground.regular.right h.read after call.before
  have age := (phaseAt (j:=j) eq).trans h.two.1
  have count := (countAt (j:=j) eq).trans h.two.2
  obtain ⟨a,c⟩ := clearTime (s:=j.s) (Frontier.Caller.Field.charge (Ribbon.receiver305 g) j)
  have fresh := old.1 call.before (show start j.s < level j o q by rw [age];exact a.trans c)
  rw [nextPair,ite_eq_right (show ¬level j o q < cleared j.s from by omega),
    ite_eq_left ⟨age,fresh,count.le⟩,eq]

theorem Later.afterRead (post : y < v) (stop : v ≤ hi) (call : PhysicalRead j.A o q v)
    (old : accurate j (j.L.L.rand (j.h o t)) y q (j.h o q)) :
    nextPair j.s (level j o q) (saved (Ribbon.receiver305 g) j (j.h o q))
      (j.L.L.rand (j.h o q)) (left j o q) = (true,j.L.L.rand (j.h o t)) := by
  have after : y ≤ q := le_of_not_gt fun low => call.stable y low post h.read.2.1
  have past := h.past b (call.before.le.trans stop) after
  have clear := (clearTime (s:=j.s) (Frontier.Caller.Field.charge (Ribbon.receiver305 g) j)).2
  rw [nextPair,ite_eq_right (by omega),old.2 after,ite_eq_right (by simp)]

end
end Gacs.Paper.Frontier.Time19
