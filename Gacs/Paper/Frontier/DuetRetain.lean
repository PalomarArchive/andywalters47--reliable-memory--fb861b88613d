module

public import Gacs.Paper.Frontier.DuetRange
public import Gacs.Paper.Frontier.CurtainBallot
public import Gacs.Paper.Frontier.WorkBandReadChain

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Live.Parity
/-- On a retained pitch every actual issue after Legalize leaves
the three argument rails alone, even if another pitch was hit. -/
theorem retained {o : ℤ} (y : Fin 3) (bit : Bool)
    (uv : u ≤ v) (on : i < j.s.Q)
    (run : MemberRun j.A (point j o i) u v)
    (band : ∀ t ∈ Set.Icc u v,
      Warp.ready (localVisit j.s 0) ≤ heightAt j o i t ∧
      heightAt j o i t + 1 < j.s.process ∧
      (j.cell (j.h (point j o i) t)).2.core.val.addr.val = i) :
    Serving.plane j o v i (Slot.box (sourceRail y) bit) =
      Serving.plane j o u i (Slot.box (sourceRail y) bit) := by
  let A := Ribbon.receiver305 g
  let x := point j o i
  let idx := Slot.box (sourceRail y) bit
  let read := Caller.Field.pin A j idx
  have low : idx < 8 := Legal.smallRail y bit
  have small : idx < Live.Ribbon.count := low.trans_le (by decide)
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x uv
  have each (n : ℕ) (bound : n ≤ l.n) :
      read (j.h x (l.date n)) = read (j.h x u) := by
    induction n with
    | zero => rw [l.first]
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact congrArg read same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) l run bound same
      have held : j.h x w = j.h x (l.date n) := eq
      have left := (l.point prev).1
      have right := (l.point prev).2.1
      obtain ⟨hot,cool,site⟩ := band _ ⟨left,right⟩
      have live : (j.cell (j.h x (l.date n))).2.kind = .member :=
        run.live _ ⟨left,right⟩
      have kept : (j.cell (j.h x (l.date (n+1)))).2.kind = .member :=
        run.live _ ⟨(l.point bound).1,(l.point bound).2.1⟩
      have off : (A.frame.cell j.n (j.h x w)).2.core.val.age.val ≠ j.s.U-1 := by
        rw [held]
        have := (stages j.s).2
        change heightAt j o i (l.date n) ≠ j.s.U-1
        omega
      obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A act.called
        (show (j.cell (j.h x (l.date (n+1)))).2.kind.live by rw [kept];decide) off
      let z := Caller.Field.sampleAt A j o i w
      have face : z.center.head = Live.face (j.cell (j.h x (l.date n))).2
          (Caller.bank A.frame j.n (j.h x (l.date n))).fresh := by
        rw [← held];exact head
      have sameMem : z.center.old = Caller.bank A.frame j.n (j.h x (l.date n)) := by
        rw [← held];exact old
      have now : z.center.head.age = heightAt j o i (l.date n) := by rw [face];rfl
      have pos : z.center.head.addr = i := by rw [face];exact site
      have bound : j.s.compute ≤ z.center.head.age :=
        (Nat.le_add_right _ _).trans (hot.trans_eq now.symm)
      have reply := Legal.assigned (k:=idx) (s:=j.s) z adv aux
        (by rw [face];exact decide_eq_true live) bound (by rw [now];exact cool)
        (Or.inl (low.trans (by decide))) (cmd:=.keep) (by
          rw [now,pos]
          exact Legal.setsOfSilent (Legal.stableAfter A j on low hot))
      rw [sameMem] at reply
      exact (bits idx small).trans reply
  have good := each _ le_rfl
  rw [l.last] at good
  exact good

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

