module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalPacked

/-! §§19.3–5. The primary stack at each member stays exactly
equal to its initial physical memory through Retrieve and
Compute. The timing uses that member's own first Process call.
No assumption on pending wide codec rows in this interval. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


def noGet (j : Task) := j.leg = none ∧ ∀ o, (j.assign o).get = o.get

theorem earlyJob (u : Visit) (c : Clock) : noGet (u.compute c) := by
  have prep (r t : ℕ) : noGet (u.prepare r t) := by
    unfold Visit.prepare
    dsimp only
    split
    · unfold Visit.legalize
      dsimp only
      split_ifs <;> exact ⟨rfl,fun _ => rfl⟩
    split_ifs <;> exact ⟨rfl,fun _ => rfl⟩
  have early (t : ℕ) : noGet (u.flags t) := by
    unfold Visit.flags
    dsimp only
    split_ifs <;> exact ⟨rfl,fun _ => rfl⟩
  unfold Visit.compute
  split_ifs <;> first | exact prep _ _ | exact early _ | exact ⟨rfl,fun _ => rfl⟩

theorem beforeGet (p : Plan) (md : p.mode = .guarded) (x : Sample)
    (g : (current x).head.age < x.s.process ∨ x.s.growing ≤ (current x).head.age) :
    (p.call x).effect.orders.get = none := by
  have u : noGet (Access.job p x) := by
    have e : ¬((visit p x).s.process ≤ (current x).head.age ∧
        (current x).head.age < (visit p x).s.growing) := fun y => (g.elim (fun low => low.not_ge y.1) (fun high => y.2.not_ge high))
    rw [Access.job,Visit.issue,ite_eq_right e]
    split
    · exact earlyJob _ _
    exact ⟨rfl,fun _ => rfl⟩
  have e : (Access.initialOps p.mode x).get = none := by
    rw [md,Access.initialOps]
    split
    · exact (Gacs.Paper.Uniform.Live.Deck23.stage_only _ _).2
    rename_i h
    exact absurd (by decide) h
  have q : (Access.carry p x).get = none := by
    simp only [Access.carry,Access.selected,u.1,carrying_none,Access.assigned,u.2,e]
  rw [Access.orders]
  change (endingOps p x).get = none
  have stays (o : Orders) : (finish o).get = o.get := rfl
  have held (o : Orders) (s : Level) (n : ℕ) : (hold s n o).get = o.get := by
    unfold hold
    split <;> rfl
  unfold endingOps
  dsimp only
  split_ifs <;> simp only [stays,held,q]


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded)
include h reads md

theorem untouchedStack (a : inside s.next i)
    (time : t < date s.next i s.next.process) (k : Piece s) :
    d.array v (x+i) (t+1) (payloadAt k) = d.array v (x+i) t (payloadAt k) := by
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have f := stages s.next
  have small := sides _ _ a
  unfold date at time
  have clk := (h.absolute t (by omega)).clock
  have old := (Seed.located clk root a).2
  have g := beforeGet p md (d.site v x t i).blur (by
    change Eval.age (d.site v x t i).blur < s.next.process ∨ s.next.growing ≤ Eval.age (d.site v x t i).blur
    rw [old]
    exact Wave.service d.period a (by unfold date; exact time))
  rw [Seed.arrayNext clk _ _ reads.cost]
  refine (Fin.append_left _ _ k).trans ?_
  simp only [Command.receive,Seed.activeOrder,expected,g]
  rfl

theorem initialWord (a : inside s.next i) (k : Piece s) :
    word v d x i s.next.process (.stack s.next.P) k.val = d.array v (x+i) 0 (payloadAt k) := by
  unfold word oldWord
  rw [part_piece _ k]
  suffices ∀ t ≤ date s.next i s.next.process,
      d.array v (x+i) t (payloadAt k) = d.array v (x+i) 0 (payloadAt k) from this _ le_rfl
  intro t b
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [untouchedStack h reads md a b k,ih (by omega)]

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

