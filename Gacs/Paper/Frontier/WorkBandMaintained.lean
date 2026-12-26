module

public import Gacs.Paper.Frontier.WorkBandDecideAt

/-! §13.2 → §20.4. A post-decision correction may copy either growth bit. The donor has to be another member. Uniform masked results are preserved even when each track has an independent source. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Decision
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots
variable {arg : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

open Control

theorem growth {input : Ten.Input (Control.S s)} {out : Control.D s}
    (f : Control.Follows input out) (member : input.center.2.kind = .member)
    (kept : out.kind = .member) (safe : (cells input).center.age.val < s.U-1) :
    out.core.val.growing =
      if (cells input).center.age.val = s.process then
        fun k => !input.center.2.result.doomed && input.center.2.result.growing k
      else fun k => !(keepDoom input) && keepGrow input k := by
  have live : input.center.2.kind.live := by rw [member];trivial
  have next : out.kind.live := by rw [kept];trivial
  have ne : ¬ending input := fun x => safe.ne x.1
  have turn := ((f.survivor live next).2.resolve_right (fun n => ne n.1)).2
  obtain ⟨d,eq⟩ := f.on next.1
  rw [eq,put_core,turn]
  have notCut : ¬atCut input := safe.ne
  change (if Control.decision input then
    fun k => !input.center.2.result.doomed && input.center.2.result.growing k
    else if input.center.2.kind = .member then fun k => !(keepDoom input) && keepGrow input k
      else (cells input).center.growing) = _
  simp only [Control.decision,notCut,not_false_eq_true,member,and_self,and_true,ite_true]


/-- A processed member takes the logical tone of the recorded result.
On later calls the left growth count carries its correction. -/
theorem tone {input : Ten.Input (Control.S s)} {out : Control.D s}
    (f : Control.Follows input out) (member : input.center.2.kind = .member)
    (kept : out.kind = .member) (safe : (cells input).center.age.val < s.U-1) :
    out.core.val.dominant =
      if (cells input).center.age.val = s.process then input.center.2.result.color
      else keepTone input := by
  have live : input.center.2.kind.live := by rw [member];trivial
  have next : out.kind.live := by rw [kept];trivial
  have ne : ¬ending input := fun x => safe.ne x.1
  have turn := ((f.survivor live next).2.resolve_right (fun n => ne n.1)).2
  obtain ⟨d,eq⟩ := f.on next.1
  rw [eq,put_core,turn]
  have notCut : ¬atCut input := safe.ne
  have h : input.center.2.sprout.kind ≠ .germ := by
    change input.center.2.kind ≠ .germ
    rw [member]; decide
  change dominantStep input = _
  rw [dominantStep,ite_eq_left h]
  simp only [Control.decision,notCut,not_false_eq_true,member,and_self,and_true,ite_true]

def markedAs (z : Control.Decision) (x : Control.D s) :=
  x.core.val.doomed = z.doomed ∧
  x.core.val.growing = (fun k => !z.doomed && z.growing k) ∧
  x.core.val.dominant = z.color

theorem holdsBit {input : Ten.Input (Control.S s)} {v : Bool} {pick : Control.D s → Track Bool}
    (center : (pick input.center.2).field = v)
    (side : ∀ r, fieldPort input r → (pick (input.side r).2).field = v) :
    fieldBit input pick = v := by
  unfold fieldBit
  split
  · rename_i h; exact side false h.1
  split
  · rename_i h; exact side true h.1
  exact center

theorem maintainDecision {input : Ten.Input (Control.S s)} {out : Control.D s}
    (f : Control.Follows input out) (mem : input.center.2.kind = .member)
    (kept : out.kind = .member) (early : (cells input).center.age.val+2 < s.U)
    (z : Control.Decision) (moving : (cells input).center.age.val ≠ 0)
    (direct : (cells input).center.age.val = s.process → input.center.2.result = z)
    (held : (cells input).center.age.val ≠ s.process → markedAs z input.center.2)
    (partners : steady s (cells input).center.age.val →
      ∀ r, fieldPort input r → markedAs z (input.side r).2) : markedAs z out := by
  have safe : (cells input).center.age.val < s.U-1 := by omega
  unfold markedAs
  rw [Ballot.latch f mem kept safe,growth f mem kept safe,tone f mem kept safe]
  split
  · rename_i h
    rw [direct h]
    exact ⟨rfl,rfl,rfl⟩
  rename_i h
  have old := held h
  have same : keepDoom input = z.doomed := by
    unfold keepDoom
    split
    · rename_i p
      exact holdsBit old.1 (fun k y => (partners p.1 k y).1)
    exact old.1
  have stable : keepTone input = z.color := by
    unfold keepTone Lantern.physical
    split
    · rename_i phase
      split
      · rename_i pass; exact (partners phase.1 false pass.1).2.2
      split
      · rename_i pass; exact (partners phase.1 true pass.1).2.2
      exact old.2.2
    exact old.2.2
  have mark : headDoom input = z.doomed := by
    by_cases c : cleared input
    · have hi := c.late
      obtain ⟨k,g,off⟩ := cleared.donor _ c early
      exact (headDoom_cleared input c).trans (off.symm.trans (partners (steady_late hi) k g.1).1)
    exact (headDoom_nonzero input moving safe.ne c).trans same
  refine ⟨mark,?_,stable⟩
  funext k
  have bit : keepGrow input k = (!z.doomed && z.growing k) := by
    unfold keepGrow Lantern.physical
    split
    · rename_i p
      split
      · rename_i pass; exact congrFun (partners p.1 false pass.1).2.1 k
      split
      · rename_i pass; exact congrFun (partners p.1 true pass.1).2.1 k
      exact congrFun old.2.1 k
    exact congrFun old.2.1 k
  rw [bit,same]
  cases z.doomed <;> rfl

end Decision

end
end Gacs.Paper.Frontier.WorkBand
