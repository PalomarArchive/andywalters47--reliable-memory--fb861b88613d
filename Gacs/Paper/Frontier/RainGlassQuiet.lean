module

public import Gacs.Paper.Frontier.RainGlassPresent

/-! Latent reads and early nonmembers issue no write to the stored upper letter. -/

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
theorem blankUtil (s : Level) (cfg : Live.Config) (x : Ten.Input View) (cross adv : Bool) {same : Bool}
    (mem : x.center.head.member = false)
    (inactive : (x.center.head.live = false ∧ x.center.head.germ = false) ∨
      x.center.head.age < s.process) (d : Bool) :
    (issueWith Live.Recover.Receiver.program s cfg x cross adv same).mail.narrow (Slot.box Slot.util d) =
      x.center.old.narrow (Slot.box Slot.util d) := by
  let v : Visit := ⟨s,x.center.head.addr,cfg.setup⟩
  have blanked : v.issue cfg.upperUtility x.center.head x.center.old.votes.order = Live.blank := by
    rw [Visit.issue]
    split
    · rename_i bound
      obtain ⟨silent,dead⟩ := inactive.resolve_right (not_lt.mpr bound.1)
      simp [Visit.proc,mem,dead,Rain.mark,Rain.due,silent]
    simp [mem]
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by cases d <;> decide)]
  dsimp only [rawIssue]
  simp only [Live.Protection.absent mem]
  unfold v at blanked
  rw [blanked]
  simp only [mem,Bool.and_false,Bool.false_eq_true,ite_false,Live.blank,carrying,id_eq,narrowRow,
    Option.map_none,Option.getD_none]
  exact Start.LiftSlot.spare _ x d (by
    split
    · exact Live.Caller.cleanUtil s x d
    · exact Systematic.silent s cfg.mode (ports x View.card) (watched d))

end
end Gacs.Paper.Frontier.Cradle.Glass


