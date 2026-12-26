module

public import Gacs.Paper.Frontier.CallerAll
public import Gacs.Paper.Frontier.WorkBandPacked
public import Gacs.Paper.Frontier.ReceiptRecord

/-! §19.12. A cold final wrap or a live nonmember becoming a member pays the actual Finish cut and initializes the physical latch. The hypothesis excludes resuscitation out of a dormant letter. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot

open Live.Desk Loading Caller
namespace Reopen
open scoped Control
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

def Crossed (x y : Control.D s) :=
  x.kind.live ∧ y.kind = .member ∧
    (x.kind = .member → x.core.val.frozen.val = 0 ∧ x.core.val.age.val = s.U-1 ∧
      y.core.val.age.val = 0)

theorem cut {k : ℕ} (cfg : Live.Config) (run : Need → Live.Rows)
    (arg : Ten.Input (Live.Cell s k))
    (hit : Crossed arg.center.raw.2 (Live.switchWith run cfg arg).control) :
    Live.Caller.copiedNow s arg = true := by
  obtain ⟨alive,kept,wrap⟩ := hit
  by_cases h : arg.center.raw.2.kind = .member
  · exact Live.Caller.yes cfg run arg h kept (wrap h).1 (wrap h).2.1 (wrap h).2.2
  let raw := Live.ports arg Live.Cell.raw
  let q := Control.masked raw
  let d := (Live.switchWith run cfg arg).control
  have f : Control.Follows q d := by
    rw [show q = _ from Control.masked_eq raw]
    exact Control.with_result _ _
  have l : d.kind.live := by change d.kind = _ at kept;rw [kept];trivial
  rcases (f.survivor alive l).2 with stays | ends
  · have phase := f.kind
    rw [stays.2] at phase
    exact (h (phase.symm.trans kept)).elim
  have zero : d.core.val.age.val = 0 := by
    have e := f.head l.1
    rw [ends.2.2] at e
    exact congrArg (fun z => z.age.val) e
  have eq : d = Control.put (Control.step s raw) (Live.switchWith run cfg arg).effect.vote := rfl
  change d.kind = _ at kept
  rw [eq,Control.put_core] at zero
  rw [eq,Control.put_kind] at kept
  exact decide_eq_true ⟨ends.1,kept,zero⟩

theorem cleared {k : ℕ} (cfg : Live.Config) (run : Need → Live.Rows)
    (arg : Ten.Input (Live.Cell s k))
    (hit : Crossed arg.center.raw.2 (Live.switchWith run cfg arg).control)
    (panel : Panel) :
    (Store.load s panel (Store.store s (Live.switchWith run cfg arg).effect.mail)).latch = {} := by
  rw [Post.packedLatch,Live.Caller.reply,cut cfg run arg hit]
  have cold (adv same : Bool) : (issueWith run s cfg (looks arg) true adv same).mail.latch = {} := by
    unfold issueWith
    rw [Seal23.patch_cold _ _ _ _ _ _ _ _ (by simp [Seal23.hot])]
    rfl
  rw [cold]
  have ok : (Store.latch s).ok ({} : Latch) :=
    Store.valid_latch s _ (fun _ => show 0 < s.U from by have := stages s;omega)
      (by intros; contradiction)
  exact (Store.latch s).read _ ok

end Reopen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

