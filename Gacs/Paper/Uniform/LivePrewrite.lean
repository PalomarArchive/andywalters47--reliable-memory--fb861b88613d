module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCopyPass
public import Gacs.Paper.Uniform.LiveCut

/-! §19.5. Project the issued physical memory update on every
Compute call. The old packet lanes may contain arbitrary letters. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

variable {s : Level} {i : Ten.Input View} {k : ℕ}

private theorem paused (r : Reading) (t : ℕ) (c : s.compute ≤ t)
    (y : Latch) (z : Bool → Offer) (o : Orders) :
    getBoth s r t y z o = o := by
  simp [getBoth,getSide,c]

def visit (s : Level) (cfg : Config) (z : View) : Visit := ⟨s,z.head.addr,cfg.setup⟩

theorem update (advance : Bool) (cfg : Config) (h : i.center.head.member = true)
    (a : s.compute ≤ i.center.head.age) (b : i.center.head.age < s.process)
    (k₀ : needed k) :
    (issueWith wires s cfg i false advance).mail.narrow k =
      perform (visit s cfg i.center) (clock s i.center.head.age) (lines i.center) k := by
  let x := i.center
  let v := visit s cfg x
  let q := v.compute (clock s x.head.age)
  have c : v.issue cfg.upperUtility x.head x.old.votes.order = q := by
    rw [Visit.issue,ite_eq_right (fun j => b.not_ge j.1),ite_eq_left h]
    rfl
  let pre := ports i View.card
  let base := if cfg.mode == .guarded then Gacs.Paper.Uniform.Live.Deck23.stage s i else send s cfg.mode pre {}
  have step := run v (clock s x.head.age)
  have no : q.leg = none := step.1
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ a]
  change (weave i (visible (Protection.route _ _ _ _ _ (narrowRow _ _ _)) _) k) = _
  have off : ¬(Protection.begin (⟨s,i.center.head.addr,cfg.setup⟩ : Visit) ≤ i.center.head.age ∧
      i.center.head.age < Protection.endAt ⟨s,i.center.head.addr,cfg.setup⟩) :=
    fun t => b.not_ge (le_trans (Nat.le_add_right _ _) t.1)
  rw [Protection.route,decide_eq_false off,Bool.and_false,ite_eq_right (by decide)]
  change (⟨s,i.center.head.addr,cfg.setup⟩ : Visit).issue cfg.upperUtility i.center.head i.center.old.votes.order = q at c
  simp only [c,h,ite_true,paused _ _ a,no,carrying,Bool.false_and,Bool.false_eq_true,ite_false]
  exact step.2 i s x.head.age k base (fun j => (i.side j).head.live) k₀ (by
    unfold base
    split
    · rw [Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ a]; exact Gacs.Paper.Uniform.Live.Deck23.silent s pre k₀.1
    · exact silent s cfg.mode pre k₀.1)

end
end Gacs.Paper.Uniform.Live.Systematic

