module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.WorkBandPinOrder

/-! §19.5. Only the two protected adjacency destinations of the previous input argument are retained. The decoder owns neither destination. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Systematic

variable {v : Live.Visit} {i j t n b k r : ℕ} {s : Level} {u : Need} {c : Live.Clock}

theorem terminalRead (I : Ten.Input View)
    (adv : Bool) (a : Warp.ordinary (v.compute (Live.clock s I.center.head.age)))
    (pos : Wave.inside s I.center.head.addr) (ok : Height.Scale s.plan r)
    (layout : s.plan.h = 129) (room : Ribbon.Room s r) (hi : 128 ≤ k)
    (cfg : Live.Config) (eq : v = Systematic.visit s cfg I.center) (h : I.center.head.member = true)
    (past : s.compute ≤ I.center.head.age) (future : I.center.head.age < s.process)
    (h₀ : Systematic.needed k) (miss : avoids (v.compute (Live.clock s I.center.head.age)) k) :
    (issueWith Receiver.program s cfg I false adv).mail.narrow k =
      perform v (Live.clock s I.center.head.age) (lines I.center) k := by
  subst v
  refine Eq.trans ?_ (Systematic.update adv cfg h past future h₀)
  let z := Systematic.visit s cfg I.center
  let q := z.compute (Live.clock s I.center.head.age)
  have eq : (⟨s,I.center.head.addr,cfg.setup⟩ : Live.Visit).issue
      cfg.upperUtility I.center.head I.center.old.votes.order = q := by
    rw [Visit.issue,ite_eq_right (by exact fun e => future.not_ge e.1),ite_eq_left h];rfl
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ past,Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ past]
  dsimp only [rawIssue]
  simp only [Live.Protection.before future]
  change weave _ (visible (narrowRow _ _ _) _) k = weave _ (visible (narrowRow _ _ _) _) k
  simp only [eq]
  exact Warp.woven (terminalPair a pos ok layout room h₀.1 hi miss) _ _ _ _



end
end Gacs.Paper.Frontier.WorkBand.Loading
