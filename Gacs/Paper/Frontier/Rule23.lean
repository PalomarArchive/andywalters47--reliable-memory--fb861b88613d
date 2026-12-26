module

public import Gacs.Paper.Frontier.Own23

/-! CLAUDE_1, 24 December 2026. §§8.6, 18.3. **The receiver's rule for one call holds on the installed machine**, for every
member before Compute at every scale: `Rule` of Ports/Keep.lean, with the installed selector. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Own23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem rule (x : ℤ) (u : Time) (mem : (j.cell (j.h x u)).2.kind = .member) (young : ageAt j x u < j.s.compute) :
    ∃ (view : Ten.Input View) (tap : Seal23.Tap),
      view.center.old = Caller.bank a.frame j.n (j.h x u) ∧
      (∀ d, (j.cell ((Caller.Field.readAt a j x u).side d)).2.kind = .member →
        (view.side d).old.narrow = (Caller.bank a.frame j.n ((Caller.Field.readAt a j x u).side d)).narrow) ∧
      ∀ t, PhysicalRead j.A x u t → (j.cell (j.h x t)).2.kind = .member →
        ∃ raw, Caller.bank a.frame j.n (j.h x t) =
          Seal23.select j.s.Q (Seal23.spacing j.s) (j.cell (j.h x u)).2.core.val.addr.val.toNat (ageAt j x u) view tap raw := by
  let v := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)
  have side (d) (live : (j.cell ((Caller.Field.readAt a j x u).side d)).2.kind = .member) :
      (v.side d).old.narrow = (Caller.bank a.frame j.n ((Caller.Field.readAt a j x u).side d)).narrow := by
    refine (Rail23.shown a.frame j.n (Caller.Field.readAt a j x u) d ?_).2.1
    have h : (a.frame.cell j.n ((Caller.Field.readAt a j x u).side d)).2.kind = .member := live
    rw [h]; trivial
  have step (t) (call : PhysicalRead j.A x u t) (after : (j.cell (j.h x t)).2.kind = .member) :=
    Local23.selectStep a j call (show (a.frame.cell j.n (j.h x t)).2.kind.live by
      have h : (a.frame.cell j.n (j.h x t)).2.kind = .member := after
      rw [h]; trivial) mem young
  by_cases same : v.center.old = Caller.bank a.frame j.n (j.h x u)
  · exact ⟨v,Deck23.tap (a.frame.lev j.n) v (Deck23.heard v),same,side,fun t call after => ⟨_,(step t call after).2⟩⟩
  -- a cell that is never read again
  exact ⟨⟨{v.center with old := Caller.bank a.frame j.n (j.h x u)},v.side,v.adjacent⟩,fun _ => none,rfl,side,
    fun t call after => (same (step t call after).1).elim⟩

#print axioms rule
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Own23
