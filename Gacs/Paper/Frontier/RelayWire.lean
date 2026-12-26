module

public import Gacs.Paper.Uniform.LiveCallerPort
public import Gacs.Paper.Frontier.RelayInstallGoal

/-! §19.3. The installed job issues the same gate through the scalar
mirror even if other mail, holding or repair work is in flight. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Twelve Gacs.Paper.Uniform Live Live.Access Live.Recover

theorem installedWire (s : Level) (i k : ℕ) (d : Bool) (I : Ten.Input View) (base : Orders) :
    let u : Need := ⟨s,i,k,.adjacent d,true,.adjacency d,.adjArgument d⟩
    let j := Receiver.program u
    let h := fun b => (I.side b).head.live
    weave I (Live.visible (narrowRow base j (some u)) h) (Live.Ribbon.arg d) =
      actBit (fun x => if absent h x then false else lines (atSide I x.1) x.2)
        (I.center.old.narrow (Live.Ribbon.arg d)) (RelayVote.gate s.Q i k (rowRail d) (Live.Ribbon.arg d)) := by
  intro u j h
  have own : j.narrow = RelayVote.write u := by
    have clean : ¬ Receiver.pending u := by
      intro h
      have q := h.1
      change (Scope.adjacent d).number = 0 at q
      cases d <;> simp [Scope.number] at q
    change Receiver.narrow u = _
    rw [Receiver.narrow,ite_eq_right clean]
    cases d <;> rfl
  have safe : sharedSlot (Live.Ribbon.arg d) = false := by cases d <;> decide
  have ok : Live.Ribbon.stored (Live.Ribbon.arg d) = true := by cases d <;> decide
  have sub : narrowRow base j (some u) = Live.merge (mirror base) (RelayVote.write u) := by
    simp only [narrowRow,Option.map_some,Option.getD_some,own]
    rfl
  have order : RelayVote.operation u =
      RelayVote.gate s.Q i k (rowRail d) (Live.Ribbon.arg d) := by
    have no : ¬ RelayVote.tallies u := by
      unfold RelayVote.tallies; cases d <;> simp [u,Track.number]
    have high : 4 ≤ u.output.number := by
      change 4 ≤ (Track.adjArgument d).number
      cases d <;> decide
    rw [RelayVote.operation,ite_eq_right no,RelayVote.rail,ite_eq_left high]
    cases d <;> rfl
  have out : RelayVote.write u = ({} : Orders).act (Live.Ribbon.arg d)
      (RelayVote.gate s.Q i k (rowRail d) (Live.Ribbon.arg d)) := by
    unfold RelayVote.write
    rw [order]
    cases d <;> rfl
  refine Eq.trans ?_ (Live.screened _ (fun x => lines (atSide I x.1) x.2) _ h)
  rw [sub,out]
  cases RelayVote.gate s.Q i k (rowRail d) (Live.Ribbon.arg d) <;>
    simp [weave,ok,Live.visible,Live.merge,mirror,Orders.act,safe]

end Gacs.Paper.Frontier.WorkBand.Loading.Adj