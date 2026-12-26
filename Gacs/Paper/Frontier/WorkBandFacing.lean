module

public import Gacs.Paper.Frontier.WorkBandOrders

/-! Identify the old register file of a live peer in the literal
order collector. The hidden or missing peer remains unconstrained.
The caller's own old output digit comes from the same terminal as
the control election. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

namespace Orders
open Caller

theorem center {i : Ten.Input (P.floor n).S} {z : (P.floor n).S}
    (step : Ten.produced (P.floor n).L (P.floor n).Tr i z) :
    (screen P n i).center =
      ⟨items P n i.center,Field.terminal P n i.center,Ballots.position P n i.center,
        reading P n i.center⟩ := by
  cases n with
  | zero =>
    unfold items Ballots.position reading
    erw [Caller.bank,Tower.cell,Caller.oldTag step]
    rfl
  | succ n => rfl

theorem side (i : Ten.Input (P.floor n).S) (b : Bool)
    (live : (P.cell n (i.side b)).2.kind = .member) :
    ((screen P n i).side b).old = items P n (i.side b) := by
  cases n with
  | zero => exact congrArg Memory.votes (Ballots.baseSide P i b live)
  | succ n =>
    let x := Caller.upper P n i
    let q := Access.input x.blur
    obtain ⟨hue,e⟩ := Caller.upper_member i b live
    have c : (q.side b).raw.2.kind = .member := by
      have d : (q.side b).raw.2 = (x.blur.data.side b).2.1 := by cases b <;> rfl
      rw [d,e]
      exact live
    change ((looks q).side b).old.votes = _
    rw [Ballots.rawSide q _ c]
    have h : (q.side b).scalar = Caller.bank P (n+1) (x.blur.data.side b) := by
      cases b <;> rfl
    rw [h,e]
    rfl

theorem update {i : Ten.Input (P.floor n).S} {z : (P.floor n).S}
    (eq : Equipped P v) (step : Ten.produced (P.floor n).L (P.floor n).Tr i z)
    (occupied : (P.cell n z).2.kind.live) (r : Fin 3) :
    (items P n z).command r =
      if (command P n i.center).capture r.val then Field.terminal P n i.center
      else (items P n i.center).command r := by
  have h := congrFun (all eq step occupied).1 r
  simp only [code, Live.collect, center step] at h
  exact h

end Orders
end
end Gacs.Paper.Frontier.WorkBand
