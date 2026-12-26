module

public import Gacs.Paper.Frontier.RainGlassGoal

/-! Every live neighbor's old register passes both masks, even before membership. -/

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
theorem rawWindow {b : ℕ} (q : Ten.Input (Live.Cell s b)) (r : Bool)
    (live : (q.side r).raw.2.kind.live) :
    seen ((Live.looks q).side r) (q.side r).scalar := by
  let y := (q.side r).raw
  have yes : y.2.kind.live := live
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side r = y :=
    ite_eq_left yes
  change seen (examine (q.side r) ((Control.masked (Live.ports q Live.Cell.raw)).side r)
    (decide ((Control.masked (Live.ports q Live.Cell.raw)).side r).2.kind.live)) _
  rw [same,decide_eq_true yes]
  exact ⟨decide_eq_true yes,rfl⟩

theorem bottomWindow (P : Tower) (arg : Source P) (r : Bool)
    (live : (P.cell 0 (arg.side r)).2.kind.live) :
    seen ((looks (Physical.old (Frontier.neighborhood P.low (Caller.triple P arg)))).side r)
      (bank P 0 (arg.side r)) := by
  have e : (arg.side r).2 = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    erw [Tower.cell,ite_eq_left bad] at live
    exact live.1 rfl
  erw [Tower.cell,e] at live
  erw [Caller.bank,e]
  let q := Frontier.neighborhood P.low (Caller.triple P arg)
  let u := Physical.old q
  have q₀ : q.side r = siteLetter P.low (arg.side r).1 := by cases r <;> rfl
  have l : (q.side r).1.2.kind.live := by rw [q₀];exact live
  have h := rawWindow u r l
  have yes : (q.side r).1.2.kind.live := l
  have side : (u.side r).scalar = Physical.memory (siteLetter P.low (arg.side r).1).2 := by
    change Physical.memory (if (q.side r).1.2.kind.live then (q.side r).2 else _) = _
    rw [ite_eq_left yes,q₀]
  rw [side] at h
  exact h

theorem unmasked (x : Sample) (r : Bool)
    (live : (x.data.side r).2.1.kind.live) : x.blur.data.side r = x.data.side r := by
  have lit : Fourteen.seenLetter (Upper.alphabet x.s (Upper.aux x.bottom x.slots)) (x.data.side r) := by
    change (x.data.side r).2.1.kind ≠ .vac ∧ (x.data.side r).2.1.kind ≠ .latent
    exact live
  exact ite_eq_left lit

theorem upperWindow (P : Tower) (arg : Ten.Input (P.floor (n+1)).S) (r : Bool)
    (live : (P.cell (n+1) (arg.side r)).2.kind.live) :
    seen ((looks (input (upper P n arg).blur)).side r) (bank P (n+1) (arg.side r)) := by
  let x := upper P n arg
  let q := input x.blur
  obtain ⟨hue,e⟩ := upper_seen arg r live
  have c : (q.side r).raw.2.kind.live := by
    have d : (q.side r).raw.2 = (x.blur.data.side r).2.1 := by cases r <;> rfl
    rw [d,e]
    exact live
  have h := rawWindow q r c
  refine ⟨h.1,h.2.trans ?_⟩
  let aux (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Nat.ofBits (((P.slots n).bus (P.lev n)).utilityOfAux z.2.2)
  let center (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Store.load (P.lev (n+1)) (fun _ _ => false)
      (Table.high Access.Local (aux z) / Boot.base x / Boot.base x)
  have back : (q.side r).scalar.narrow = (center (x.blur.data.side r)).narrow := by
    cases r <;> rfl
  rw [back,e];rfl


theorem window : WindowGoal := by
  intro P n arg d live
  cases n with
  | zero => exact bottomWindow P arg d live
  | succ n => exact upperWindow P arg d live

end
end Gacs.Paper.Frontier.Cradle.Glass

