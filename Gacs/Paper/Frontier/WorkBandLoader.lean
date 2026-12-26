module

public import Gacs.Paper.Frontier.WorkBandReset

/-! Physical execution of the same Initialize on every floor.
Specialization to any sized installation uses only its literal and
its scale bounds. The remaining input is one held bit in the
argument interval at the instant of each final reset. -/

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


structure Equipped (P : Tower) (v : Literal p m) : Prop where
  rule : P.program.rules = (machine v).rules Template.calls
  job : ∀ n a, Funded v (message P n a)

theorem sized {v : Literal p 128} {d : Goal} {K : ℕ} (h : Assembly.Sized d K v) :
    Equipped h.frame v := by
  have ref := h.funded 0 ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
  exact ⟨rfl,fun _ _ => ⟨rfl,ref.count,ref.fund,ref.threshold,ref.ready,ref.ample⟩⟩

theorem reset (eq : Equipped P v) {q : Ten.Input (P.floor n).S} {y : (P.floor n).S}
    (step : Ten.produced (P.floor n).L (P.floor n).Tr q y)
    (spot : registeredAt P n i q.center)
    (live : (P.cell n y).2.kind.live)
    (age : reading P n q.center = resetAge (P.lev n) r)
    (room : 400000000 ≤ (P.lev n).plan.R) (on : i < (P.lev n).Q)
    {a : Ten.Input (P.floor (n+1)).S} (input : pin P n a i q.center)
    (history : Nonempty (Past P n i r q.center)) :
    scan P n y = symbolAt P n a i := by
  have start : (command P n q.center).reset = true :=
    (clock_at _ r room age.ge (age.le.trans le_self_add)).1.mpr age
  cases n with
  | zero => exact baseReset step spot start input
  | succ n =>
    obtain ⟨h⟩ := history
    obtain ⟨w⟩ := h.atReset eq.rule room on spot age
    exact upperReset eq.rule step spot live start input (eq.job _ _) w

namespace Pass
variable {B : Prop} (g : Pass j o lo hi pivot r B)
include g

def ready (a : Ten.Input j.U.S) := ∀ i < j.s.Q, ∀ u, EarlyStrip.margin j lo < u →
    PhysicalRead j.A (point j o i) u (g.boot i) →
    heightAt j o i u = resetAge j.s r →
    pin D.toTower j.n a i (j.h (point j o i) u)

variable (fee : launchRoom j o lo r)
include fee
theorem resetRow (eq : Equipped D.toTower v) (a : Ten.Input j.U.S)
    (h : g.ready a) (on : i < j.s.Q) :
    scan D.toTower j.n (j.h (point j o i) (g.boot i)) =
      symbolAt D.toTower j.n a i := by
  obtain ⟨u,early,call,age⟩ := (g.launch i on).pre
  have endAt := (g.launch i on).ends
  have old := call.before.le.trans endAt
  have alive := g.passage.identified on (t:=g.boot i)
    ⟨le_self_add.trans (g.launch i on).warm.le,endAt⟩
  have lives : (j.cell (j.h (point j o i) (g.boot i))).2.kind = .member := alive.1
  exact reset eq call.called (g.passage.identified on ⟨le_self_add.trans early.le,old⟩)
    (show (j.cell (j.h (point j o i) (g.boot i))).2.kind.live by rw [lives];decide) age g.passage.room on (h i on u early call age)
    (g.passage.self fee on early old age)

theorem rowZero (eq : Equipped D.toTower v) (a : Ten.Input j.U.S)
    (h : g.ready a) (on : x.toNat < j.s.Q) :
    view D.toTower j.n g.rows 0 x = symbolAt D.toTower j.n a x.toNat := by
  rw [view,rows,date,max_eq_left (Nat.zero_le _),min_eq_right ((g.ordered on).trans g.extendTo)]
  exact g.resetRow fee eq a h on

end Pass
end
end Gacs.Paper.Frontier.WorkBand
