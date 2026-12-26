module

public import Gacs.Paper.Frontier.DuetInkColumn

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

variable {p₀ : ℕ}


/-- A late poll on this pitch would require an uninterrupted old
nonmember. The previous ballot already passed the last such poll. -/
theorem Watch.pollPaid (watch : Watch (a:=a) j o i w h) (row : Polled j o w)
    (left : 0 < i) (right : i+1 < j.s.Q) (cost : q+j.s.low/4 ≤ h)
    (span : h ≤ w+reachSpan j.s) (began : w ≤ q)
    (old : (j.data (pitch j o i) q).kind.live)
    (other : (j.data (pitch j o i) q).kind ≠ .member)
    (high : Rain.base j.s ≤ posAge j (pitch j o i) q) :
    Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) q := by
  let x := pitch j o i
  have site : i < j.s.Q := by omega
  have col := watch.columnOf row left right cost
  have qt := le_self_add.trans cost
  have mature : Mature (atCell j.A ⟨x,q⟩) (10496*j.s.Q) := by
    refine ⟨old,other,?_⟩
    change j.s.U-1 ≤ posAge j x q + _
    unfold Rain.base at high
    unfold x
    omega
  have charge : 10496*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have funds := Gap15.affordable (s:=j.s) (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have intact := col.old_unbroken (j.table funds) j.orders (qt.trans span) mature charge
  have live (y : Time) (range : y ∈ Set.Icc w q) : (j.data x y).kind.live := by
    by_contra dead
    obtain ⟨v,after,vt,sw,bad,_⟩ := Seventeen.firstExit
      (P:=fun z => (j.cell z).2.kind.live) (x:=x) j.ground.regular.right
      j.ground.regular.finite range.1 (watch.seed i site).1 dead
    exact bad (intact v ⟨after,vt.trans range.2⟩ sw)
  let I := fun z : j.L.S => (j.cell z).2.kind ≠ .member →
    Rain.base j.s + 8000*j.s.Q ≤ (j.cell z).2.core.val.age.val
  suffices final : I (j.h x q) from final other
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=I) j.ground.regular.right j.ground.regular.finite began
      (fun _ => row.high i site) lost
  have seen := watch.clear i site t after
    (show arrives j.s i i t h by simpa [arrives] using finish.trans qt)
  obtain ⟨z,act⟩ := Splice.capture (a:=w) j x (fun v l => live v ⟨l.1,l.2.trans finish⟩)
    seen after fired
  have late := max_lt after act.before
  have eq : j.h x (max w z) = j.h x z := act.held _ (le_max_right _ _) late
  have prior : I (j.h x z) := eq ▸ good _ (le_max_left _ _) late
  have used : (j.data x z).kind.live := by
    unfold Stage.data; rw [←eq]
    exact live _ ⟨le_max_left _ _,late.le.trans finish⟩
  have new := live _ ⟨after.le,finish⟩
  apply fail
  intro endKind
  have before : (j.data x z).kind ≠ .member := by
    have step := Table.vertical act.called used new
    rcases (j.table funds).switch _ _ step with same|cut
    · exact fun e => endKind (same.1.symm.trans e)
    have k := (finish_survives cut new).2.2.2.2.resolve_left endKind
    exact fun e => endKind (k.symm.trans e)
  exact (prior before).trans (Splice.debit (j.physical _ _ _ act.called) used new before endKind).1

end
end Gacs.Paper.Frontier.Cradle.Glass

