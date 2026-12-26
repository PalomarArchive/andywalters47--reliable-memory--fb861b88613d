module

public import Gacs.Paper.Frontier.RainStoreGoal

/-! §§14.8, 19.13. Once either surviving pass finishes, arbitrary later gate inputs at that site cannot undo either of its two digits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Ballot
open Eleven Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open scoped Classical
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1100000
variable {s : Level} {b : Bool} {i k t r n z : ℕ} {P : Tower}

variable {u : Fin 3}

theorem owns (u : Fin 3) (d : Bool) : own (pin u d) := by
  cases d
  · exact Pulse.low (bankLimit u)
  exact Pulse.high (bankLimit u)

theorem spareSlot (u : Fin 3) (d : Bool) : Shape.Safe (pin u d) := by
  have h := owns u d
  unfold Shape.Safe Parity.vacant Parity.held Parity.ready Parity.left Parity.result
  have lt : pin u d < 80 := by cases d <;> simp [pin,Slot.box,Slot.vote] <;> omega
  exact ⟨⟨.inl lt,Pulse.bound h⟩,by omega,by omega⟩

theorem away {v : Fin 3} (diff : v ≠ u) (d : Bool) (bound : z < (plan s v).duration) :
    (gate s v z i).action (pin u d) = .keep := by
  have a : pin u d ≠ dst v ∧ pin u d ≠ (plan s v).dst := by
    have h : v.val ≠ u.val := fun q => diff (Fin.ext q)
    change pin u d ≠ Live.low (Slot.vote v.val) ∧ pin u d ≠ Live.high (Slot.vote v.val)
    cases d <;> simp [pin,Live.low,Live.high,Slot.box,Slot.vote] <;> omega
  unfold gate Shape.phase thenJob
  split
  · exact Parity.other _ a.1
  unfold Shape.duration at bound
  exact Shape.off (i:=i) (spareSlot u d) (.inl a.2) _ (by omega)

theorem guardedCall (ok : Scale s.plan r) {v : Fin 3} {x : Ten.Input View}
    (site : i < s.Q) (job : slot s v i t x)
    (later : v = u → 2*s.Q+3*(plan s v).duration ≤ t) (d : Bool) :
    paint s v t x (pin u d) = x.center.old.narrow (pin u d) := by
  let m := pin u d
  let beginOrder := Emergence.start (tag s i t)
  let op := Parity.Syntax.execute (plan s v) (dst v) t i beginOrder
  have good : op.move m = none ∧ op.action m = .keep := by
    unfold op Parity.Syntax.execute
    split
    · have ne : m ≠ Systematic.relay ∧ m ≠ Header.prepared := by
        unfold m pin Slot.box Slot.vote Header.prepared Systematic.relay Slot.work
        cases d <;> simp <;> omega
      simp only [beginOrder,Emergence.start,Orders.act,Parity.write,ne.1,ne.2,
        ite_false,and_self]
    rename_i h
    dsimp only
    split
    · rename_i live
      let j := Parity.Syntax.stamp (plan s v).N t / 3
      have other : v ≠ u := by
        intro eq
        have cap : (t-2*s.Q)/3 < (plan s v).duration := live.2
        have := later eq
        omega
      have safe := Pulse.dedicated (Pulse.header (s:=s) ok (bankLimit v)).toDedicated j
      exact ⟨(safe i site).1.2.2 _,away other d live.2⟩
    exact ⟨rfl,rfl⟩
  rw [unfoldPaint job]
  have effect := Live.Caller.PulseIO.pin x s op (owns u d) good.1
  rw [good.2,actBit] at effect
  exact effect

theorem guardedVote (s : Level) (u : Fin 3) (x : Ten.Input View) (d : Bool) :
    Rain.cast s x (pin u d) = x.center.old.narrow (pin u d) := by
  have store : Live.Ribbon.stored (pin u d) = true := decide_eq_true (.inl (Pulse.bound (owns u d)))
  have localOnly : sharedSlot (pin u d) = false := by fin_cases u <;> cases d <;> decide
  simp [Rain.cast,weave,Live.visible,Live.merge,mirror,localOnly,store,actBit,screen]

theorem saved : StoreGoal := by
  intro s r ok u old new h d
  induction h with
  | first => rfl
  | write x i j late _ ih => exact (guardedCall ok i j late d).trans ih
  | tally x _ ih => exact (guardedVote s u x d).trans ih

theorem transfer : WindowGoal := by
  intro P n r ok b w h
  apply voted (P:=P) (n:=n) ok b w
  refine ⟨h.left,h.right,h.apart,h.one,h.two,h.base,?_⟩
  intro g k i d outside
  obtain ⟨x,a,c,e⟩ := h.kept g k outside
  exact ⟨x,saved (s:=P.lev n) ok a d,saved (s:=P.lev n) ok c d,e⟩

end
end Gacs.Paper.Frontier.Cradle.Ballot

