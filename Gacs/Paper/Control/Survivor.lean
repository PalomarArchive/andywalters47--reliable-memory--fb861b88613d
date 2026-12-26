module

public import Gacs.Paper.Control.Output

/-! The choices feeding Gap15.DieTable, switchTable and the stationary donor case of 14.18 all refer to the same surviving live switch. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- §§13.2 and 19.12. Physical color survives every occupied call
from a live letter, including retirement to latency and a member
Finish. The result register is arbitrary. -/
theorem Follows.live_hue (a : Follows i d) (l : i.center.2.kind.live) (p : d.kind ≠ .vac) :
    d.core.val.color = i.center.2.core.val.color := by
  have c := congrArg Head.color (a.head p)
  rw [change,ite_eq_right l.1,ite_eq_right l.2,living] at c
  cases b : timerOut i with
  | none => rw [b] at c; exact c
  | some q =>
    rw [b] at c
    dsimp only at c
    by_cases z : ending i
    · rw [ite_eq_left z,finish] at c
      split at c <;> exact c
    rw [ite_eq_right z] at c
    exact c

def Survives (i : Input (S s)) (d : D s) :=
  timerOut i = some d.death ∧
    ((¬ending i ∧ change i = proceed i d.death) ∨
      (ending i ∧ ¬terminal i ∧ change i =
        ⟨finishCore i,d.death,i.center.2.passive,(controlStep i).1⟩))

/-- All surviving live switches are either a continuation or a nonterminal Finish.
In each case the same actual Die timer has survived. -/
theorem Follows.survivor (a : Follows i d) (l : i.center.2.kind.live)
    (m : d.kind.live) : Survives i d := by
  have t : (change i).kind.live := a.kind ▸ m
  have e : d.death = (change i).death := by
    obtain ⟨x,rfl⟩ := a.on m.1
    rw [put_death]
    rfl
  have h : change i = living i := by rw [change,ite_eq_right l.1,ite_eq_right l.2]
  unfold Survives
  rw [h,living] at t
  rw [e,h,living]
  cases b : timerOut i with
  | none =>
    rw [b] at t
    exact False.elim (t.2 rfl)
  | some q =>
    rw [b] at t
    dsimp only at t ⊢
    by_cases u : ending i
    · rw [ite_eq_left u,finish] at t ⊢
      by_cases v : terminal i
      · rw [ite_eq_left v] at t
        exact False.elim (t.2 rfl)
      rw [ite_eq_right v]
      exact ⟨rfl,.inr ⟨u,v,rfl⟩⟩
    rw [ite_eq_right u]
    exact ⟨rfl,.inl ⟨u,rfl⟩⟩

/-- Every charged survival uses a step of the actual two-part timer. -/
theorem Follows.countdown (a : Follows i d) (l : i.center.2.kind.live)
    (m : d.kind.live) (g : charged i) :
    Fourteen.next i.center.2.death = some d.death := by
  have t := (a.survivor l m).1
  rwa [timerOut,ite_eq_left g] at t

/-- A live death requires the old terminal test or a timer actually due on this update. -/
theorem Follows.loss (a : Follows i d) (l : i.center.2.kind.live)
    (m : ¬d.kind.live) :
    Gap15.terminal (actor i.center) ∨ Fourteen.next i.center.2.death = none := by
  rw [a.kind,change,ite_eq_right l.1,ite_eq_right l.2,living] at m
  cases b : timerOut i with
  | none =>
    right
    unfold timerOut at b
    split at b
    · exact b
    contradiction
  | some t =>
    rw [b] at m
    dsimp only at m
    split at m
    · rename_i h
      unfold finish at m
      split at m
      · exact .inl ⟨h.1,by assumption⟩
      exact False.elim (m (by exact (by decide : Kind.member.live)))
    exact False.elim (m l)

/-- A switch retiring a live letter loads the active Dormant wait. -/
theorem Follows.retired (a : Follows i d) (l : i.center.2.kind.live)
    (m : d.kind = .latent) : d.passive = loaded p₁ := by
  rw [a.kind] at m
  obtain ⟨x,rfl⟩ := a.on (a.remains l)
  rw [put_passive]
  change (change i).passive = _
  rw [change,ite_eq_right l.1,ite_eq_right l.2,living] at m ⊢
  cases k : timerOut i with
  | none => rfl
  | some t =>
    rw [k] at m
    dsimp only at m ⊢
    by_cases h : ending i
    · rw [ite_eq_left h,finish] at m ⊢
      split
      · rfl
      rename_i q
      rw [ite_eq_right q] at m
      exact False.elim (Kind.noConfusion (show Kind.member = .latent from m))
    rw [ite_eq_right h] at m
    exact False.elim (l.2 m)

end
end Gacs.Paper.Control
