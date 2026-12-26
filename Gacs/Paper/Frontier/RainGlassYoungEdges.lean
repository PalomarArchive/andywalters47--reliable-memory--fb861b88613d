module

public import Gacs.Paper.Frontier.RainGlassHeight

/-! Every address that could force a first reverse is strictly inside the same dated strip. -/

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
def DatedCell (j : Stage a.design δ) (o : ℤ) (w : Time) (i : ℕ) (q : Time) :=
  let x := pitch j o i
  index (atCell j.A ⟨x,q⟩).toHead = i ∧
    ((j.data x q).kind = .member → w+(posAge j x q:Time)*j.s.low ≤ q)

theorem DatedCell.early (age : DatedCell (a:=a) j o w i q)
    (soon : q < w+(j.s.compute:Time)*j.s.low) (m : (j.data (pitch j o i) q).kind = .member) :
    posAge j (pitch j o i) q < j.s.compute := by
  have b := (age.2 m).trans_lt soon
  by_contra! stop
  exact b.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr stop) zero_le) _)

/-- A matched port that a correction can use belongs to this very row.
An arbitrary letter beyond an endpoint cannot supply its age. -/
theorem Intact.youngSide (dry : Intact (a:=a) j o w h) (site : i < j.s.Q)
    (stop : q ≤ h)
    (all : ∀ n < j.s.Q, DatedCell (a:=a) j o w n q) :
    nearYoung (j.inputAt (pitch j o i) q) := by
  intro e adj fit inside
  let x := pitch j o i
  have addr := (all i site).1
  change ¬endCell e (atCell j.A ⟨x,q⟩).toHead at inside
  change index (atCell j.A ⟨x,q⟩).toHead = i at addr
  obtain ⟨n,lt,eq⟩ : ∃ n < j.s.Q, Ten.shift x e j.M.B = pitch j o n := by
    unfold endCell Twelve.endAddr at inside
    rw [addr] at inside
    cases e
    · simp only [Bool.false_eq_true,ite_false] at inside
      have : 0 < i := by omega
      refine ⟨i-1,by omega,?_⟩
      simp only [x,Splice.pitch,Nineteen.place,Ten.shift,ite_false,Bool.false_eq_true,
        show j.M.B = j.s.B from rfl,Nat.cast_sub this,Nat.cast_one]
      ring
    simp only [ite_true] at inside
    change (i:ℤ) ≠ (j.s.Q:ℤ)-1 at inside
    refine ⟨i+1,by omega,?_⟩
    simp only [x,Splice.pitch,Nineteen.place,Ten.shift,ite_true,show j.M.B = j.s.B from rfl,Nat.cast_add,Nat.cast_one]
    ring
  have read := (Stage.nearby (j:=j) (x:=x) (t:=q) adj).2
  rw [eq] at read
  have mem : ((j.inputAt x q).side e).2.kind = .member := fit.that.1
  change ((j.inputAt x q).side e).2.core.val.age.val < _
  rw [read] at mem ⊢
  exact (all n lt).early (stop.trans_lt dry.soon) mem
end
end Gacs.Paper.Frontier.Cradle.Glass




