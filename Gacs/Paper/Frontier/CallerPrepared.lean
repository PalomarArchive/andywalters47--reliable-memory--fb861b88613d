module

public import Gacs.Paper.Frontier.CallerLoad

/-! §19.1. The source of each generated information digit is the low result register when its pitch enters the true encoding window. The guard interval is traversed on one actual site through the last setup call. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (awake : ¬wipe a j o u b)

def launch (o : ℤ) (u b : Time) (l : Fin 3) (i : ℕ) :=
  pin a j (Live.low resultSlot) (point a j o u b i (opening j.s l))

def atInput (o : ℤ) (u b : Time) (l : Fin 3) (i : ℕ) :=
  if i ≤ stem Access.fixed j.s then launch a j o u b l i else false

theorem times (l : Fin 3) :
    due j.s (opening j.s l) ∧ due j.s (Live.Caller.PulseIO.offset j.s l) := by
  have r := ready a j (l:=l) 0 (Nat.zero_le _)
  rw [Live.Caller.PulseIO.moment,Nat.mul_zero,Nat.add_zero] at r
  have p := Live.Caller.PulseIO.times j.s l
  exact ⟨⟨p.1,le_self_add.trans p.2.le⟩,r⟩

include ray awake

theorem loaded (l : Fin 3) (on : i < j.s.Q) :
    history a j o u b l 0 i Header.prepared = atInput a j o u b l i := by
  let stop := Live.Caller.PulseIO.offset j.s l
  obtain ⟨early,late⟩ := times a j l
  obtain ⟨date,_,q,pre,call,old⟩ := entry a j ray on late
  have pos := (stages j.s).1
  have lo : opening j.s l ≤ clockAt a j o i q := by
    unfold Live.Caller.PulseIO.offset endAge at old;omega
  have hi : clockAt a j o i q < stop := Nat.lt_of_succ_le old.le
  have last := store a j ray awake on lo hi pre date.2 call
  have hold : fixed a j o u b i (opening j.s l) stop (pin a j (Live.low resultSlot)) :=
    fun _ _ u v c l h => (store a j ray awake on l h u v c).1
  have d := compare a j ray on early ⟨pre.le,call.before.le.trans date.2⟩ lo
  have sent : plane a j o q i (Live.low resultSlot) = launch a j o u b l i :=
    quiet a j ray on early late hold d call.before.le
  rw [history,Live.Caller.PulseIO.moment,mul_zero,add_zero,snap,ite_eq_left (by
    unfold Pulse.own Header.prepared;omega : own Header.prepared)]
  exact last.2.trans (by rw [sent];rfl)

theorem fromOld (l : Fin 3) (g : Fin (Height.checks j.s)) (k : Scalar.Bits j.s a.degree) :
    original a j o u b l g k = atInput a j o u b l (Scalar.index j.s g.val k.val) :=
  loaded a j ray awake l
    (Scalar.inside (s:=j.s) a.scale (Fin.castAdd (2*4) g) k)

end Field

end
end Gacs.Paper.Frontier.Caller

