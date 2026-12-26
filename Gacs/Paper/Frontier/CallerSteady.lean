module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.CallerService

/-! §§13.3,19.1. The central gate may read a neighboring pin in any of its three reserved ages. The pitch bound gives the age window and the actual gate discipline keeps the pin fixed throughout it. -/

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
variable (pass : Beat a j o u b n f) (on : i < j.s.Q)

def snap (o : ℤ) (u b : Time) (n : ℕ) : Plane :=
  fun i k => if own k then (bank a.frame j.n (point a j o u b i n)).narrow k else false

theorem address (x : Plane) (i : ℕ) (r : Ref) :
    Parity.source x i r = x (Pulse.cell i r) r.2 :=
  Pulse.addresses (x:=fun _ => x) (t:=0) r

include pass on
theorem spare (ok : own k) (off : (f i).action k = .keep) :
    fixed a j o u b i n (n+3) (pin a j k) := by
  intro q v date fine call lo hi
  have e := pass.fire i on k ok q v date fine call lo hi
  rw [off,actBit,ite_self] at e
  exact e

include ray
theorem fixed_read (ok : own k) (off : (f i).action k = .keep)
    (date : t ∈ Set.Icc u b) (lo : n ≤ clockAt a j o i t) (hi : clockAt a j o i t < n+3) :
    plane a j o t i k = snap a j o u b n i k := by
  have first := compare a j ray on pass.due.1 date lo
  have last := entry a j ray on pass.due.2
  have before : t ≤ moment a j o u b i (n+3) := by
    by_contra! prior
    have order := increasing a j ray on last.date.1 prior.le date.2
      (pass.due.2.1.trans (last.atAge.symm.le.trans (Nat.le_succ _)))
    exact hi.not_ge (last.atAge.symm.le.trans order)
  rw [snap,ite_eq_left ok]
  exact quiet a j ray on pass.due.1 pass.due.2 (spare a j pass on ok off) first before

theorem operand (date : t ∈ Set.Icc u b) (live : clockAt a j o i t = n+1)
    (r : Ref) (valid : stable j.s.Q i f r) :
    Parity.source (plane a j o t) i r = Parity.source (snap a j o u b n) i r := by
  have row := (ray.strip.rows _ date).2.1
  obtain ⟨ok,_,yes,off⟩ := valid
  rw [address,address]
  have h := Pulse.near_cell (i:=i) r
  have c₁ := pitch_distance (i:=i) (n:=1) row on _ yes (by omega) (by omega)
  have c₂ := pitch_distance (n:=1) row yes _ on (by omega) (by omega)
  change (stateRow j.r j.h o t i).age.val = n+1 at live
  apply fixed_read a j ray pass yes ok off date
  · change n ≤ (stateRow j.r j.h o t (Pulse.cell i r)).age.val
    omega
  change (stateRow j.r j.h o t (Pulse.cell i r)).age.val < n+3
  omega

end Field

end
end Gacs.Paper.Frontier.Caller

