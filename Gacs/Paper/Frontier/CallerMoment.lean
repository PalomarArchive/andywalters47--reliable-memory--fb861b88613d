module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.CallerField

/-! §§16.4,19.11. For each pitch and age on the process interval select an actual rising write. All reads of that age in the strip occur on or after this write. Selection is for the proof only. -/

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

def due (s : Level) (n : ℕ) := s.process ≤ n ∧ n ≤ Live.Caller.due s

include ray
variable (on : i < j.s.Q)
include on

theorem entry (ok : due j.s n) :
    Arrived a j o u b i n (moment a j o u b i n) := by
  have low := ray.low i on
  have high := ray.high i on
  have days : u ≤ b := le_self_add.trans ray.time
  have cut : directed a j i (n-1) (fun _ => ()) (fun _ => ()) :=
    fun _ _ _ _ _ => by simp
  unfold due at ok
  obtain ⟨q,v,edge,_⟩ := pick a j ray.strip ray.time le_rfl le_rfl days on cut
    (by change clockAt a j o i u < _;omega) (by change _ < clockAt a j o i b;omega)
  have z : n-1+1 = n := by omega
  have f : ∃ v, Arrived a j o u b i n v :=
    ⟨v,⟨(edge.below.trans edge.call.before).le,edge.bound⟩,edge.new.trans z,
      q,edge.below,edge.call,congrArg Nat.succ edge.old |>.trans z⟩
  rw [moment,dite_eq_left f]; exact f.choose_spec

theorem compare (ok : due j.s n) (dt : t ∈ Set.Icc u b)
    (h : n ≤ clockAt a j o i t) : moment a j o u b i n ≤ t := by
  by_contra! earlier
  obtain ⟨_,_,q,before,rose,old⟩ := entry a j ray on ok
  by_cases x : t ≤ q
  · have jolt := increasing a j ray on dt.1 x
      (rose.before.le.trans (entry a j ray on ok).date.2) ((ok.1.trans h).trans (Nat.le_succ _))
    omega
  have same : clockAt a j o i t = clockAt a j o i q :=
    congrArg (height a j) (rose.held t (le_of_not_ge x) earlier)
  omega

end Field

end
end Gacs.Paper.Frontier.Caller

