module

public import Gacs.Paper.Gap15.CycleLast

/-! §§16–17 → §19.5. Propagate the entire clean row through any scheduled member crossing. The only demand on a program decision is continuation. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {b : Bool} {y : ℤ} {v w : D s} {r : ℤ → Control.S s}

namespace Cycling

/-- A paid crossing writes precisely the modular age and
the first March countdown of the next period. The pin stays clear. -/
theorem reset (ok : rowAt b r t)
    (last : (r x).2.core.val.age.val = s.U-1)
    (due : (r x).2.marchWait.val = 1) :
    Cycling b (seat s x) (t+1) (Control.step s (triple r x)) := by
  have g := ordered ok x
  have old := ok x
  have safe := released ok last (by omega)
  have go := old.last_ready last
  obtain ⟨_,tick,pay⟩ := wave_clock (dist s (seat s x)) t
  have one := old.phase.symm.trans due
  rw [g.finishes last old.live safe due]
  refine ⟨rfl,?_,?_,old.live,old.bit,?_,?_,?_,rfl⟩
  · change (r x).2.core.val.addr.val % (s.Q:ℤ) = _
    rw [old.site,Int.emod_eq_of_lt (inside s x).1 (inside s x).2]
  · rw [old.age,clockAt] at last
    change 0 = clockAt s (seat s x) (t+1)
    rw [clockAt,tick,ite_eq_left ⟨one,go⟩,after_one,ite_eq_left last]
  · change (if (r x).2.kind = .member then (freezeStep (triple r x)).pin else
      if (r x).2.kind.live then Fourteen.blank else (r x).2.core.val.frozen).val = 0
    rw [ite_eq_left old.here]
    exact g.stays_clear
  · have stop : ending (triple r x) :=
      ⟨last,fun f => f.1 g.here,by simp [channel,g.here],.inl g.cold,safe,fun _ _ => due,
        fun _ h => (Bool.false_ne_true (old.live.symm.trans h)).elim⟩
    let e : Edit s := ⟨finishCore (triple r x),fresh p₁,(r x).2.passive,
      (controlStep (triple r x)).1⟩
    change (if Control.continuing (triple r x) e then
      if ending (triple r x) then loaded p₁ else marchClock (triple r x)
      else loaded p₁).val = _
    rw [ite_eq_left stop,ite_self,pay,ite_eq_right (fun h => h.2 go),ite_eq_left one]
    rfl
  intro j
  have grown := g.deeper (fun j => (ok (x+sign j)).deep j) (fun j => (ok (x+sign j)).awake) j
  change min _ (roomAt s ((r x).2.core.val.addr.val % (s.Q:ℤ)) j) ≤ _
  rwa [show (r x).2.core.val.addr.val % (s.Q:ℤ) = (r x).2.core.val.addr.val by
    rw [old.site]; exact Int.emod_eq_of_lt (inside s x).1 (inside s x).2]

/-- A nondooming decision suffices to keep the row law for
one more call, including the period boundary. The decision
is required only where the table really reads it. -/
theorem advance (ok : rowAt b r t) (x : ℤ)
    (keep : decision (triple r x) → (r x).2.result.doomed = false) :
    Cycling b (seat s x) (t+1) (Control.step s (triple r x)) := by
  have l := (r x).2.core.val.age.isLt
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt l) with before|last
  · exact write (ordered ok x) (ok x) (fun j => (ok _).deep j) (fun j => (ok _).awake) keep before (eligible ok x before)
  by_cases due : (r x).2.marchWait.val = 1
  · exact reset ok last due
  exact lasts (ordered ok x) (ok x) (fun j => (ok _).deep j) (fun j => (ok _).awake) keep last due (released ok last)

/-- On every continuing branch the control table preserves
the existing result until an external program writes it. -/
theorem retained (m : (Control.step s i).kind = .member) :
    (Control.step s i).result = i.center.2.result := by
  unfold Control.step Control.update Control.commit at m ⊢
  split at m
  · change Kind.vac = .member at m
    contradiction
  rename_i h
  rw [ite_eq_right h]
  rfl

end Cycling

end
end Gacs.Paper.Seventeen.Turn
