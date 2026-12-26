module

public import Gacs.Paper.Time19.PressureDeathCause

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

variable {n : ℕ}

def leftBy (e : Round g) (c : ℤ) (m : ℕ) :=
  ∃ i : Address e.j.s, Expelled e (body e.j c i.val) i.val (onset e c i) (↑(m+1:ℕ))

theorem firstExit (inside : ¬trailOut e c (↑(n+1:ℕ))) (some : leftBy e c n) :
    ∃ i q m, m ≤ n ∧ StartLoss e c i q m := by
  have found : ∃ m, leftBy e c m := ⟨n,some⟩
  let l := Nat.find found
  have paid : l ≤ n := Nat.find_min' found some
  have none : ∀ u : Time, u < (↑(l+1:ℕ):Time) → steady e c u := by
    intro u before i v dt alive
    have hi := (dt.trans before.le).trans (Nat.cast_le.mpr (Nat.succ_le_succ paid))
    refine ⟨Classical.byContradiction fun far => inside ⟨i,v,hi,alive,far⟩,?_⟩
    rintro ⟨m,q,fr,old,early,w⟩
    have lt : m < l := Nat.lt_of_succ_lt_succ (Nat.cast_lt.mp (early.trans_lt before))
    exact Nat.find_min found lt ⟨i,m,q,fr,old,le_rfl,w⟩
  obtain ⟨i,m,q,fr,lo,hi,calm,same,old,step,dead,-⟩ := Nat.find_spec found
  have room : m ≤ l := Nat.le_of_succ_le_succ (Nat.cast_le.mp hi)
  have qClear := none q (lo.trans_le hi)
  have mClear := none m ((Nat.cast_lt.mpr (Nat.lt_succ_self m)).trans_le hi)
  have at' : stands e c i m := by
    refine ⟨?_,?_,Nat.cast_le.mpr fr⟩
    · change (e.j.cell (e.j.h _ _)).2.kind = _
      rw [← same]; exact old.1
    · change (e.j.cell (e.j.h _ _)).2.core.val.addr.val = _
      rw [← same]; exact old.2
  have old : stands e c i q := by
    rcases le_total q m with a|a
    · exact at'.back old a fun t ht => .inr (calm t ht.1 ht.2)
    · exact ⟨old.1,old.2,at'.2.2.trans a⟩
  exact ⟨i,q,m,room.trans paid,qClear,mClear,lo,old,same,step,dead⟩

theorem firstDeath : FirstDeath := by
  intro seed g e y n loss cap c
  apply or_iff_not_imp_left.mpr
  intro inside
  obtain ⟨i,u,dt,alive,off|killed⟩ := loss
  · exact (inside ⟨i,u,dt,alive,off⟩).elim
  obtain ⟨z,q,m,paid,start⟩ := firstExit inside ⟨i,killed⟩
  have early := start.before.le.trans ((Nat.cast_le.mpr (Nat.succ_le_succ paid)).trans cap)
  exact ⟨z,q,m,paid,start,start.cause seed early⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
