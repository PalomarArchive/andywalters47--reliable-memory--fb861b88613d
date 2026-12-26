module

public import Gacs.Paper.Time19.PressureLaterRise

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

theorem gridChanged (e : Round g) (y : ℤ) (n : ℕ) (pos : 0 < n) :
    switch e.j.h y (n:Time) ↔ e.j.h y ((n-1:ℕ):Time) ≠ e.j.h y (n:Time) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have d : discrete e.j.h := Nineteen.grid (installed g).qread e.j.w e.j.n
  have h := Seven.grid_switch (sample e.j.h) y m
  rw [hold_sample d,← Nat.cast_succ] at h
  exact h.trans ne_comm

theorem liveCoin : LiveCoin := by
  intro g e c k n mid current old positive
  let y := body e.j c k.val
  let p := installed g
  have on : e.j.present y n := (p.present _ _).mpr
    (current.on.trans_ne (by decide : Kind.germ ≠ .vac))
  have was : e.j.present y ((n-1:ℕ):Time) := (p.present _ _).mpr
    (old.on.trans_ne (by decide : Kind.germ ≠ .vac))
  have h : watch p.qread e.j.n e.j.w y n = e.j.h y n := presentRead p.qread e.j.n e.j.w on
  have before : watch p.qread e.j.n e.j.w y ((n-1:ℕ):Time) = e.j.h y ((n-1:ℕ):Time) :=
    presentRead p.qread e.j.n e.j.w was
  constructor
  · rintro ⟨l,eq,read⟩
    obtain rfl : n = l := Nat.add_right_cancel eq
    rw [h,before] at read
    exact ⟨current,mid,read.1.1.2.2,read.1.2.1,read.1.2.2,
      (gridChanged e y _ positive).mpr read.2⟩
  intro rise
  refine ⟨n,rfl,?_⟩
  rw [h,before]
  exact ⟨⟨⟨current.on,current.addr.trans mid,rise.atStart⟩,rise.room,rise.count⟩,
    (gridChanged e y _ positive).mp rise.changed⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
