module

public import Gacs.Paper.Time19.PressureCounting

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}
variable {n : ℕ}

theorem switchAt (different : j.h y (↑(n+1:ℕ)) ≠ j.h y n) :
    switch j.h y (↑(n+1:ℕ)) := by
  refine .inr ⟨j.h y n,?_,different⟩
  rw [Nat.cast_succ]
  refine ⟨n,lt_add_one _,fun t l u => ?_⟩
  have eq : j.h y t = j.h y ⌊t⌋₊ := Nineteen.grid p.qread j.w j.n y t
  rw [eq,(Nat.floor_eq_iff (zero_le : (0:Time) ≤ t)).mpr ⟨l.le,u⟩]

theorem beforeSwitch (loc : LocalInput j.trial p.orbit j.n x j.w)
    (safe : inner p.plan j.n x y) (paid : ((n+1:ℕ):Time) ≤ byFinish p.plan j.n + 3*j.s.high)
    (stamp : switch j.h y (↑(n+1:ℕ))) (on : j.present y n) :
    ∃ q, q < (↑(n+1:ℕ):Time) ∧ ((n+1:ℕ):Time) < q+j.s.high ∧ j.h y q = j.h y n ∧
      Follows (sight j y q) (j.data y (↑(n+1:ℕ))) := by
  obtain ⟨u,du,s,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite y n
  have next : Seven.nextSwitch j.h y u (↑(n+1:ℕ)) := by
    refine ⟨du.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n)),stamp,?_⟩
    intro v low sw
    obtain ⟨k,rfl⟩ := switches_integer (Nineteen.grid p.qread j.w j.n) sw
    by_contra! small
    exact low.not_ge (last k (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp small))) sw)
  change j.h y n = j.h y u at eq
  have old : j.present y u := by
    change j.M.L.present (j.h y u)
    rw [←eq]; exact on
  obtain ⟨q,_,lo,hi,back,step⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite s next old (dayGuard loc safe paid)
  have pos := j.M.P.pos
  exact ⟨q,lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) lo,hi,back.trans eq.symm,
    j.physical _ _ _ step⟩
theorem beforeSwitch' (loc : LocalInput j.trial p.orbit j.n x j.w)
    (safe : inner p.plan j.n x y) (paid : ((n+1:ℕ):Time) ≤ byFinish p.plan j.n + 3*j.s.high)
    (stamp : switch j.h y (↑(n+1:ℕ))) (on : j.present y n) :
    ∃ q, q < (↑(n+1:ℕ):Time) ∧ ((n+1:ℕ):Time) < q+j.s.high ∧
      (∀ t, q ≤ t → t ≤ n → j.h y t = j.h y n) ∧ j.h y q = j.h y n ∧
      Follows (sight j y q) (j.data y (↑(n+1:ℕ))) := by
  obtain ⟨u,du,s,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite y n
  have next : Seven.nextSwitch j.h y u (↑(n+1:ℕ)) := by
    refine ⟨du.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n)),stamp,?_⟩
    intro v low sw
    obtain ⟨k,rfl⟩ := switches_integer (Nineteen.grid p.qread j.w j.n) sw
    by_contra! small
    exact low.not_ge (last k (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp small))) sw)
  change j.h y n = j.h y u at eq
  have old : j.present y u := by
    change j.M.L.present (j.h y u)
    rw [←eq]; exact on
  obtain ⟨q,uq,lo,hi,back,step⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite s next old (dayGuard loc safe paid)
  have pos := j.M.P.pos
  refine ⟨q,lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) lo,hi,?_,back.trans eq.symm,
    j.physical _ _ _ step⟩
  intro t qt tn
  by_contra ne
  obtain ⟨v,x,z,sw⟩ := Thirteen.change_between j.ground.regular.right tn (Ne.symm ne)
  exact (uq.trans (qt.trans_lt x)).not_ge (last v z sw)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
