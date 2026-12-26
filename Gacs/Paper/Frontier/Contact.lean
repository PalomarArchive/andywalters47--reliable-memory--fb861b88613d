module

public import Gacs.Paper.Frontier.Service

/-! G → E, Lemma 21.3. Extract a real occupancy loss from the §21 observer on the same physical history, including latent occupants. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

abbrev showAt (x : ℤ) (t : Time) := see (shown p.orbit) j.n j.w x t
abbrev present (x : ℤ) (t : Time) := j.M.L.present (j.h x t)
abbrev pigment (x : ℤ) (t : Time) := (j.L.display (j.h x t)).color

theorem display {x : ℤ} {v : Time} {a : Paint} :
    j.showAt x v = some a ↔ j.present x v ∧ j.L.display (j.h x v) = a := by
  rw [showAt,see_hist]
  change j.L.paint (j.h x v) = some a ↔ _
  unfold Layer.paint
  split
  · rename_i h
    exact ⟨fun e => ⟨h,Option.some.inj e⟩,fun e => congrArg some e.2⟩
  rename_i k
  exact ⟨(fun e => by cases e),fun e => (k e.1).elim⟩

/-- A genuine contact loss, including the position and the
actual predecessor switch of the disappearing letter. -/
structure Loss (x : ℤ) (v : Time) where
  y : ℤ
  prior : Time
  near : |y-x| < (j.M.B:ℤ)
  stamp : switch j.h y prior
  event : Seven.nextSwitch j.h y prior v
  old : j.present y prior
  gone : ¬j.present y v

/-- Converging contacts in a finite tile give a real loss at
the trailing date. No site or predecessor is supplied by G. -/
theorem loss {x : ℤ} {v t : Time} (pos : 0 < v)
    (k : trailing (shown p.orbit) j.w j.n x v t) : Nonempty (j.Loss x v) := by
  have e (y : ℤ) : ∃ z u, u < v ∧ ∀ r, u < r → r < v → j.h y r = z :=
    prior_at j.A j.ground.regular.right j.ground.regular.finite pos
  choose z u low fixed using e
  let I := Finset.Icc (x-j.M.B) (x+j.M.B)
  obtain ⟨y,_,m⟩ := Finset.exists_max_image I u (Finset.nonempty_Icc.mpr (by omega))
  obtain ⟨r,a,b,q,g,d,h⟩ := k.2.1 _ (low y)
  change |q-x| < (j.M.B:ℤ) at d
  have r₀ : u q < r := (m q (Finset.mem_Icc.mpr (by have := abs_lt.mp d; omega))).trans_lt a
  have l : j.present q r := (j.display.mp h).1
  have gone : ¬j.present q v := fun alive =>
    k.2.2 _ le_rfl k.1 ⟨q,_,d,j.display.mpr ⟨alive,rfl⟩⟩
  have old : j.M.L.present (z q) := by rw [←fixed _ _ r₀ b]; exact l
  have c : switch j.h q v := Or.inr ⟨z q,⟨u q,low q,fixed q⟩,fun w => gone (Eq.mpr (congrArg j.M.L.present w) old)⟩
  obtain ⟨w,s,b₀,_⟩ := Thirteen.prior j.ground.regular.finite pos c
  refine ⟨⟨q,w,d,s,b₀,?_,gone⟩⟩
  obtain ⟨a₁,a₂,a₃⟩ := exists_between (max_lt (low q) b₀.1)
  have same : j.h q a₁ = j.h q w := Fourteen.throughout j.ground.regular.right b₀ ((le_max_right _ _).trans a₂.le) a₃
  have h₁ := fixed q a₁ ((le_max_left _ _).trans_lt a₂) a₃
  rw [same] at h₁
  exact Eq.mpr (congrArg j.M.L.present h₁) old

end Stage

end
end Gacs.Paper.Frontier
