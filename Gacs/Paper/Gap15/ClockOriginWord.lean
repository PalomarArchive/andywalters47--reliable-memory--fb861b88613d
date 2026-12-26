module

public import Gacs.Paper.Gap15.ClockFocus

/-! G · §19.5 → §20.2. Trace a displayed letter to its original capture and every intervening structural observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


structure Record (t w z : Time) : Prop where
  last : Nineteen.last j.r j.h e.y z t
  word : currentWord j.r j.h e.y w z
  valid : Nineteen.accepted j.r.tracks (Nineteen.block j.s j.L j.h e.y w)
  same : e.readAt w = decoded j.r j.h e.y e.u

theorem recalled (lo : e.u ≤ t) (hi : t ≤ e.v) : ∃ w z, e.Record t w z := by
  have active := e.watched.2.2.2.2
  rw [← e.holds t lo hi] at active
  obtain ⟨z,last,⟨w,pick,good⟩,eq⟩ := Nineteen.actual j.r j.h j.gridline active
  have old : fromRow j.r j.h e.y z = e.readAt w := Nineteen.retained_at j.gridline pick
  exact ⟨w,z,last,pick,good,old.symm.trans (eq.symm.trans (e.holds _ lo hi))⟩

namespace Record
variable {e} (d : e.Record t w v)
include d

theorem order : w ≤ t := d.word.1.2.1.trans d.last.1

theorem covered (lo : w ≤ b) (hi : b ≤ t) : ∃ z, Nineteen.last j.r j.h e.y z b :=
  let ⟨_,h,_⟩ := d.word.recent j.gridline d.last lo hi
  ⟨_,h⟩

theorem no_new (later : w < u) (hi : u ≤ t) (fresh : captures j.r j.h e.y u) : False := by
  have z : u ≤ v := le_of_not_gt fun after => d.last.2.2.2 _ after hi fresh.1
  exact later.ne ((d.word.earlier later.le z).unique fresh.self)

theorem linked : linkedDates j.r j.h e.y w t := by
  intro b h
  obtain ⟨z,a,pick⟩ := d.word.recent j.gridline d.last h.1 h.2
  exact ⟨z,pick.1.2.1,a.1,a.2.1,a.2.2.1⟩
end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
