module

public import Gacs.Paper.Gap15.ClockCutOrigin

/-! G · §16.4 → §20.2. A silent Finish has two distinct actual accepted captures of the same letter, one in use on the late old row. No choice of clean neighbors can give that letter as the next update of the old one. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


def readAt (t : Time) := content j.r.tracks (Nineteen.block j.s j.L j.h e.y t)

structure Duplicate (u z v : Time) : Prop where
  old : currentWord j.r j.h e.y u z
  recorded : candidate j.r j.h e.y z
  late : highRow j.r j.h e.y z
  fresh : captures j.r j.h e.y v
  past : u < z
  step : z < v
  oldOK : Nineteen.accepted j.r.tracks (Nineteen.block j.s j.L j.h e.y u)
  newOK : Nineteen.accepted j.r.tracks (Nineteen.block j.s j.L j.h e.y v)
  same : e.readAt u = e.readAt v
  active : j.U.L.present (e.readAt u)

theorem Duplicate.failed (h : e.Duplicate u t v) :
    ¬Ten.allowed j.U.L j.U.Tr (e.readAt u) (e.readAt v) := by
  rintro ⟨i,k,c,d⟩
  have on : j.U.L.present i.center := k.symm ▸ h.active
  apply j.U.valid.marked i c on
  rw [←d,k,h.same]

theorem written (l : e.u ≤ v) (h : v ≤ e.v) (g : candidate j.r j.h e.y v) :
    j.U.L.present (fromRow j.r j.h e.y v) ∧
      fromRow j.r j.h e.y v = decoded j.r j.h e.y e.u := by
  have on := e.watched.2.2.2.2
  rw [←e.holds v l h] at on
  have a := Nineteen.from_now j.gridline g on
  exact ⟨(congrArg j.U.L.present a).mp on,a.symm.trans (e.holds v l h)⟩

theorem duplicate (lo : e.u ≤ t) (order : t < v) (hi : v ≤ e.v)
    (stamp : candidate j.r j.h e.y t) (high : highRow j.r j.h e.y t)
    (fresh : captures j.r j.h e.y v) : ∃ u, e.Duplicate u t v := by
  obtain ⟨on,prev⟩ := e.written lo (order.le.trans hi) stamp
  obtain ⟨now,cur⟩ := e.written (lo.trans order.le) hi fresh.1
  obtain ⟨u,keep,clean⟩ := Nineteen.picked j.r j.h j.gridline on
  have lt := keep.1.2.1.lt_of_ne (fun h => keep.1.1.2.1.now.2.not_high (h.symm ▸ high))
  have a : fromRow j.r j.h e.y t = e.readAt u := retained_at j.gridline keep
  have d : fromRow j.r j.h e.y v = e.readAt v := retained_at j.gridline fresh.self
  refine ⟨u,keep,stamp,high,fresh,lt,order,clean,?_,
    a.symm.trans (prev.trans (cur.symm.trans d)),a ▸ on⟩
  obtain ⟨w,at',good⟩ := Nineteen.picked j.r j.h j.gridline now
  have eq := at'.unique fresh.self
  exact eq ▸ good

end Stage.Pending

end
end Gacs.Paper.Frontier
