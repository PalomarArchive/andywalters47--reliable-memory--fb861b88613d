module

public import Gacs.Paper.Gap15.ClockOriginScar

/-! G · §19.5 → §20.2. Every actual captured word pays for the width and age reserve of either protected interior strip before any assumed recovery. -/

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


open Gap15 Fifteen

def freshRow (w : Time) :=
  ∀ t ∈ Set.Icc (seedAt j.s w) w, members j.r j.h e.y t ∧ lowRow j.r j.h e.y t

theorem fresh_charge (room : 400000000 ≤ j.s.plan.R) : 400000000*j.s.Q ≤ j.s.U := by
  have pos : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have q := Nat.mul_le_mul_right j.s.Q (room.trans (Nat.le_mul_of_pos_right _ pos))
  unfold Level.U Level.stop Level.growing
  omega

theorem freshWide (room : 400000000 ≤ j.s.plan.R) (fresh : e.freshRow w)
    (date : t ∈ Set.Icc (seedAt j.s w) w) (on : k < j.s.Q) :
    (stateRow j.r j.h e.y t k).age.val + 1000000000 < j.s.U-1 := by
  obtain ⟨row,low⟩ := fresh t date
  have q := fresh_charge (j:=j) room
  have sz := patch_size (s:=j.s) room
  have drift := pitch_distance (n:=j.s.Q) row.2.1
    (by omega : j.s.Q/2 < j.s.Q) k on (by omega) (by omega)
  change 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  omega

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem settled_before (cost : 3*j.s.high ≤ w) : e.freshRow w :=
  fun t h => d.word.1.1.2.1 t h.2 ((seed_date cost).ge.trans (add_le_add_left h.1 _))

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
