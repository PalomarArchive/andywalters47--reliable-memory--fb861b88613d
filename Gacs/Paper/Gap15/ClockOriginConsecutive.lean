module

public import Gacs.Paper.Gap15.ClockOriginPrevious

/-! G · §19.5 → §20.2. Both identical reads have their own paid physical guards and no intervening capture. A real full high row lies strictly between them. No other fresh capture occurs before the end of this wait. -/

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


structure Successive (a b w : Time) : Prop where
  repeated : e.Duplicate a b w
  high : members j.r j.h e.y b
  dated : w ≤ b + j.s.next.high
  initial : 3*j.s.high ≤ a
  guard : j.protectedBand e.y e.a (leadIn j.s a) e.v
  coverage : linkedDates j.r j.h e.y a e.v
  next : ∀ z, a < z → z ≤ e.v → captures j.r j.h e.y z → z = w

theorem on_previous {n : ℕ} (eq : (n:Time)+1 = w)
    (time : b < w) (good : candidate j.r j.h e.y b) : b ≤ n := by
  obtain ⟨k,day⟩ := grid_candidate j.r j.h e.y j.gridline good
  rw [day,←eq,←Nat.cast_succ,Nat.cast_lt] at time
  rw [day,Nat.cast_le]
  exact Nat.le_of_lt_succ time

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem successive (room : Lift21.wideEnough ≤ j.s.plan.R) (init : j.startBirth)
    (later : ¬e.roomAt w) : ∃ a b, e.Successive a b w := by
  obtain ⟨n,eq,paid⟩ := e.earlier_grid d.word.1.1.1 later
  have first : e.u ≤ (n:Time) := le_self_add.trans (le_self_add.trans paid)
  have prior : (n:Time) < w := lt_of_lt_of_eq (lt_add_one _) eq
  have stop := prior.le.trans d.order
  obtain ⟨a,k,old⟩ := e.recalled first stop
  have guards := old.guard_at paid
  have start := old.start_at room stop guards init
  obtain ⟨u,up,c,linked,_⟩ := e.sustained
  have ua : u ≤ a := le_of_not_gt (fun z => old.no_new z (up.trans first) c)
  have chain := linked.start_at ua old.word.1.1.1
  have short : linkedDates j.r j.h e.y a w := fun t h => chain t ⟨h.1,h.2.trans d.order⟩
  obtain ⟨b,l,h,due,stamp,row,high⟩ := Nineteen.another_capture j.gridline old.word.1.1
    d.word.1.1 (old.order.trans_lt prior) short
  have bk : b ≤ k := le_of_not_gt fun m => old.last.2.2.2 _ m (e.on_previous eq h stamp) stamp
  have act : j.U.L.present (e.readAt a) := old.same.symm ▸ e.watched.2.2.2.2
  refine ⟨a,b,⟨old.word.earlier l.le bk,stamp,high,d.word.1.1,l,h,old.valid,d.valid,
    old.same.trans d.same.symm,act⟩,row,due,start,guards,chain,?_⟩
  intro z lower upper mark
  rcases lt_trichotomy z w with z'|z'|z'
  · exact False.elim (old.no_new lower (e.on_previous eq z' mark.1) mark)
  · exact z'
  exact False.elim (d.no_new z' upper mark)

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
