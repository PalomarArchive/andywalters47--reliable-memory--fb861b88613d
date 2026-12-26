module

public import Gacs.Paper.S17.Relight.LastingMark

/-! §17.2. A persistent gap pays the first ordinary write after a meeting. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


open Seventeen.Locus Seventeen.Seam
namespace Lasting
variable {dir : Bool} {u : Time}


/-- Two producing reads suffice. The first sees the missing joint and
writes a mark, the second reads that mark and reloads the timer. -/
theorem charged (f : funded j.s) (l : MemberRun j.A x a b)
    (h : MemberRun j.A (near j.A x dir) a b)
    (gap : ∀ z ∈ Set.Ico a u, ¬j.contact x dir z)
    (hit : j.contact x dir u) (ub : u ≤ b) (warm : a+4*j.M.P.upper ≤ t) (tu : t ≤ u) :
    65 ≤ (j.countAt x t).val := by
  have room : a+2*j.M.P.upper+2*j.M.P.upper ≤ t := by
    rw [add_assoc,←add_mul,show (2:Time)+2=4 by norm_num]
    exact warm
  have early := le_self_add.trans room
  have at' := le_self_add.trans early
  obtain ⟨v,av,vt,back,second⟩ := (l.during le_rfl at' (tu.trans ub)).latest early
  have far : a+2*j.M.P.upper ≤ v := le_of_add_le_add_right (room.trans back.le)
  obtain ⟨w,aw,wv,_,first⟩ := (l.during le_rfl av (vt.le.trans (tu.trans ub))).latest far
  have wu := wv.trans_le (vt.le.trans tu)
  have live := l.live v ⟨av,vt.le.trans (tu.trans ub)⟩
  have mark := marked_read j.memberUpdates first live (frame f l h aw wu.le ub hit)
    (gap w ⟨aw,wu⟩)
  exact paused (j.physical (atTime j.h v) x _ second) live (l.live t ⟨at',tu.trans ub⟩) mark

/-- A contact with eleven clear dwells of separation has no ordinary
renewal on this side from H before until 2H after first meeting. -/
theorem margin (f : funded j.s) (l : MemberRun j.A x a b)
    (h : MemberRun j.A (near j.A x dir) a b) (warm : a+11*j.M.P.upper ≤ u)
    (ub : u ≤ b) (gap : ∀ z ∈ Set.Ico a u, ¬j.contact x dir z)
    (hit : j.contact x dir u) (tb : t ≤ b) (before : u < t+j.M.P.upper)
    (last : t < u+2*j.M.P.upper) : ¬j.ticket x t := by
  obtain ⟨w,eq⟩ := exists_add_of_le (le_add_self.trans warm : 11*j.M.P.upper ≤ u)
  let s := w + 9*j.M.P.upper
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  have dates : a+4*j.M.P.upper ≤ s ∧ s ≤ u ∧ s < t ∧ t ≤ s+4*j.M.P.upper := by
    unfold s
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat,NNReal.coe_zero,← NNReal.coe_inj] at warm before eq pos last ⊢
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  have charge := charged f l h gap hit ub dates.1 dates.2.1
  rintro ⟨_,_,y,yt,renew⟩
  let z := max s y
  have zt : z < t := max_lt dates.2.2.1 yt
  have run := l.during (le_self_add.trans dates.1) (show s ≤ z from le_max_left _ _) (zt.le.trans tb)
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have price : (j.countAt x s).val ≤ (j.countAt x z).val+g.n :=
    j.spent_run run g (fun d => d.marchWait.val) timer_spent
  rw [renew z ⟨le_max_right _ _,zt⟩] at price
  have many : 12+1 < g.n := by omega
  have low := le_of_add_le_add_left ((interior_toll g run 12 many).trans
    ((g.point many.le).2.1.trans (zt.le.trans dates.2.2.2)))
  have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have lo := j.M.P.pos
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,
      NNReal.coe_ofNat,NNReal.coe_zero,NNReal.coe_natCast] at low ratio lo
  norm_num at low
  change 12 * (j.M.P.lower:ℝ) ≤ 4 * (j.M.P.upper:ℝ) at low
  linarith only [low,ratio,lo]

end Lasting
end Stage

end
end Gacs.Paper.Frontier
