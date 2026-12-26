module

public import Bind22.RimPath
public import Mine.TracesDepth
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x o : ℤ} {a b c t w u T : Time} {dir : Bool}

theorem idx_raw (m : member j.A x t) : j.idx x t = (j.markAt x t).addr.val := by
  have h := j.registered m
  exact Int.emod_eq_of_lt h.2.1 h.2.2

theorem read_paid (change : ∀ x u t, producedAt j.A x u t → member j.A x t →
    (j.data x t).residence = Control.addSeat (j.readControl x u)) : SeatWrites j := by
  intro x u t made m hi
  have h : j.balance x t = (Control.addSeat (j.readControl x u)).val :=
    congrArg Fin.val (change x u t made m)
  unfold Control.addSeat at h
  split at h
  · rename_i old
    have first : member j.A x u := old.1
    have eq : Control.facing (j.readControl x u) = j.seatDir x u := by
      unfold seatDir; rw [idx_raw first]; rfl
    dsimp only at h; rw [eq] at h old
    have ne : ((j.readControl x u).side (j.seatDir x u)).2 = j.data (near j.A x (j.seatDir x u)) u :=
      (nearby old.2.2.1).2
    change j.balance x t = min 38 (min (j.balance x u+1)
      (max 17 (((j.readControl x u).side (j.seatDir x u)).2.residence.val)+1)) at h
    refine ⟨first,h.le.trans ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
    rintro r rfl
    have rear := old.2.1
    have link := old.2.2.2
    change siblings (j.occupant x u) (Control.actor ((j.readControl x u).side (j.seatDir x u))).toCell _ at link
    unfold Control.actor at link
    rw [ne] at h rear link
    exact ⟨rear,link,h.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  · exact absurd (h ▸ hi : 0 < (0:Fin (100*j.s.U+1)).val) (by simp)
def BoundWish (j : Stage p d) :=
  ∀ x u t r, producedAt j.A x u t → member j.A x t → (j.data x t).repair.wish r = .member →
    memberWish (Control.read (j.readControl x u)) r ∧ Control.edgeCredit (j.readControl x u)

theorem used_paid (f : funded j.s) (edge : BoundWish j)
    (g : Locus.Taken j.A x c T o u b dir) (test : FrontTests j.A (near j.A x dir) a T)
    (warm : a+3*j.M.P.upper ≤ c)
    (close : j.idx (near j.A x dir) u ≤ 22 ∨ (j.s.Q:ℤ) ≤ j.idx (near j.A x dir) u+23) :
    ∃ t, t < u ∧ u < t+2*j.M.P.upper ∧ member j.A (near j.A x dir) t ∧
      38 ≤ j.balance (near j.A x dir) t := by
  let y := Gap15.near j.A x dir
  obtain ⟨_,_,can,wish,_⟩ := g.grant.issued (g.kept b ⟨le_rfl,g.latest⟩).2 (j.protocol f).heal
  have mem : member j.A y u := can.1
  have act : (j.A.F (j.A.h y u)).kind.live := by
    rw [show (j.A.F _).kind = .member from mem]; trivial
  have au := warm.trans g.first.le
  have uT := (le_self_add.trans g.read).trans g.latest
  have seen := Support.inspect test (le_self_add.trans au) uT
  obtain ⟨t,tu,late,made⟩ := recent_input j.ground seen act ((le_mul_of_one_le_left zero_le
    (by norm_num : (1:Time) ≤ 3)).trans (le_add_self.trans au))
  obtain ⟨bid,credit⟩ := edge _ _ _ _ made mem wish
  have was : member j.A y t := bid.2.1
  have low : a+j.M.P.upper ≤ t := by
    refine le_of_add_le_add_right (a:=2*j.M.P.upper) (le_trans ?_ (au.trans late.le))
    exact le_of_eq (by ring)
  have run : MemberRun j.A y t u := by
    refine ⟨j.ground,tu.le,?_,fun q hq => test.check (.inl rfl)
      ((le_self_add.trans low).trans hq.1) (hq.2.trans uT)⟩
    exact still_member (j:=j) (x:=y) ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3)).trans test.warm)
      low (fun _ hw => test.check (.inl rfl) hw.1 (hw.2.trans uT))
      (fun r _ hw => test.check (.inr ⟨r,rfl⟩) hw.1 (hw.2.trans uT))
      was tu.le (late.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) mem
  refine ⟨t,tu,late,was,credit ?_⟩
  have eq : j.idx y u = (j.markAt y t).addr.val := (run.fixed (j.protocol f).table).trans (idx_raw was)
  change j.idx y u ≤ 22 ∨ (j.s.Q:ℤ) ≤ j.idx y u+23 at close
  rw [eq] at close
  exact close

/-- The local register write used in the backward argument is the actual
member output, including the case of a newly written member. -/
theorem seat_writes (j : Stage p d) : SeatWrites j := by
  apply read_paid
  intro x u t made mem
  have a : Control.Follows (j.readControl x u) (j.cell (j.A.h x t)).2 :=
    j.physical (atTime j.A.h u) x _ made
  exact a.seat mem

/-- Every live member bid records the stronger old guard on this stage. -/
theorem bound_wish (j : Stage p d) : BoundWish j := by
  intro x u t dir made mem signal
  have a : Control.Follows (j.readControl x u) (j.cell (j.A.h x t)).2 :=
    j.physical (atTime j.A.h u) x _ made
  have out : (j.cell (j.A.h x t)).2.kind = .member := mem
  have w := RecoveryWindow.wish_read a (by rw [out]; decide) (q := dir) signal
  exact ⟨w.1,w.2.2⟩

end
end Gacs.Paper.Frontier.Stage
