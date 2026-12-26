module

public import Gacs.Paper.S17.ScarEvict
public import Gacs.Paper.S17.ScarScan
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

/-! §17.2 → §20.2. The centered impact test funds the entire old-stock search. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow.Urgent
open Seventeen.Locus
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- All dates in these columns have actual prior reads and
activation guards. The extra side pitch pays for parental reads. -/
theorem search_area {l h : ℤ} (lo : e.y ≤ l) (hi : h ≤ e.y+(j.s.Q:ℤ)*j.M.B)
    (site : x ∈ Set.Ico (l-j.M.B) (h+j.M.B)) :
    Locus.Column j.A x (v+20*j.s.high) (v+60000000*j.s.high) ∧
    ∀ u ∈ Set.Icc (v+20*j.s.high) (v+60000000*j.s.high), viewed j.A x u := by
  have area := e.healing_area q.hit q.room
  have after : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have loc : x ∈ Set.Icc (e.y-2*j.M.B) (e.y+((j.s.Q:ℤ)+2)*j.M.B) := by
    rw [Set.mem_Ico] at site
    rw [Set.mem_Icc,add_mul]
    omega
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,fun _ k => area.viewAt after loc k⟩
  · rw [two_mul] at after
    exact le_self_add.trans after
  · intro u z _
    exact area.testedAt after loc (z.1.trans_le le_self_add) z.2
  · intro r u date
    apply area.viewAt after _ date
    rw [Set.mem_Ico] at site
    unfold Gap15.near Ten.shift
    rw [Set.mem_Icc,add_mul,show j.A.M.B = j.M.B from rfl]
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- No immersed nonmember within 6463 ages of the terminal
clock remains between the two physical marks. The search
is over all integer bases, with no grid convention. -/
theorem no_old {l h : ℤ} (f : funded j.s)
    (lo : e.y ≤ l) (hi : h ≤ e.y+(j.s.Q:ℤ)*j.M.B)
    (small : h ≤ l+(delta:ℤ)*j.M.B)
    (left : member j.A (l-j.M.B) (v+22*j.s.high))
    (right : member j.A h (v+22*j.s.high))
    (site : x ∈ Set.Ico l h)
    (date : t ∈ Set.Icc (v+11215*j.s.high) (v+60000000*j.s.high))
    (live : (atCell j.A ⟨x,t⟩).kind.live)
    (no : (atCell j.A ⟨x,t⟩).kind ≠ .member) :
    (atCell j.A ⟨x,t⟩).age.val + 6463 < j.s.U-1 := by
  have area := q.scanner f lo hi small
  refine area.no_aged (realClock j) (actualPurge j)
    (fun _ g => (q.search_area lo hi g).1)
    (fun _ g => (q.search_area lo hi g).2)
    left right ?_ site ?_ date.2 ?_ live no
  · have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  · rw [show v+22*j.s.high+oldLag j.s delta=v+11215*j.s.high by
      unfold oldLag delta; push_cast; ring]
    exact date.1
  · apply date.2.trans
    rw [add_assoc]
    apply add_le_add_right
    unfold reachSpan
    have width := q.core.size
    exact le_add_self.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by
      exact_mod_cast (by omega : 60000000 ≤ 10000000*j.s.Q)) zero_le) _)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
