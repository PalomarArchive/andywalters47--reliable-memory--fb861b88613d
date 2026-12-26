module

public import Cut22.Result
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

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x y z O : ℤ}
  {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q


theorem early_bid (f : funded j.s) {dir : Bool} {g : ℤ}
    (site : y = e.y+g*j.s.B) (on : 0 ≤ g ∧ g < j.s.Q)
    (way : if dir then g+22 ≤ center j.s else center j.s+22 ≤ g)
    (last : T ≤ v+60000000*j.s.high) (mem : belonging j.A e.y y T)
    (whole : ¬Locus.Column.unbroken j.A y (v+180*j.s.high) T) :
    ∃ u v' s, Locus.Taken j.A y (v+180*j.s.high) T e.y u v' dir ∧
      belonging j.A e.y (Gap15.near j.A y dir) u ∧
      v+178*j.s.high ≤ s ∧ s < u ∧ u < s+2*j.s.high ∧
      member j.A (Gap15.near j.A y dir) s ∧ 21 < depthAt j.A (Gap15.near j.A y dir) s dir := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have area := near_area (by omega : 4000 ≤ j.s.Q) q.hit q.room
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) :
      y ∈ Set.Icc (e.y-40*j.M.B) (e.y+((j.s.Q:ℤ)+40)*j.M.B) := by
    change y ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul] at h ⊢
    omega
  have by₁ (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) (c : Bool) :
      Gap15.near j.A y c ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢
    have step : Gap15.near j.A y c = if c then y+j.s.B else y-j.s.B := rfl
    rw [step]
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have mid (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) :
      y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢; omega
  have seen (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) (z : Time)
      (l : v+20*j.s.high < z+j.s.high) (r₀ : z ≤ T) :
      Fifteen.tested j.A ⟨y,z⟩ ∧ guard j.A.M j.A.h y z true :=
    area.testedAt ready (wide y h) l (r₀.trans last)

  have loc : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B) := by
    have lo := mul_nonneg on.1 pos.le
    have hi := mul_lt_mul_of_pos_right on.2 pos
    rw [Set.mem_Icc,add_mul]
    omega
  have raise : v+20*j.s.high ≤ v+180*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have warm : j.A.M.P.upper ≤ v+180*j.s.high := by
    rw [two_mul] at ready
    exact le_self_add.trans (ready.trans raise)
  have col : Locus.Column j.A y (v+180*j.s.high) T := by
    refine ⟨j.ground,rfl,rfl,rfl,warm,?_,?_⟩
    · exact fun u k _ => (seen y (mid y loc) u ((raise.trans_lt k.1).trans_le le_self_add) k.2)
    intro c u k z l r₀
    exact seen _ (by₁ y loc c) z ((raise.trans k.1).trans_lt r₀) (l.trans k.2)
  have work := j.protocol f
  let A := v+180*j.s.high
  have short : T ≤ A+Locus.reachSpan j.s := by
    refine last.trans (add_le_add le_self_add ?_)
    unfold Locus.reachSpan
    exact mul_le_mul_of_nonneg_right (by
      have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
      exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
        (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le
  obtain ⟨u,v',k,birth⟩ := col.broken work.table j.orders (Gap15.within_J
    (short.trans (add_le_add_right (le_self_add.trans (inside_full j.s)) _))) (by
      have h := work.table.budget.cover
      unfold Gap15.lossJ at h
      omega) mem whole
  have child := birth.kept v' ⟨le_rfl,birth.latest⟩
  have copy := birth.grant.copy work.table col.width
  have parent : belonging j.A e.y (Gap15.near j.A y k) u := ⟨copy.2.1.trans child.1,copy.2.2.1.trans child.2⟩
  have z := (birth.grant.issued child.2 work.heal).2.2.1.2.2.1
  change directionOK k (j.fields.repair _).toActor.toCell at z
  rw [j.fields.actor] at z
  have q' : (j.A.F (j.A.h (Gap15.near j.A y k) u)).addr.val = g+sign k :=
    matchPitch (c:=atCell j.A ⟨Gap15.near j.A y k,u⟩) site parent.1 (sign k) (by
      unfold Gap15.near
      change Ten.shift y k j.s.B = _
      cases k <;> simp [Ten.shift,sign,sub_eq_add_neg])
  have center₁ : center (atLevel p.base j.n) = center j.s := rfl
  have same : k = dir := by
    unfold directionOK towards at z
    rw [q'] at z
    cases dir <;> cases k <;> simp [sign,delta,abs_le] at z way ⊢ <;> omega
  subst k

  obtain ⟨-,-,can,wish,-⟩ := birth.grant.issued child.2 work.heal
  have act : (j.A.F (j.A.h (Gap15.near j.A y dir) u)).kind.live := by
    rw [show (j.A.F _).kind = .member from parent.2]; trivial
  have see : viewed j.A (Gap15.near j.A y dir) u :=
    col.other _ _ ⟨birth.first.le,(le_self_add.trans birth.read).trans birth.latest⟩
  obtain ⟨s,su,us,made⟩ := recent_input j.ground see act (warm.trans birth.first.le)
  have rule : Control.Follows (j.readControl (Gap15.near j.A y dir) s)
      (j.cell (j.A.h (Gap15.near j.A y dir) u)).2 := j.physical (atTime j.A.h s) _ _ made
  have ann := wish_read rule (by
    intro no
    exact Kind.noConfusion ((show Kind.member = Kind.vac from parent.2.symm.trans no))) wish
  refine ⟨u,v',s,birth,parent,?_,su,us,ann.1.2.1,?_⟩
  · refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (birth.first.le.trans us.le))
    ring
  have := ann.2.1
  rw [Bool.not_not] at this
  exact this

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
