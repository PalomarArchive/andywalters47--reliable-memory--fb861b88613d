module

public import Door22.Door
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

/- Genuine birth after the fixed reference date. Adapted from CLAUDE_1 flank_step. Either side may supply the donor. -/
set_option maxHeartbeats 1600000 in

theorem cross_step (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} {g : ℤ} {A : Time} (ref : A+10*j.s.high = b)
    (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (free₀ : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → z ∉ Ten.I j.s.B y true)
    (free : ∀ d z s, hitAt j.s j.L j.h e.y e.a false z s → z ∉ Ten.I j.s.B (Gap15.near j.A y d) true)
    (site : y = O+g*j.s.B)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 109*(j.s.B:ℤ))
    (none' : ∀ z, b ≤ z+10*j.s.high → z+3*j.s.high ≤ b → ¬belonging j.A O y z)
    (mem : belonging j.A O y t) (lo : b ≤ t+10*j.s.high) (hi : t ≤ v+60000000*j.s.high) :
    ∃ dir u v', Locus.Taken j.A y A t O u v' dir ∧ belonging j.A O (Gap15.near j.A y dir) u ∧
      j.rested y v' ∧ (if dir then g+sign dir ≤ center j.s+21 else center j.s ≤ g+sign dir+21) := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (5000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 5000 ≤ j.s.Q by omega)
  obtain ⟨w,u₀,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  have hA : A = w+299999999990*j.s.high := by
    apply add_right_cancel (b:=10*j.s.high)
    rw [ref,eq]
    ring
  have Ab : A+10*j.s.high = b := by rw [hA,eq]; ring
  have wA : w ≤ A := by rw [hA]; exact le_self_add
  have At : A ≤ t := le_of_add_le_add_right (Ab.le.trans lo)
  obtain ⟨g₀,hg⟩ : ∃ g₀, g₀ = w+299999999997*j.s.high := ⟨_,rfl⟩
  have gA : g₀ = A+7*j.s.high := by rw [hg,hA]; ring
  have gb : g₀+3*j.s.high = b := by rw [gA,←Ab]; ring
  have Ag : A+j.s.high < g₀ := by
    rw [gA]
    exact add_lt_add_right (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right (by norm_num) pos)) _
  rcases le_or_gt t g₀ with early|gt
  · exact (none' t lo ((add_le_add_left early _).trans gb.le) mem).elim
  have test (z : Time) (l : w < z+j.s.high) (h : z ≤ t) := q.wide_test f eq warm (c:=c) (close.trans (by omega)) free₀ l (h.trans hi)
  have test' (d : Bool) (z : Time) (l : w < z+j.s.high) (h : z ≤ t) := q.wide_test f eq warm (c:=c) (y:=Gap15.near j.A y d)
    (by
      have step : Gap15.near j.A y d = if d then y+j.s.B else y-j.s.B := rfl
      rw [abs_le] at close ⊢
      rw [step]
      cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega) (free d) l (h.trans hi)
  have col : Loose j.A y A t := by
    refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [two_mul] at warm
      exact (le_self_add.trans warm).trans wA
    · exact fun z h _ => test z ((wA.trans_lt h.1).trans_le le_self_add) h.2
    exact fun d u hu _ z zu uz => test' d z ((wA.trans hu.1).trans_lt uz) (zu.trans hu.2)
  have see : ∀ z ∈ Set.Icc A t, viewed j.A y z :=
    fun u hu z zu uz => test z ((wA.trans hu.1).trans_lt uz) (zu.trans hu.2)
  have reach := q.near_lee_dates eq hi
  have short : t ≤ A+reachSpan j.s := reach.trans (add_le_add_left wA _)
  have work := j.protocol f
  by_cases whole : Column.unbroken j.A y A t
  · exfalso
    have h := col.initial work.table whole mem Ag gt.le
    have before : A+j.A.M.P.upper < g₀ := Ag
    have seen := see g₀ ⟨le_self_add.trans Ag.le,gt.le⟩
    have seen' := see t ⟨At,le_rfl⟩
    by_cases now : (atCell j.A ⟨y,g₀⟩).kind = .member
    · exact none' g₀ (by rw [gA,←Ab,add_assoc]; exact add_le_add_right le_add_self _) gb.le
        (h.loose_current col work.table before le_rfl seen' seen now).1
    obtain ⟨hold⟩ := col.lifetime (z':=⟨y,t⟩) gt.le h.2.2 before le_rfl seen short
    have old := hold.old work.table now mem.2
    have beside : |y-Nineteen.place j.s O n| ≤ 110*(j.s.B:ℤ) := by
      rw [abs_le] at close ⊢
      rw [abs_lt] at near
      omega
    have calm := q.near_lee_past f near eq
    rw [←hg] at calm
    have cap : g₀ ≤ w+reachSpan j.s := gt.le.trans reach
    refine j.quiet_old f (calm y (by omega)) warm cap cap calm on (beside.trans (by omega)) past ?_ prior
      (h.loose_colony col work.table before le_rfl seen')
      ⟨h.2.2 _ ⟨le_rfl,gt.le⟩,now,old.trans (Nat.add_le_add_left hold.charges _)⟩
    rw [min_self]
    refine wait.trans ?_
    rw [hg]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨u,v',k,birth⟩ := col.broken work.table j.orders (Gap15.within_J
    (short.trans (add_le_add_right (le_self_add.trans (inside_full j.s)) _))) (by
      have h := work.table.budget.cover
      unfold Gap15.lossJ at h
      omega) mem whole
  have child := birth.kept v' ⟨le_rfl,birth.latest⟩
  have copy := birth.grant.copy work.table col.width
  have parent : belonging j.A O (Gap15.near j.A y k) u := ⟨copy.2.1.trans child.1,copy.2.2.1.trans child.2⟩
  have z := (birth.grant.issued child.2 work.heal).2.2.1.2.2.1
  change directionOK k (j.fields.repair _).toActor.toCell at z
  rw [j.fields.actor] at z
  have q' : (j.A.F (j.A.h (Gap15.near j.A y k) u)).addr.val = g+sign k :=
    matchPitch (c:=atCell j.A ⟨Gap15.near j.A y k,u⟩) site parent.1 (sign k) (by
      unfold Gap15.near
      change Ten.shift y k j.s.B = _
      cases k <;> simp [Ten.shift,sign,sub_eq_add_neg])
  have center₁ : center (atLevel p.base j.n) = center j.s := rfl

  refine ⟨k,u,v',birth,parent,j.rest_of_birth f birth (a:=w) ?_ fun z h => test z (h.1.trans_le le_self_add)
    (h.2.trans ((le_self_add.trans birth.read).trans birth.latest)),?_⟩
  · refine le_trans ?_ birth.first.le
    rw [hA]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  unfold directionOK towards at z
  rw [q'] at z
  cases k <;> simp [sign,delta,abs_le] at z ⊢ <;> omega

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
