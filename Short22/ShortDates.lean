module

public import Middle22.ElderToll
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
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- A birth of pitch k at b through its neighbour m in direction dir. -/
structure Gift27 (e : j.RecoveryWindow) (v T : Time) (k m : ℕ) (dir : Bool) (u b : Time) : Prop where
  back : b < u+j.s.high
  first : u < b
  live : member j.A (Seventeen.baseAt j.A e.y m) u
  free : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) u)).decaying = false
  meet : j.contact (Seventeen.baseAt j.A e.y k) dir b
  empty : ∀ z, u ≤ z → z < b → ¬member j.A (Seventeen.baseAt j.A e.y k) z
  stands : ∀ z, u ≤ z → z ≤ b+30*j.s.high → z ≤ T → member j.A (Seventeen.baseAt j.A e.y m) z
  rises : ∀ t, b ≤ t → t ≤ dusk j v → (∀ z ∈ Set.Icc b t, member j.A (Seventeen.baseAt j.A e.y k) z) →
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).healing.val =
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) u)).healing.val+1
  keeps : ∀ t, u ≤ t → t ≤ dusk j v → (∀ z ∈ Set.Icc u t, member j.A (Seventeen.baseAt j.A e.y m) z) →
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) t)).healing.val =
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) u)).healing.val
  calm : ∀ z, b ≤ z → z < b+2*j.s.high → z ≤ dusk j v →
    (∀ y ∈ Set.Icc b z, member j.A (Seventeen.baseAt j.A e.y k) y) →
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).dying.self = false


theorem dusk_near27 (h : dawn j v ≤ s) (t₁ : t ≤ dusk j v) : t ≤ s+((3090000:ℕ):Time)*j.s.high := by
  refine t₁.trans (le_trans ?_ (add_le_add_left h _))
  unfold dusk dawn
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
theorem Urgent.loss_test27 (q : e.Urgent i v c b) (Td : T ≤ dusk j v)
    (h : e.CentreLoss r v T k t w) (dz : v+45560*j.s.high ≤ z) (zt : z ≤ t) :
    guard j.M j.h (Seventeen.baseAt j.A e.y k) z true :=
  (q.early_tests (h.hi.trans_le r.inside) (((h.act.before.le.trans h.stop).trans Td).trans (dusk_room j v))).check
    (.inl rfl) dz zt

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (Td : T ≤ dusk j v) (gd : dawn j v+j.s.high ≤ g)
include q f init big Td gd

/-- One step back along the stored depth. If the neighbour was on its last count, the reader was as deep before. -/
theorem Urgent.raw_link27 (lends : j.Lends) {dir : Bool} (on : k < j.s.Q) (on' : m < j.s.Q)
    (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m)
    (lo : g+2*j.s.high ≤ s) (hi : s ≤ T) (live : member j.A (Seventeen.baseAt j.A e.y k) s)
    (deep : n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir) :
    ∃ u < s, s < u+2*j.s.high ∧ (atCell j.A ⟨Seventeen.baseAt j.A e.y k,s⟩).kind.live ∧ member j.A (Seventeen.baseAt j.A e.y k) u ∧
      member j.A (Seventeen.baseAt j.A e.y m) u ∧ j.contact (Seventeen.baseAt j.A e.y k) dir u ∧
      n < depthAt j.A (Seventeen.baseAt j.A e.y m) u dir ∧
      (j.dieLeft (Seventeen.baseAt j.A e.y m) u = 1 → n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) u dir) := by
  have hi' := hi.trans Td
  have low : v+45560*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (le_self_add.trans gd)
  have test₀ := q.early_tests on (hi'.trans (dusk_room j v))
  have test₁ := q.early_tests on' (hi'.trans (dusk_room j v))
  have warm : j.A.M.P.upper ≤ s := by
    refine le_trans ?_ (le_add_self.trans lo)
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have act : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,s⟩).kind.live := by
    change (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind.live
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind = .member from live]
    trivial
  obtain ⟨u,us,su,made,far,sib,inner⟩ := Seventeen.watched j.ground (actualStrict j).watch
    (Support.inspect test₀ (low.trans (le_self_add.trans lo)) le_rfl) act warm deep
  have gu : g ≤ u := le_of_add_le_add_right (lo.trans su.le)
  have here : member j.A (Seventeen.baseAt j.A e.y k) u := by
    by_contra no
    rcases (j.protocol f).table.switch _ _ (Gap15.Table.vertical made sib.1 act) with b₁|b₁
    · exact no (b₁.1.trans live)
    exact (q.old_young f init big on hi' u (low.trans gu) us.le no sib.1).ne (Fifteen.finish_survives b₁ act).1
  have there : member j.A (Seventeen.baseAt j.A e.y m) u := by
    have back : near j.A (Seventeen.baseAt j.A e.y m) (!dir) = Seventeen.baseAt j.A e.y k := by
      rw [←eq,opposite_pitch]
    have claim := actual_peer (j:= !dir) test₁ j.ground (j.protocol f).table (low.trans gu) us.le
      (q.old_young f init big on' hi')
    rw [back,Bool.not_not] at claim
    rw [eq] at sib
    exact claim here inner sib
  refine ⟨u,us,su,act,here,there,sib,by rwa [eq] at far,fun spent => ?_⟩
  exact deep.trans_le (lends (Support.inspect test₀ (low.trans (le_self_add.trans lo)) le_rfl) made act
    (lt_of_le_of_lt (Nat.le_add_left 1 n) deep) (by rwa [eq]))
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
