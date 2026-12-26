module

public import Mine.FollowCut
public import Mine.EndStub
public import Mine.NearEndArm
public import Mine.ShorePulse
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

/-! `ArmCatch` (`Mine/FollowCut.lean`) is not weaker than `EndFollow`: `EndFollow` gives it back, with no other
hypothesis. So `NearBrinkPulse` is equivalent to the same statement with `ArmCatch` in place of `EndFollow`
(`NearBrinkCatch`), and nothing weaker than `ArmCatch` at this place can give `NearBrinkPulse`.

`ArmCatch` only speaks about an extension cell of our own colony (`end_arm`): the outer cell is live, neither a member
nor a germ, it is a growth or channel cell pointing away from the row, its address is -1 or Q, and if it is a growth cell
the end member has its growing flag on that side. `ArmLag` is `ArmCatch` asked only of such cells while the end cell is
a member; with `EndHome` it gives `ArmCatch`.

By hand only (nothing below proves or refutes `ArmCatch`): on a call where it may not step, a cell holds its march
countdown at 65 (`Seventeen.pause`), so it steps 65 calls after its last neighbour allows it, and the outer of two linked
cells steps only after the inner one. A lag of the arm cell behind the end cell is therefore handed outward along the
arm, one cell and one tick back per 65 calls, and each cell passed can add 65*(high-low) to it. A full arm (Q growth
cells, which stands until the cut) with K = 682*high/(65*(high-low)) cells waiting on their outer neighbours makes the
end cell wait more than 750 dwells in one of the last 21 ticks with the arm cell one tick behind, with no fault at all.
At level 0 (high = low) this cannot happen. Not checked: that a recovery window allows such an arm linked to the struck
end, and that the waiting state of K cells is reached within the period (it takes about 3*low/(133*(high-low)) ticks
per cell from the state in which every cell follows its inner neighbour). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.NearTurn
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Control
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {x y : Cell s} {c : Bool}

/-- What an end member is linked to beyond its end, within its own work period: an extension cell of its own colony
pointing outwards, at address -1 or Q; and a growth cell only if the member's growing flag is set on that side. -/
theorem end_arm (ly : Twelve.legal y.toHead) (mx : x.kind = .member)
    (place : x.addr.val = ((if c then 0 else s.Q-1 : ℕ) : ℤ)) (h : siblings x y (!c)) (w : sameWork x y (!c)) :
    y.kind.live ∧ y.kind ≠ .member ∧ y.kind ≠ .germ ∧ y.kind.extension (!c) ∧
      y.addr.val = (if c then -1 else (s.Q:ℤ)) ∧ (y.kind = .growth (!c) → x.growing (!c) = true) := by
  have size := (stages s).1
  have live := h.2.1
  have next := w.2.1
  have addr : y.addr.val = (if c then -1 else (s.Q:ℤ)) := by
    cases c
    · simp only [Bool.false_eq_true,ite_false,Bool.not_false,sign,ite_true] at place next ⊢
      omega
    simp only [ite_true,Bool.not_true,sign,Bool.false_eq_true,ite_false] at place next ⊢
    omega
  have nm : y.kind ≠ .member := by
    intro ky
    have inner : innerAddr s y.addr.val := by simpa [Twelve.legal,ky] using ly
    unfold innerAddr at inner
    cases c
    · simp only [Bool.false_eq_true,ite_false] at addr
      omega
    simp only [ite_true] at addr
    omega
  have ng : y.kind ≠ .germ := fun ky => by
    have := w.2.2.1.mpr ky
    rw [mx] at this
    cases this
  refine ⟨live,nm,ng,?_,addr,fun ky => (w.2.2.2.1.1 mx ky).1⟩
  unfold Twelve.legal at ly
  cases ky : y.kind with
  | vac => exact (live.1 ky).elim
  | latent => exact (live.2 ky).elim
  | germ => exact (ng ky).elim
  | member => exact (nm ky).elim
  | channel i =>
    rw [ky] at ly
    have side := ly.2.1
    unfold arm at side
    cases c <;> cases i <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true] at addr side ⊢
    · omega
    · exact .inl rfl
    · exact .inl rfl
    · omega
  | growth i =>
    rw [ky] at ly
    have side := ly.2
    unfold arm at side
    cases c <;> cases i <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true] at addr side ⊢
    · omega
    · exact .inr rfl
    · exact .inr rfl
    · omega

end
end Gacs.Paper.Frontier.Stage.NearTurn

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 NearTurn
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {o : ℤ} {a b : Time} {r : Rims j.s}

/-- `EndFollow` gives `ArmCatch` back: an arm cell one tick behind is neither at the same tick nor at age 0 under a
cell at the last tick. -/
theorem arm_catch_of_follow (h : j.EndFollow o r a b) : j.ArmCatch o r a b := by
  intro c tip s t as st tb late flat link _ behind
  obtain ⟨_,c₁,c₂,c₃,c₄,c₅⟩ := stages j.s
  rcases h c tip s t as st tb late flat link with same|⟨_,last,zero,_⟩
  · have e := congrArg (fun a => a.on) same
    omega
  omega

/-- With the end cell on its own address the two statements are the same. -/
theorem end_follow_iff (turn : Shift.back = 0 ∨ Shift.late j.s) (seat' : j.EndSeat o r a b) : j.EndFollow o r a b ↔ j.ArmCatch o r a b :=
  ⟨arm_catch_of_follow,end_follow_cut turn seat'⟩

/-- The end cell the opening reaches is a member on its own address. -/
def EndHome (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ c : Bool, (if c then r.L = 0 else r.R = j.s.Q) → ∀ t ∈ Set.Icc a b,
    (lip j o c t 0).kind = .member ∧ (lip j o c t 0).addr.val = (NearTurn.seat j c 0 : ℤ)

/-- `ArmCatch` asked only where it says something: the end cell is a member, the outer cell is an extension cell of our
colony pointing outwards at address -1 or Q, neither member nor germ, below the last tick, and a growth cell only under a
set growing flag. -/
def ArmLag (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ c : Bool, (if c then r.L = 0 else r.R = j.s.Q) → ∀ s t, a ≤ s → s+750*j.s.high ≤ t → t ≤ b →
    j.s.U ≤ (lip j o c t 0).age.on+21 →
    (∀ u ∈ Set.Icc s t, (lip j o c u 0).age = (lip j o c t 0).age) →
    siblings (lip j o c t 0) (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩) (!c) →
    sameWork (lip j o c t 0) (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩) (!c) →
    (lip j o c t 0).kind = .member →
    (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).kind.extension (!c) →
    (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).addr.val = (if c then -1 else (j.s.Q:ℤ)) →
    ((atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).kind = .growth (!c) →
      (lip j o c t 0).growing (!c) = true) →
    (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).age.on+1 < j.s.U →
    (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).age.on+1 ≠ (lip j o c t 0).age.on

theorem arm_lag_of_catch (h : j.ArmCatch o r a b) : j.ArmLag o r a b :=
  fun c tip s t as st tb late flat link work _ _ _ _ _ => h c tip s t as st tb late flat link work

theorem arm_catch_of_lag (home : j.EndHome o r a b) (h : j.ArmLag o r a b) : j.ArmCatch o r a b := by
  intro c tip s t as st tb late flat link work behind
  have date : t ∈ Set.Icc a b := ⟨as.trans (le_self_add.trans st),tb⟩
  obtain ⟨mem,seat'⟩ := home c tip t date
  have place : (lip j o c t 0).addr.val = ((if c then 0 else j.s.Q-1 : ℕ) : ℤ) :=
    seat'.trans (congrArg (fun n : ℕ => (n:ℤ)) (seat_zero j c))
  have ly : Twelve.legal (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).toHead := Control.legal_actor _
  obtain ⟨_,_,_,ext,addr,grow⟩ := end_arm ly mem place link work
  exact h c tip s t as st tb late flat link work mem ext addr grow
    (by rw [behind]; exact on_lt (lip j o c t 0).age) behind

theorem EndHome.seat (home : j.EndHome o r a b) : j.EndSeat o r a b :=
  fun c tip t date => (home c tip t date).2

/-- `EndFollow` from the question about a real arm cell. -/
theorem end_follow_of_lag (turn : Shift.back = 0 ∨ Shift.late j.s) (home : j.EndHome o r a b) (h : j.ArmLag o r a b) : j.EndFollow o r a b :=
  end_follow_cut turn home.seat (arm_catch_of_lag home h)

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {u : Time}

/-- `EndHome` is no input: a held slot places every pitch of the row. -/
theorem NearHeld.end_home (g : e.NearHeld r a u) : j.EndHome e.y r (purged j.A u) (j.warmEnd u r) := by
  intro c _ t date
  have size := (stages j.s).1
  exact g.placed date (seat_lt (j:=j) (c:=c) (n:=0) (by omega))
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b u w : Time} {k n : ℕ}

/-- The right-hand counterpart of `Fixed.arm_left`: a cell beyond the right end that our end member is linked to is
neither a member nor a germ. -/
theorem Fixed.arm_right (h : Fixed j x r a b) (on : 0 < j.s.Q) (date : w ∈ Set.Icc a b)
    (live : member j.A (Seventeen.baseAt j.A x (j.s.Q-1)) w)
    (meet : j.contact (Seventeen.baseAt j.A x (j.s.Q-1)) true w) :
    let z := j.occupant (Gap15.near j.A (Seventeen.baseAt j.A x (j.s.Q-1)) true) w
    z.kind.live ∧ z.kind ≠ .member ∧ z.kind ≠ .germ := by
  intro z₀
  change (j.occupant (Gap15.near j.A (Seventeen.baseAt j.A x (j.s.Q-1)) true) w).kind.live ∧ _ ∧ _
  simp only [z₀]
  have addr := h.stay.aligned (j.s.Q-1) (Nat.sub_lt on Nat.one_pos) w date.1 date.2 live
  have me : (j.occupant (Seventeen.baseAt j.A x (j.s.Q-1)) w).kind = .member := live
  have at₁ : (j.occupant (Seventeen.baseAt j.A x (j.s.Q-1)) w).addr.val = ((j.s.Q-1 : ℕ) : ℤ) := addr
  generalize ez : j.occupant (Gap15.near j.A (Seventeen.baseAt j.A x (j.s.Q-1)) true) w = z
  have link : siblings (j.occupant (Seventeen.baseAt j.A x (j.s.Q-1)) w) z true := ez ▸ meet
  have lz : Twelve.legal z.toHead := by rw [←ez]; exact Control.legal_actor _
  obtain ⟨-,alive,way,-,-⟩ := link
  have small : 0 ≤ place z ∧ place z < (j.s.Q:ℤ) := place_bounds z
  rcases way with same|split
  · have step := same.2.1
    rw [at₁] at step
    refine ⟨alive,fun kz => ?_,fun kz => absurd (same.2.2.1.mpr kz) (by rw [me]; simp)⟩
    have top : z.addr.val < (j.s.Q:ℤ) := (member_place lz kz).2.1
    simp only [sign,ite_true] at step
    omega
  have step := split.address
  have last : index (j.occupant (Seventeen.baseAt j.A x (j.s.Q-1)) w).toHead = ((j.s.Q-1 : ℕ) : ℤ) := by
    unfold index
    rw [at₁]
    show ((j.s.Q-1 : ℕ) : ℤ) % (j.s.Q:ℤ) = _
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [last] at step
  change place z = ((j.s.Q-1 : ℕ) : ℤ)+sign true at step
  simp only [sign,ite_true] at step
  omega
end
end Gacs.Paper.Frontier.Stage.Support

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- `NearBrinkPulse` with `ArmCatch` in place of `EndFollow`. -/
def NearBrinkCatch : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        j.ArmCatch e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

/-- The same with `ArmLag`: the question only about a real arm cell under a member. -/
def NearBrinkLag : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        j.ArmLag e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

theorem near_catch_of_pulse (h : NearBrinkPulse) : NearBrinkCatch := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',shape,n,idx,still,pulse,lost,bare⟩ := h g j init e req rem tip dark near
  exact ⟨r',shape,n,idx,still,pulse,lost,arm_catch_of_follow bare⟩

theorem near_lag_of_catch (h : NearBrinkCatch) : NearBrinkLag := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',shape,n,idx,still,pulse,lost,arm⟩ := h g j init e req rem tip dark near
  exact ⟨r',shape,n,idx,still,pulse,lost,arm_lag_of_catch arm⟩

/-- `NearBrinkPulse` from the question about a real arm cell: the other clauses hold the slot, and a held slot places
the end member. -/
theorem near_pulse_of_lag
    (turn : ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), Shift.back = 0 ∨ Shift.late j.s)
    (h : NearBrinkLag) : NearBrinkPulse := by
  intro g j init e req i v a b r rem tip dark near
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  obtain ⟨r',shape,n,idx,still,pulse,lost,arm⟩ := h g j init e req rem tip dark near
  have some' : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact shape.clear m on (by omega) hit
  have start : v+35632*j.s.high ≤ Stage.RecoveryWindow.slot j v n+3700*j.s.high := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    refine add_le_add_right (le_trans ?_ le_self_add) _
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have start' : v+5654*j.s.high ≤ Stage.RecoveryWindow.slot j v n+3700*j.s.high :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have stop : Stage.RecoveryWindow.slot j v (n+1)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have rest : j.EndFollow e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r') → _ :=
    fun bare => (⟨r',shape,n,idx,still,pulse,lost,bare⟩ : ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
      e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
      ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
      j.EndFollow e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r'))
  apply rest
  have heart := q.heart_of_pulse paid init large rem.hitSite shape.short shape.clear
    (by
      unfold Stage.RecoveryWindow.slot
      rw [add_assoc,add_assoc]
      exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _)
    stop still.outside pulse
  have close := q.near_of_heart paid init large rem.hitSite shape.short shape.clear
    (by
      unfold Stage.RecoveryWindow.slot
      rw [add_assoc,add_assoc]
      exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _)
    stop still.outside heart
  have clear := q.near_end_clear_side paid init large shape.short some' shape.clear start stop still.outside close
  have clean := q.near_swept paid shape.short shape.clear start' stop still.outside clear
  have held := still.verge_slot_late q paid init large shape idx clean lost
  exact end_follow_of_lag (turn g j) held.end_home arm

/-- So the three statements are one. -/
theorem near_pulse_iff_catch
    (turn : ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), Shift.back = 0 ∨ Shift.late j.s) : NearBrinkPulse ↔ NearBrinkCatch :=
  ⟨near_catch_of_pulse,fun h => near_pulse_of_lag turn (near_lag_of_catch h)⟩

theorem near_pulse_iff_lag
    (turn : ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), Shift.back = 0 ∨ Shift.late j.s) : NearBrinkPulse ↔ NearBrinkLag :=
  ⟨fun h => near_lag_of_catch (near_catch_of_pulse h),near_pulse_of_lag turn⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.Stage.NearTurn.end_arm
#print axioms Gacs.Paper.Frontier.Stage.arm_catch_of_follow
#print axioms Gacs.Paper.Frontier.Stage.end_follow_iff
#print axioms Gacs.Paper.Frontier.Stage.arm_catch_of_lag
#print axioms Gacs.Paper.Frontier.Stage.end_follow_of_lag
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.arm_right
#print axioms Gacs.Paper.Frontier.GTargets.near_pulse_of_lag
#print axioms Gacs.Paper.Frontier.GTargets.near_pulse_iff_catch
#print axioms Gacs.Paper.Frontier.GTargets.near_pulse_iff_lag
