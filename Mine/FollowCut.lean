module

public import Mine.NearEndBare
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

/-! `EndFollow` from one question about the arm. A link from the end cell in the last 21 ticks to the pitch outside it
is to a cell at the same tick, to an arm cell one tick behind, or, at the left end and the last tick, to the next colony's
end member at age 0. `EndFollow` admits the first and the third; `ArmCatch` excludes the second. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.NearTurn
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Control
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {x y : Cell s} {c : Bool}

/-- Consecutive stored ages are consecutive readings, unless the later one reads zero. -/
theorem reading_step {a b : Age s} (e : a.val = b.val+1) (pos : 0 < a.on) : a.on = b.on+1 := by
  have big := Fifteen.long_age s
  have one : 1 % s.U = 1 := Nat.mod_eq_of_lt (by omega)
  rw [on_mod] at pos ⊢
  rw [on_mod]
  have eq : a.val+Shift.back = b.val+Shift.back+1 := by omega
  have lt := Nat.mod_lt (b.val+Shift.back) (show 0 < s.U by omega)
  rw [eq,Nat.add_mod,one] at pos ⊢
  by_cases t : (b.val+Shift.back) % s.U+1 < s.U
  · exact Nat.mod_eq_of_lt t
  rw [show (b.val+Shift.back) % s.U+1 = s.U by omega,Nat.mod_self] at pos
  exact absurd pos (lt_irrefl _)

/-- The last age is read well below the end in a late window. -/
theorem last_reading (l : Shift.late s) {a : Age s} (e : a.val = s.U-1) : a.on+s.process+2 = s.U := by
  have big := Fifteen.long_age s
  have room := decision_room s
  have size := (stages s).1
  have l' : Shift.back = s.U-1-s.process := l
  rw [on_mod,e,l',show s.U-1+(s.U-1-s.process) = s.U-2-s.process+s.U by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The three links an end cell in the last 21 ticks can have to the pitch outside it. -/
theorem end_link (turn : Shift.back = 0 ∨ Shift.late s) (h : siblings x y (!c))
    (place : x.addr.val = ((if c then 0 else s.Q-1 : ℕ) : ℤ)) (late : s.U ≤ x.age.on+21) :
    y.age = x.age ∨ (sameWork x y (!c) ∧ y.age.on+1 = x.age.on) ∨
      (c = true ∧ x.age.on = s.U-1 ∧ y.age.on = 0 ∧ Thirteen.ahead y x) := by
  have size := (stages s).1
  have wide : 4*s.Q ≤ s.U := le_add_self
  rcases h.2.2.1 with w|w
  · have next := w.2.1
    have far : ¬Thirteen.ahead y x := by
      intro bad
      change |y.addr.val-(s.Q:ℤ)/2| < |x.addr.val-(s.Q:ℤ)/2| at bad
      cases c
      · simp only [Bool.false_eq_true,ite_false,Bool.not_false,sign,ite_true] at place next
        rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)] at bad
        omega
      simp only [ite_true,Bool.not_true,sign,Bool.false_eq_true,ite_false] at place next
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)] at bad
      omega
    rcases w.1 with ⟨_,l⟩|⟨g,_⟩
    · unfold Thirteen.layer at l
      by_cases e : y.age.val = x.age.val
      · exact .inl (Fin.ext e)
      exact .inr (.inl ⟨w,(reading_step (show x.age.val = y.age.val+1 by omega) (by omega)).symm⟩)
    exact (far g).elim
  rcases w.crossing with ⟨_,a,_⟩|⟨g,a,b⟩
  · rcases turn with still|l
    · have := on_still still x.age
      omega
    have e : x.age.on = s.U-1-s.process := by
      have l' : Shift.back = s.U-1-s.process := l
      rw [on_mod,a,l',Nat.zero_add,Nat.mod_eq_of_lt (by have := Fifteen.long_age s; omega)]
    have := decision_room s
    omega
  cases c
  · have addr := w.address
    have lt := (Twelve.located 0 y.toHead).1
    unfold Twelve.innerAddr at lt
    simp only [Bool.false_eq_true,ite_false] at place
    simp only [Bool.not_false,sign,ite_true] at addr
    have ix : Twelve.index x.toHead = (s.Q:ℤ)-1 := by
      rw [Twelve.index,place,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [ix] at addr
    omega
  rcases turn with still|l
  · exact .inr (.inr ⟨rfl,(on_still still _).trans b,(on_still still _).trans a,g⟩)
  have := last_reading l b
  have := decision_room s
  omega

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

/-- The end cell the opening reaches carries its own address. -/
def EndSeat (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ c : Bool, (if c then r.L = 0 else r.R = j.s.Q) → ∀ t ∈ Set.Icc a b,
    (lip j o c t 0).addr.val = (NearTurn.seat j c 0 : ℤ)

/-- What is left: an arm cell of our own work period on the end cell is not a tick behind it once the end cell has
waited 750 dwells at one tick. -/
def ArmCatch (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ c : Bool, (if c then r.L = 0 else r.R = j.s.Q) → ∀ s t, a ≤ s → s+750*j.s.high ≤ t → t ≤ b →
    j.s.U ≤ (lip j o c t 0).age.on+21 →
    (∀ u ∈ Set.Icc s t, (lip j o c u 0).age = (lip j o c t 0).age) →
    siblings (lip j o c t 0) (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩) (!c) →
    sameWork (lip j o c t 0) (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩) (!c) →
    (atCell j.A ⟨Gap15.near j.A (seatAt j o c 0) (!c),t⟩).age.on+1 ≠ (lip j o c t 0).age.on

theorem end_follow_cut (turn : Shift.back = 0 ∨ Shift.late j.s) (seat' : j.EndSeat o r a b) (arm : j.ArmCatch o r a b) : j.EndFollow o r a b := by
  intro c tip s t as st tb late flat link
  have date : t ∈ Set.Icc a b := ⟨as.trans (le_self_add.trans st),tb⟩
  have place : (lip j o c t 0).addr.val = ((if c then 0 else j.s.Q-1 : ℕ) : ℤ) :=
    (seat' c tip t date).trans (congrArg (fun n : ℕ => (n:ℤ)) (seat_zero j c))
  rcases end_link turn link place late with same|⟨work,behind⟩|cut
  · exact .inl same
  · exact (arm c tip s t as st tb late flat link work behind).elim
  exact .inr cut

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {u : Time}

/-- `EndSeat` is no input: a held slot places every pitch of the row. -/
theorem NearHeld.end_seat (g : e.NearHeld r a u) : j.EndSeat e.y r (purged j.A u) (j.warmEnd u r) := by
  intro c _ t date
  have size := (stages j.s).1
  exact (g.placed date (seat_lt (j:=j) (c:=c) (n:=0) (by omega))).2
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
