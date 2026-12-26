module

public import Mine.EndLoss
public import Mine.LinkStatic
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

/-! A stub between the opening and an end of the row does not last: a member with at most 20 pitches behind it and no
link on its other side is purged within 349 dwells, unless the end cell is linked to a cell beyond the end. So late in a
constant stretch a loss near an end is that of a worn member, or the row was held from outside. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b u w : Time} {k n : ℕ}

theorem Fixed.stub_left (h : Fixed j x r a b) (on : k+1 < j.s.Q) (small : k ≤ 20)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) true w)
    (long : a+349*j.A.M.P.upper ≤ b) :
    ∃ w ∈ Set.Icc a b, j.contact (Seventeen.baseAt j.A x 0) false w := by
  by_contra! ever
  have total : a+41*j.A.M.P.upper+308*j.A.M.P.upper = a+349*j.A.M.P.upper := by ring
  have aa : a ≤ a+41*j.A.M.P.upper := le_self_add
  have whole (z) (hz : z ∈ Set.Icc (a+41*j.A.M.P.upper) (a+349*j.A.M.P.upper)) : z ∈ Set.Icc a b :=
    ⟨aa.trans hz.1,hz.2.trans long⟩
  have dead := island_recent (A:=j.A) (x:=Seventeen.baseAt j.A x k) (j:=false) (n:=k)
    (a:=a+41*j.A.M.P.upper) (t:=a+349*j.A.M.P.upper) (actualPurge j) j.ground (actualStrict j).watch
    (by unfold delta; omega)
    (run.during (aa.trans le_self_add) (by
      rw [add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) long).run
    (fun m hm z lo hi => by
      rw [show k = k-m+m by omega,stepTo_back]
      exact inspect (h.safe (k-m) (by omega)) (aa.trans (le_self_add.trans lo)) (hi.trans long))
    (fun z lo hi => by
      have eq : stepTo j.A (Seventeen.baseAt j.A x k) false k = Seventeen.baseAt j.A x 0 := by
        have := stepTo_back (j:=j) (x:=x) (k:=0) (n:=k)
        rwa [Nat.zero_add] at this
      rw [eq]
      exact ever z (whole z ⟨lo,hi⟩))
    (fun z lo hi => gap z (whole z ⟨lo,hi⟩))
    (fun z lo hi => h.inner true (by omega) (whole z ⟨lo,hi⟩)
      (run.live z (whole z ⟨lo,hi⟩)) (by simpa using on))
    (fun z lo hi => run.live z (whole z ⟨lo,hi⟩))
  rw [total] at dead
  exact lt_irrefl _ dead

theorem Fixed.stub_right (h : Fixed j x r a b) (on : k < j.s.Q) (pos : 0 < k) (small : j.s.Q ≤ k+21)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) false w)
    (long : a+349*j.A.M.P.upper ≤ b) :
    ∃ w ∈ Set.Icc a b, j.contact (Seventeen.baseAt j.A x (j.s.Q-1)) true w := by
  by_contra! ever
  have total : a+41*j.A.M.P.upper+308*j.A.M.P.upper = a+349*j.A.M.P.upper := by ring
  have aa : a ≤ a+41*j.A.M.P.upper := le_self_add
  have whole (z) (hz : z ∈ Set.Icc (a+41*j.A.M.P.upper) (a+349*j.A.M.P.upper)) : z ∈ Set.Icc a b :=
    ⟨aa.trans hz.1,hz.2.trans long⟩
  have dead := island_recent (A:=j.A) (x:=Seventeen.baseAt j.A x k) (j:=true) (n:=j.s.Q-1-k)
    (a:=a+41*j.A.M.P.upper) (t:=a+349*j.A.M.P.upper) (actualPurge j) j.ground (actualStrict j).watch
    (by unfold delta; omega)
    (run.during (aa.trans le_self_add) (by
      rw [add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) long).run
    (fun m hm z lo hi => by
      rw [stepTo_base]
      exact inspect (h.safe (k+m) (by omega)) (aa.trans (le_self_add.trans lo)) (hi.trans long))
    (fun z lo hi => by
      rw [stepTo_base,show k+(j.s.Q-1-k) = j.s.Q-1 by omega]
      exact ever z (whole z ⟨lo,hi⟩))
    (fun z lo hi => gap z (whole z ⟨lo,hi⟩))
    (fun z lo hi => h.inner false on (whole z ⟨lo,hi⟩)
      (run.live z (whole z ⟨lo,hi⟩)) (by simpa using pos))
    (fun z lo hi => run.live z (whole z ⟨lo,hi⟩))
  rw [total] at dead
  exact lt_irrefl _ dead

/-- Late in a constant stretch a member of the open row that is not doomed beyond age U-2Q is lost only with its mark
timer nearly run out, or with the end cell on its side of the row linked to the outside at some date of the stretch.
There is no margin between the opening and the ends. -/
theorem Fixed.end_loss (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (early : a+516*j.s.high ≤ u) (eq : u+267*j.s.high = b)
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A x k) b w)
    (lost : ¬member j.A (Seventeen.baseAt j.A x k) w) :
    (j.fields.delay (j.h (Seventeen.baseAt j.A x k) (u+j.s.high))).val < 100000 ∨
      (k ≤ 20 ∧ ∃ w ∈ Set.Icc a b, j.contact (Seventeen.baseAt j.A x 0) false w) ∨
      (j.s.Q ≤ k+21 ∧ ∃ w ∈ Set.Icc a b, j.contact (Seventeen.baseAt j.A x (j.s.Q-1)) true w) := by
  obtain ⟨side,off,open',why⟩ := h.side_loss f on dry early eq live act lost
  rcases why with timer|tip
  · exact .inl timer
  have aa : a ≤ a+41*j.s.high := le_self_add
  have ub : u ≤ b := eq ▸ le_self_add
  have big {s t : Time} (st : s ≤ t) : a+s*j.s.high ≤ a+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have last : a+41*j.s.high ≤ b := (big (by norm_num)).trans (early.trans ub)
  have long : a+41*j.s.high+349*j.s.high ≤ b := by
    rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans (early.trans ub)
  have part := h.cut aa last le_rfl
  have run := (h.run on ⟨h.order,le_rfl⟩ live).during aa last le_rfl
  cases side
  · simp only [Bool.false_eq_true,ite_false] at tip off
    obtain ⟨w,hw,meet⟩ := part.stub_right on off tip run open' long
    exact .inr (.inr ⟨tip,w,⟨aa.trans hw.1,hw.2⟩,meet⟩)
  simp only [ite_true] at tip off
  obtain ⟨w,hw,meet⟩ := part.stub_left off tip run open' long
  exact .inr (.inl ⟨tip,w,⟨aa.trans hw.1,hw.2⟩,meet⟩)

/-- A cell beyond the left end that our end member is linked to is neither a member nor a germ: it belongs to an arm. -/
theorem Fixed.arm_left (h : Fixed j x r a b) (on : 0 < j.s.Q) (date : w ∈ Set.Icc a b)
    (live : member j.A (Seventeen.baseAt j.A x 0) w) (meet : j.contact (Seventeen.baseAt j.A x 0) false w) :
    let z := j.occupant (Gap15.near j.A (Seventeen.baseAt j.A x 0) false) w
    z.kind.live ∧ z.kind ≠ .member ∧ z.kind ≠ .germ := by
  intro z₀
  change (j.occupant (Gap15.near j.A (Seventeen.baseAt j.A x 0) false) w).kind.live ∧ _ ∧ _
  simp only [z₀]
  have addr := h.stay.aligned 0 on w date.1 date.2 live
  have me : (j.occupant (Seventeen.baseAt j.A x 0) w).kind = .member := live
  have at₀ : (j.occupant (Seventeen.baseAt j.A x 0) w).addr.val = 0 := addr.trans Nat.cast_zero
  generalize ez : j.occupant (Gap15.near j.A (Seventeen.baseAt j.A x 0) false) w = z
  have link : siblings (j.occupant (Seventeen.baseAt j.A x 0) w) z false := ez ▸ meet
  have lz : Twelve.legal z.toHead := by rw [←ez]; exact Control.legal_actor _
  obtain ⟨-,alive,way,-,-⟩ := link
  have small := place_bounds z
  rcases way with same|split
  · have step := same.2.1
    rw [at₀] at step
    refine ⟨alive,fun kz => ?_,fun kz => absurd (same.2.2.1.mpr kz) (by rw [me]; simp)⟩
    have := (member_place lz kz).2.2
    simp only [sign,Bool.false_eq_true,ite_false] at step
    omega
  have step := split.address
  have zero : index (j.occupant (Seventeen.baseAt j.A x 0) w).toHead = 0 := by
    unfold index; rw [at₀]; simp
  rw [zero] at step
  change place z = 0+sign false at step
  simp only [sign,Bool.false_eq_true,ite_false] at step
  omega
end
end Gacs.Paper.Frontier.Stage.Support
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.end_loss
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.arm_left
