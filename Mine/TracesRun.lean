module

public import Mine.Collapse
public import Mine.Island
public import Gacs.Paper.S17.Relight.SupportUse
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

/-! A stretch in which the set of members does not change. A member open on its left for the whole
stretch is linked to 21 members on its right after 349 dwells: otherwise it belongs to an island of at
most 21 pitches, which dies. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b c t u w : Time} {k m n : ℕ}

theorem stepTo_base (k n : ℕ) :
    stepTo j.A (Seventeen.baseAt j.A x k) true n = Seventeen.baseAt j.A x (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [stepTo,forward_site,ih,show k+1+n = k+(n+1) by omega]

/-- A member seen in the stretch is not an end cell, unless it is at an end. -/
theorem Fixed.inner (h : Fixed j x r a b) (dir : Bool) (on : k < j.s.Q) (date : t ∈ Set.Icc a b)
    (live : member j.A (Seventeen.baseAt j.A x k) t) (away : if dir then k+1 < j.s.Q else 0 < k) :
    ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A x k) t)).toHead := by
  have addr := h.stay.aligned k on t date.1 date.2 live
  unfold endCell index
  change ¬((j.A.F (j.A.h (Seventeen.baseAt j.A x k) t)).addr.val % (j.s.Q:ℤ) = _)
  have small : (k:ℤ) % (j.s.Q:ℤ) = k :=
    Int.emod_eq_of_lt (Int.natCast_nonneg k) (by exact_mod_cast on)
  rw [addr,small]
  cases dir
  · change ¬((k:ℤ) = 0)
    have : 0 < k := by simpa using away
    omega
  change ¬((k:ℤ) = (j.s.Q:ℤ)-1)
  have : k+1 < j.s.Q := by simpa using away
  omega

/-- One more link to the right. -/
theorem Fixed.root_step (h : Fixed j x r a b) (f : funded j.s) (left : 0 < k)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) false w)
    (long : a+349*j.A.M.P.upper ≤ b) (small : n ≤ 20) (room : k+n+1 < j.s.Q)
    (last : MemberRun j.A (Seventeen.baseAt j.A x (k+n)) a b) :
    MemberRun j.A (Seventeen.baseAt j.A x (k+n+1)) a b ∧
      ∀ w ∈ Set.Icc (a+349*j.A.M.P.upper) b, j.contact (Seventeen.baseAt j.A x (k+n)) true w := by
  have near' := forward_site j.A x (k+n)
  have total : a+41*j.A.M.P.upper+308*j.A.M.P.upper = a+349*j.A.M.P.upper := by ring
  have aa : a ≤ a+41*j.A.M.P.upper := le_self_add
  have mid : a+41*j.A.M.P.upper ≤ a+349*j.A.M.P.upper := total ▸ le_self_add
  by_cases ever : ∃ w ∈ Set.Icc (a+41*j.A.M.P.upper) (a+349*j.A.M.P.upper),
      j.contact (Seventeen.baseAt j.A x (k+n)) true w
  · obtain ⟨w,hw,meet⟩ := ever
    have date : w ∈ Set.Icc a b := ⟨aa.trans hw.1,hw.2.trans long⟩
    have peer := h.peer (dir:=true) f room date near' (last.live w date)
      (h.inner true (by omega) date (last.live w date) (by simpa using room)) meet
    refine ⟨peer,fun z hz => ?_⟩
    have az : a ≤ z := le_self_add.trans hz.1
    refine Lasting.permanent f (last.until az hz.2) ?_ hw.1 (hw.2.trans hz.1) meet
    rw [near']
    exact peer.until az hz.2
  push Not at ever
  exfalso
  have whole (z) (hz : z ∈ Set.Icc (a+41*j.A.M.P.upper) (a+349*j.A.M.P.upper)) : z ∈ Set.Icc a b :=
    ⟨aa.trans hz.1,hz.2.trans long⟩
  have dead := island_recent (A:=j.A) (x:=Seventeen.baseAt j.A x k) (j:=true) (n:=n)
    (a:=a+41*j.A.M.P.upper) (t:=a+349*j.A.M.P.upper) (actualPurge j) j.ground (actualStrict j).watch
    (by unfold delta; omega)
    (run.during (aa.trans le_self_add) (by
      rw [add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) long).run
    (fun m hm z lo hi => by
      rw [stepTo_base]
      exact inspect (h.safe (k+m) (by omega)) (aa.trans (le_self_add.trans lo)) (hi.trans long))
    (fun z lo hi => by
      rw [stepTo_base]
      exact ever z ⟨lo,hi⟩)
    (fun z lo hi => gap z (whole z ⟨lo,hi⟩))
    (fun z lo hi => h.inner false (by omega) (whole z ⟨lo,hi⟩)
      (run.live z (whole z ⟨lo,hi⟩)) (by simpa using left))
    (fun z lo hi => run.live z (whole z ⟨lo,hi⟩))
  rw [total] at dead
  exact lt_irrefl _ dead

/-- A member open on its left has 21 living linked members to its right. -/
theorem Fixed.rooted (h : Fixed j x r a b) (f : funded j.s) (left : 0 < k)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) false w)
    (long : a+349*j.A.M.P.upper ≤ b) (room : k+21 < j.s.Q) (small : n ≤ 20) :
    MemberRun j.A (Seventeen.baseAt j.A x (k+n+1)) a b ∧
      ∀ w ∈ Set.Icc (a+349*j.A.M.P.upper) b, j.contact (Seventeen.baseAt j.A x (k+n)) true w := by
  induction n with
  | zero => exact h.root_step f left run gap long small (by omega) run
  | succ n ih => exact h.root_step f left run gap long small (by omega) (ih (by omega)).1

/-- Nothing links to a pitch that is not a member. -/
theorem Fixed.bare (h : Fixed j x r a b) (f : funded j.s) (on : n+1 < j.s.Q)
    (date : t ∈ Set.Icc a b) (missing : ¬member j.A (Seventeen.baseAt j.A x n) t)
    (run : MemberRun j.A (Seventeen.baseAt j.A x (n+1)) a b) :
    ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x (n+1)) false w := by
  intro w hw meet
  exact missing ((h.peer (dir:=false) f (by omega) hw (prior_site j.A x n) (run.live w hw)
    (h.inner false on hw (run.live w hw) (by simp)) meet).live t date)

/-- A member at most two pitches right of a missing one, seen open on its left once late in the
stretch, is open on its left throughout. -/
theorem Fixed.open_side (h : Fixed j x r a b) (f : funded j.s) (nm : n < m) (mn : m ≤ n+2)
    (room : m+21 < j.s.Q) (date : t ∈ Set.Icc a b)
    (missing : ¬member j.A (Seventeen.baseAt j.A x n) t)
    (run : MemberRun j.A (Seventeen.baseAt j.A x m) a b)
    (late : u ∈ Set.Icc (a+349*j.A.M.P.upper) b)
    (shut : ¬j.contact (Seventeen.baseAt j.A x m) false u) :
    ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x m) false w := by
  obtain rfl|rfl : m = n+1 ∨ m = n+2 := by omega
  · exact h.bare f (by omega) date missing run
  intro w hw meet
  have peer := h.peer (dir:=false) f (by omega) hw (prior_site j.A x (n+1)) (run.live w hw)
    (h.inner false (by omega) hw (run.live w hw) (by simp)) meet
  have link := (h.rooted f (k:=n+1) (n:=0) (by omega) peer (h.bare f (by omega) date missing peer)
    (late.1.trans late.2) (by omega) (by omega)).2 u late
  have back := opposite_contact.mpr link
  rw [Nat.add_zero,forward_site] at back
  exact shut back
end
end Gacs.Paper.Frontier.Stage.Support
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.open_side
