module

public import Gacs.Paper.S17.Relight.InitialGrant

/-! §17.2. On a grant contact, Decaying can be acquired on an
earlier hidden call. Charge the full preceding dwell, and use the
true first attempted exposure to exclude a hidden higher sibling. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

variable {p : Design} {η : ℝ} {j : Stage p η} {x y : ℤ} {k i n : ℕ}
  {a b u t v : Time} {dir : Bool}

theorem firstHalf {s : Level} {n : ℕ} (age : 2*n < s.U) :
    n ≤ s.U-2*s.Q := by unfold Level.U at *; omega

/-- A marked first-half member must have seen a non-exposure
after the grant, including the first read before the opening clock. -/
theorem reserveAt.unmarked (reserve : reserveAt j y a)
    (r : MemberRun j.A y a t) (short : t ≤ a+100000*j.s.high)
    (price : a+j.s.high ≤ t)
    (young : ∀ z ∈ Set.Icc a t, 2*(j.A.F (j.h y z)).age.val < j.s.U)
    (seen : ∀ z ∈ Set.Icc a t, anyExposed (Control.read (j.readControl y z))) :
    j.flagged y t = false := by
  by_contra! held
  have on : j.flagged y t = true := Bool.eq_true_of_not_eq_false held
  have late : t ≤ (a+j.s.high)+100000*j.M.P.upper :=
    short.trans (add_le_add_left le_self_add _)
  obtain ⟨w,d,z,read,_,_,_,cause⟩ :=
    j.immediate (r.during le_self_add price le_rfl) late reserve.2.1 reserve.2.2 on
  have pass : z ∈ Set.Icc a t :=
    ⟨(lt_of_add_lt_add_right (d.1.trans read.short)).le,read.before.le.trans d.2⟩
  rcases cause with ⟨_,_,full|⟨_,old⟩⟩|⟨cold,_⟩
  · have cost := (r.until pass.1 pass.2).falls j.clearClock
    exact (cost.trans_lt reserve.1).ne full
  · exact (firstHalf (young z pass)).not_gt old
  exact cold (seen z pass)

/-- Position of either tip. -/
def tipIndex (k : ℕ) (dir : Bool) := if dir then k else k+1

theorem opposite (j : Stage p η) (x : ℤ) (k : ℕ) (dir : Bool) :
    Gap15.near j.A (Nineteen.place j.s x (tipIndex k dir)) dir =
      Nineteen.place j.s x (tipIndex k (!dir)) := by
  cases dir
  · exact (j.pitch_next x k).2
  exact (j.pitch_next x k).1

namespace Band
variable (z : Band j x k a t)
include z

theorem tip (dir : Bool) : tipIndex k dir < j.s.Q := by
  have q := z.right
  unfold tipIndex
  split <;> omega

theorem exposed_tip (f : funded j.s) (h : ¬joint j.A x t k)
    (u : Time) (on : u ∈ Set.Icc a t) (dir : Bool) :
    anyExposed (Control.read
      (j.readControl (Nineteen.place j.s x (tipIndex k dir)) u)) := by
  let m := tipIndex k dir
  let y := Nineteen.place j.s x m
  let c := j.readControl y u
  have own := z.owns m (z.tip dir)
  have peer := (z.owns _ (z.tip (!dir))).live u on
  rw [← opposite] at peer
  obtain ⟨adj,port⟩ := j.contact_at (own.live _ on) peer (own.tests _ on)
  have center : (Control.cells c).center.kind = .member := own.live _ on
  refine ⟨dir,(member_exposed (Control.cells c) dir center).mpr ⟨?_,?_⟩⟩
  · rintro ⟨_,link⟩
    apply h
    apply z.offered.lock f on.1 on.2 le_rfl
    change siblings (j.occupant y u) (c.side dir).2.repair.toCell dir at link
    change c.side dir = j.cell (j.h (Gap15.near j.A y dir) u) at port
    rw [port] at link
    have pp := opposite j x k dir
    change Gap15.near j.A y dir = _ at pp
    rw [pp] at link
    cases dir
    · exact Thirteen.swap _ _ false link
    exact link
  change ¬index (plate j x u m).toHead = endAddr j.s dir
  have ml := z.tip dir
  rw [index,z.pos f on ml,Int.emod_eq_of_lt (by omega) (by exact_mod_cast ml)]
  have l := z.left
  have r := z.right
  cases dir <;> simp [endAddr,tipIndex] <;> omega

/-- Excluding a fatal inherited charge requires no global
monotonicity. At the charging read any previous non-exposure
would already have locked this pair. -/
theorem lip_cold (f : funded j.s) (g : Seed j x k a)
    (h : ¬joint j.A x t k) (late : a+j.s.high ≤ t)
    (rows : ∀ w ∈ Set.Icc a t, frontRow j x (atTime j.h w)) (dir : Bool) :
    j.flagged (Nineteen.place j.s x (tipIndex k dir)) t = false :=
  (g.reserve _ (by cases dir <;> simp [tipIndex])).unmarked
    (z.owns _ (z.tip dir)) z.limit late
    (fun w d => (rows w d _ (z.tip dir)).2) (fun w d => z.exposed_tip f h w d dir)

end Band
end
end Gacs.Paper.Frontier.Stage.Chain
