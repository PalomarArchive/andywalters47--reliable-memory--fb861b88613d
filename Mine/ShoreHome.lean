module

public import Mine.FrameHome
public import Mine.LipMeet
public import Mine.LipRung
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

/-! A paid mark never enters a row through its end cell. The end cell has no matched neighbour outside, and a
sibling of a member across the end is an arm, which holds no paid mark. So on a linked line that runs to the end
cell no paid mark points outward, at any distance from the end. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d}

/-- A member next to a member beyond the end of its colony is no sibling of it. -/
theorem end_apart {x y : Cell j.s} {c : Bool} (m : x.kind = .member) (tip : endCell c x.toHead)
    (lx : Twelve.legal x.toHead) (ly : Twelve.legal y.toHead) (k : siblings x y c) : y.kind ≠ .member := by
  intro n
  have ix := (inner_iff 0 _).mp ((placed 0 _ lx).1 m)
  have iy := (inner_iff 0 _).mp ((placed 0 _ ly).1 n)
  have ex : index x.toHead = x.addr.val := Int.emod_eq_of_lt ix.1 ix.2
  unfold endCell at tip
  rw [ex] at tip
  unfold innerAddr at iy
  rcases k.2.2.1 with same|split₀
  · rw [same.2.1,tip] at iy
    cases c <;> simp [endAddr,sign] at iy
  have ey : index y.toHead = y.addr.val := Int.emod_eq_of_lt iy.1 iy.2
  rw [←ey,split₀.address,ex,tip] at iy
  cases c <;> simp [endAddr,sign] at iy

/-- A paid mark of an end cell never points out of the row. -/
theorem end_unpaid {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} {dir : Bool}
    (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member)
    (tip : endCell dir (Control.cells i).center.toHead)
    (lx : Twelve.legal (Control.cells i).center.toHead)
    (ly : i.adjacent dir = true → Twelve.legal ((Control.cells i).side dir).toHead)
    (pay : 0 < z.syncWait.val) (pt : points z.repair.frozen dir) : False := by
  have m := Control.meter_write step now
  replace m : z.syncWait = Control.syncClock i := (ite_eq_left now).symm.trans m
  have ok : Control.Gate.eligible i (Control.slots i) := by
    by_contra no
    rw [m,Control.syncClock,Control.Gate.clock,Control.Gate.charge,ite_eq_right (by simpa using no)] at pay
    exact absurd pay (by decide)
  obtain ⟨_,same,_,v,aim,why⟩ := ok
  have pin : z.repair.frozen = (Control.cells i).center.frozen :=
    ((step.freeze here (by rw [now]; trivial)).trans (by rw [←Control.pinWrite_eq]; rfl)).trans same.symm
  rw [pin] at pt
  have e : v = dir := by
    unfold points at pt aim
    cases v <;> cases dir <;> simp at pt aim ⊢ <;> omega
  subst e
  rcases why with ⟨_,_,_,_,fit,_⟩|⟨got,_,_,more⟩
  · have next := fit.next
    have hi := fit.that.2
    have ix := fit.this.2
    unfold endCell index at tip
    rw [Int.emod_eq_of_lt ix.1 ix.2] at tip
    rw [next,tip] at hi
    cases v <;> simp [endAddr,sign] at hi
  change 0 < (Control.meter (i.side v).2).val at more
  have away := end_apart (j:=j) here tip lx (ly got.1.1) got.1.2
  have eq : Control.meter (i.side v).2 = 0 := ite_eq_right away
  rw [eq] at more
  exact absurd more (by decide)

/-- `paid_home` on a line that runs to the end cell, of any length. -/
theorem paid_shore {c : ℕ → ℤ} {N : ℕ} {a X T : Time} {dir : Bool}
    (next : ∀ n, n < N → Gap15.near j.A (c n) dir = c (n+1)) (warm : a+2*j.s.high ≤ X)
    (run : ∀ n, n ≤ N → MemberRun j.A (c n) a T)
    (link : ∀ n, n < N → ∀ t ∈ Set.Icc a T,
      siblings (atCell j.A ⟨c n,t⟩) (atCell j.A ⟨c (n+1),t⟩) dir)
    (tip : ∀ t ∈ Set.Icc a T, endCell dir (atCell j.A ⟨c N,t⟩).toHead)
    (cold : ∀ n, n ≤ N → ∀ t ∈ Set.Icc a X, t ≤ T → (atCell j.A ⟨c n,t⟩).frozen.val = 0) :
    ∀ m n, n+m = N → ∀ t ∈ Set.Icc a T, 0 < (j.data (c n) t).syncWait.val →
      points (atCell j.A ⟨c n,t⟩).frozen dir → False := by
  intro m
  induction m with
  | zero =>
    intro n hn t ht pay pt
    obtain rfl : n = N := by omega
    have late : a+2*j.s.high ≤ t := by
      by_contra! early
      have := cold n le_rfl t ⟨ht.1,early.le.trans warm⟩ ht.2
      unfold points at pt
      split_ifs at pt <;> omega
    obtain ⟨u,au,ut,_,call⟩ := ((run n le_rfl).until ht.1 ht.2).latest late
    have hu : u ∈ Set.Icc a T := ⟨au,ut.le.trans ht.2⟩
    have step := j.physical (atTime j.h u) (c n) _ call
    refine end_unpaid (j:=j) step ((run n le_rfl).live u hu) ((run n le_rfl).live t ht) (tip u hu)
      (legal_spot j (c n) u) (fun adj => ?_) pay pt
    have site := side_at (j:=j) (x:=c n) (u:=u) (r:=dir) adj
    have e : (Control.cells (j.inputAt (c n) u)).side dir = spot j (Gap15.near j.A (c n) dir) u :=
      congrArg (fun q => q.2.repair.toCell) site
    change Twelve.legal ((Control.cells (j.inputAt (c n) u)).side dir).toHead
    rw [e]
    exact legal_spot j _ u
  | succ m ih =>
    intro n hn t ht pay pt
    have late : a+2*j.s.high ≤ t := by
      by_contra! early
      have := cold n (by omega) t ⟨ht.1,early.le.trans warm⟩ ht.2
      unfold points at pt
      split_ifs at pt <;> omega
    obtain ⟨u,au,ut,_,call⟩ := ((run n (by omega)).until ht.1 ht.2).latest late
    have hu : u ∈ Set.Icc a T := ⟨au,ut.le.trans ht.2⟩
    have step := j.physical (atTime j.h u) (c n) _ call
    have here := (run n (by omega)).live u hu
    have now := (run n (by omega)).live t ht
    have peer := (run (n+1) (by omega)).live u hu
    have look := next n (by omega)
    obtain ⟨adj,side⟩ := j.contact_at (r:=dir) here (by rw [look]; exact peer) ((run n (by omega)).tests u hu)
    rw [look] at side
    have sib := link n (by omega) u hu
    have sib' : siblings (Control.cells (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B
        (atTime j.h u) (c n))))).center ((Control.cells (j.take (ports j.M.L (Ten.neighborhood j.M.L
          j.M.B (atTime j.h u) (c n))))).side dir) dir := by
      have e := congrArg (fun q => q.2.repair.toCell) side
      have sib₂ := sib
      change _ = atCell j.A ⟨c (n+1),u⟩ at e
      rw [←e] at sib₂
      exact sib₂
    obtain ⟨aim,_,paid⟩ := Control.paid_from step here now sib' pay pt
    have e := congrArg (fun q => q.2) side
    change ((j.take _).side dir).2 = j.data (c (n+1)) u at e
    have e₀ : (Control.cells (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B
        (atTime j.h u) (c n))))).side dir = (j.data (c (n+1)) u).repair.toCell :=
      congrArg (fun q => q.repair.toCell) e
    replace paid : 0 < (j.data (c (n+1)) u).syncWait.val := by
      have e₁ := congrArg (fun q => q.syncWait.val) e
      exact lt_of_lt_of_eq paid e₁
    rw [e₀] at aim
    exact ih (n+1) (by omega) u hu paid aim
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.paid_shore
