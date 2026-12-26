module

public import Gacs.Paper.S17Control
public import Gacs.Paper.S17.GateMeter
public import Gacs.Paper.S17.Lead
public import Gacs.Paper.S17.ClockRead
public import Gacs.Paper.Frontier.Count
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

/-! §17.2. Watch-depth through a rear which may be dying. A rear on the last call of its
death countdown is not copied upward, but the stored value is only lowered to the copy.
Two last calls of one member are far apart, so a row of observed rears still conveys
its depth, six upper periods for each link. -/

@[expose] public section

namespace Gacs.Paper.Control
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen
variable {s : Level} {i : Ten.Input (S s)} {z : D s}

/-- A live write from the last call of a death countdown starts a fresh timer. -/
theorem Follows.reloads (f : Follows i z) (y : i.center.2.kind.live) (l : z.kind.live)
    (h : lastCount i.center.2) : z.death = Fourteen.fresh p₁ := by
  have step := (f.survivor y l).1
  rw [timerOut] at step
  split at step
  · exfalso
    have kill : Fourteen.killNow i.center.2.death = true := by
      unfold Fourteen.killNow
      rw [h.1,Bool.true_and]
      exact (Twelve.fires _).mpr h.2
    unfold Fourteen.next at step
    rw [ite_eq_left kill] at step
    cases step
  exact (Option.some.inj step).symm

end Gacs.Paper.Control

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {dir : Bool} {a b t u v w : Time}

/-- The occupant is on the last call of its death countdown. -/
def lastAt (j : Stage p d) (x : ℤ) (t : Time) : Prop := Control.lastCount (j.cell (j.h x t)).2

/-- A member which survives a call read on its last count has a fresh timer. -/
theorem reload_write (made : Gap15.producedAt j.A x u t) (old : member j.A x u)
    (new : member j.A x t) (last : lastAt j x u) :
    (j.cell (j.h x t)).2.death = Fourteen.fresh p₁ := by
  have f : Control.Follows (j.readControl x u) (j.cell (j.A.h x t)).2 :=
    j.physical (atTime j.A.h u) x _ made
  have l : (j.readControl x u).center.2.kind = .member := old
  have m : (j.cell (j.A.h x t)).2.kind = .member := new
  exact f.reloads (by rw [l]; trivial) (by rw [m]; trivial) last

/-- Two last counts of one continuing member, at least two upper periods apart, are more
than six upper periods apart. -/
theorem last_apart (run : MemberRun j.A x a t) (ab : a ≤ b) (gap : b+2*j.M.P.upper ≤ t)
    (one : lastAt j x b) (two : lastAt j x t) : b+6*j.M.P.upper < t := by
  have part := run.during ab (le_self_add.trans gap) le_rfl
  obtain ⟨i,bi,it,_,made⟩ := part.latest gap
  have here (v : Time) (lo : b ≤ v) (hi : v ≤ t) : member j.A x v := part.live v ⟨lo,hi⟩
  have off : ¬lastAt j x i := by
    intro on
    have eq := reload_write made (here i bi it.le) (here t (bi.trans it.le) le_rfl) on
    have dy := two.1
    rw [eq] at dy
    exact Bool.false_ne_true dy
  obtain ⟨w,bw,wi,sw,_,all⟩ := firstExit (x:=x)
    (P:=fun row => Control.lastCount (j.cell row).2)
    j.ground.regular.right j.ground.regular.finite bi one off
  have wt : w ≤ t := wi.trans it.le
  obtain ⟨r,read⟩ := part.read_switch bw wt sw
  have mid : max r b < w := max_lt read.before bw
  have keep := read.held (max r b) (le_max_left _ _) mid
  have lastr : lastAt j x r := by
    have h := all (max r b) (le_max_right _ _) mid
    change Control.lastCount (j.cell (j.A.h x r)).2
    rw [← keep]
    exact h
  have memr : member j.A x r := by
    have h := here (max r b) (le_max_right _ _) (mid.le.trans wt)
    unfold member at h ⊢
    rw [← keep]
    exact h
  have fresh := reload_write read.called memr (here w bw.le wt) lastr
  have tail := part.during bw.le wt le_rfl
  by_contra short
  rw [not_lt] at short
  have near : t ≤ w+((262:ℕ):Time)*j.A.M.P.lower := by
    have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    have bw' := bw.le
    have pos := j.M.P.pos.le
    change t ≤ w+((262:ℕ):Time)*j.M.P.lower
    rify at short bw' ratio pos ⊢
    linarith only [short,bw',ratio,pos]
  have k : Fourteen.left (j.cell (j.h x w)).2.death ≤
      Fourteen.left (j.cell (j.h x t)).2.death + 262 :=
    MemberRun.slips (left := fun v => Fourteen.left (j.cell v).2.death)
      (fun v w q l m => by
        obtain ⟨_,_,a⟩ := j.side q
        exact spends_one a l m) 262 tail near
  rw [fresh,Control.lastCount_left two] at k
  exact absurd k (by decide)

/-- A row of members behind a cell in which each observes the next as its rear, with no
condition on any death announcement. -/
structure SlowBacking (j : Stage p d) (x : ℤ) (dir : Bool) (a t : Time) : Prop where
  support : ∃ line : ℕ → ℤ, line 0 = x ∧ (∀ i, i ≤ delta → MemberRun j.A (line i) a t) ∧
    ∀ i, i < delta → Gap15.near j.A (line i) dir = line (i+1) ∧
      ∀ u, a ≤ u → u ≤ t → observesRear (localView j.portal j.h (line i) u) dir

/-- One call through an observed rear of depth above n keeps a depth above n+1, and
reaches it whenever the rear is not on its last count. -/
theorem slow_write {n : ℕ} (small : n+1 < healSpan) (made : Gap15.producedAt j.A x u w)
    (rear : observesRear (localView j.portal j.h x u) dir)
    (far : n < ((j.portal.repair (j.h (Gap15.near j.A x dir) u)).depth dir).val) :
    (n+1 < ((j.portal.repair (j.h x u)).depth dir).val →
      n+1 < ((j.portal.repair (j.h x w)).depth dir).val) ∧
    (¬lastAt j (Gap15.near j.A x dir) u →
      n+1 < ((j.portal.repair (j.h x w)).depth dir).val) := by
  have f : Control.Follows (j.readControl x u) (j.cell (j.A.h x w)).2 :=
    j.physical (atTime j.A.h u) x _ made
  have rear' : observesRear (Control.read (j.readControl x u)) dir := rear
  have site := Chain.siteAt (j:=j) (x:=x) (u:=u) (r:=dir) rear'.1.1
  have copy : n+1 < (Thirteen.watch True
      (((Control.read (j.readControl x u)).side dir).depth dir)).val := by
    apply (watch_iff _ _ small).mpr
    refine ⟨trivial,?_⟩
    change n < (((j.readControl x u).side dir).2.repair.depth dir).val
    rw [site]
    exact far
  constructor
  · intro old
    have old' : n+1 < ((Control.read (j.readControl x u)).center.depth dir).val := old
    exact (lt_min old' copy).trans_le (f.sticky dir rear')
  intro off
  have open' : ¬Control.lastCount ((j.readControl x u).side dir).2 := by
    rw [site]
    exact off
  have e := f.spare dir ⟨rear',open'⟩
  change n+1 < ((j.cell (j.A.h x w)).2.repair.depth dir).val
  rw [e]
  exact copy

/-- Watch-depth conveys at least 22 cells of support in 126 upper periods through
rears that may be dying. -/
theorem SlowBacking.deep (c : SlowBacking j x dir a t) (l : a+126*j.M.P.upper ≤ b)
    (k : b ≤ t) : delta < ((j.portal.repair (j.h x b)).depth dir).val := by
  obtain ⟨y,m,runs,r⟩ := c.support
  have each : ∀ n i, i+n ≤ delta → ∀ v, a+(n:Time)*(6*j.M.P.upper) ≤ v → v ≤ t →
      n < ((j.portal.repair (j.h (y i) v)).depth dir).val := by
    intro n
    induction n with
    | zero => intro i _ v _ _; exact ((j.portal.repair (j.h (y i) v)).depth dir).property.1
    | succ n ih =>
      intro i lim v lo hi
      have bound : i < delta := by omega
      have small : n+1 < healSpan := by
        have : delta < healSpan := by decide
        omega
      obtain ⟨next,rear⟩ := r i bound
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
      obtain ⟨c,hc⟩ : ∃ c, c = a+(n:Time)*(6*j.M.P.upper) := ⟨_,rfl⟩
      rw [← hc] at lo
      have ac : a ≤ c := hc ▸ le_self_add
      have far (u : Time) (cu : c ≤ u) (ut : u ≤ t) :
          n < ((j.portal.repair (j.h (Gap15.near j.A (y i) dir) u)).depth dir).val := by
        rw [next]
        exact ih (i+1) (by omega) u (hc ▸ cu) ut
      have run := runs i bound.le
      have peer := runs (i+1) (by omega)
      have step (u w : Time) (cu : c ≤ u) (ut : u ≤ t)
          (made : Gap15.producedAt j.A (y i) u w) :=
        slow_write (dir:=dir) small made (rear u (ac.trans cu) ut) (far u cu ut)
      have e2 : c+2*j.M.P.upper ≤ c+6*j.M.P.upper :=
        add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
      have e4 : c+4*j.M.P.upper ≤ c+6*j.M.P.upper :=
        add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
      have e6 : c+4*j.M.P.upper+2*j.M.P.upper = c+6*j.M.P.upper := by ring
      have vt6 : c+6*j.M.P.upper ≤ t := lo.trans hi
      obtain ⟨rA,cA,Ab,_,madeA⟩ :=
        (run.during ac le_self_add (e2.trans vt6)).latest le_rfl
      obtain ⟨rB,cB,Bb,_,madeB⟩ :=
        (run.during (ac.trans le_self_add) e4 vt6).latest (le_of_eq e6)
      have first : n+1 < ((j.portal.repair (j.h (y i) (c+2*j.M.P.upper))).depth dir).val ∨
          n+1 < ((j.portal.repair (j.h (y i) (c+6*j.M.P.upper))).depth dir).val := by
        by_contra none
        rw [not_or] at none
        have At : rA ≤ t := Ab.le.trans (e2.trans vt6)
        have Bt : rB ≤ t := Bb.le.trans vt6
        have lastA : lastAt j (Gap15.near j.A (y i) dir) rA := by
          by_contra off
          exact none.1 ((step rA _ cA At madeA).2 off)
        have lastB : lastAt j (Gap15.near j.A (y i) dir) rB := by
          by_contra off
          exact none.2 ((step rB _ (le_self_add.trans cB) Bt madeB).2 off)
        rw [next] at lastA lastB
        have wide : rA+2*j.M.P.upper ≤ rB :=
          (add_le_add_left Ab.le _).trans ((le_of_eq (by ring)).trans cB)
        have gap := last_apart (peer.during le_rfl (ac.trans (le_self_add.trans cB)) Bt)
          (ac.trans cA) wide lastA lastB
        exact absurd gap (not_lt.mpr (Bb.le.trans (add_le_add_left cA _)))
      have stick (m : Time) (cm : c+2*j.M.P.upper ≤ m) (mv : m ≤ v)
          (deep : n+1 < ((j.portal.repair (j.h (y i) m)).depth dir).val) :
          n+1 < ((j.portal.repair (j.h (y i) v)).depth dir).val := by
        by_contra no
        obtain ⟨w,mw,wv,sw,bad,all⟩ := firstExit (x:=y i)
          (P:=fun row => n+1 < ((j.portal.repair row).depth dir).val)
          j.ground.regular.right j.ground.regular.finite mv deep no
        have part := run.during (ac.trans (le_self_add.trans cm)) mv hi
        obtain ⟨q,read⟩ := part.read_switch mw wv sw
        have mid : max q m < w := max_lt read.before mw
        have keep := read.held (max q m) (le_max_left _ _) mid
        have old : n+1 < ((j.portal.repair (j.h (y i) q)).depth dir).val := by
          have h := all (max q m) (le_max_right _ _) mid
          change n+1 < ((j.portal.repair (j.A.h (y i) q)).depth dir).val
          rw [← keep]
          exact h
        have cq : c ≤ q := by
          have h : c+j.M.P.upper+j.M.P.upper < q+j.M.P.upper :=
            ((le_of_eq (by ring)).trans cm).trans_lt (mw.trans read.short)
          exact le_self_add.trans (lt_of_add_lt_add_right h).le
        exact bad ((step q w cq (read.before.le.trans (wv.trans hi)) read.called).1 old)
      rcases first with dA|dB
      · exact stick _ le_rfl (e2.trans lo) dA
      exact stick _ e2 lo dB
  rw [←m]
  exact each delta 0 (by simp) b (by
    rw [show (delta:Time)*(6*j.M.P.upper) = 126*j.M.P.upper by norm_num [delta]; ring]
    exact l) k

end
end Gacs.Paper.Frontier.Stage
