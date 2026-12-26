module

public import Mine.NearClimb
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

/-! The pitches at an end of the row, counted from the end cell inwards. When they are joined, alive and correctly
addressed, and no mark enters through the end cell's outer side, all of them lose their marks in 2814 dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.NearTurn
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Chain
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {c r : Bool} {R k m n : ℕ} {a b t u w : Time}

/-- With nothing exposed and nothing received on a side, a mark coming from that side is paid down. -/
theorem pin_dies {s : Level} (u : Ten.Input (Marked s)) (w : Counter coolTime)
    (quiet : ¬exposed (rows u) r) (none : ¬receives (rows u) r) :
    pinDebt r (n+1) (exposedPulse u w) = 0 ∨
      pinDebt r (n+1) (exposedPulse u w) < pinDebt r (n+1) (frost u.center w) := by
  have fresh (q : Bool) (h : exposed (rows u) q) : q ≠ r := by
    rintro rfl
    exact quiet h
  have receive (q : Bool) (h : receives (rows u) q) :=
    pin_copy (z:=frost (u.side q) (loaded coolTime)) h.2.1 h.2.2
      (n:=n) (j:=r) (by rintro rfl; exact (none h).elim)
  unfold exposedPulse emit
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (receive _ g.1)
  split
  · rename_i g; exact Or.inl (receive _ g)
  exact pin_pays

/-- `extinguish` for a cell whose side r is sealed. -/
theorem sealed_dark (life : MemberRun j.A x a b) (age : a+tau (coolTime+1) j.M.P.upper ≤ b)
    (quiet : ∀ u ∈ Set.Icc a b, ¬exposed (rows (Control.pulseRead (j.readControl x u))) r ∧
      ¬receives (rows (Control.pulseRead (j.readControl x u))) r)
    (firm : n+1 < Twelve.reach ∨ ∀ u ∈ Set.Icc a b, Control.lackSide (j.takenAt x u) ≠ some r) :
    ¬shortPin r (n+1) (j.A.F (j.h x b)).frozen := by
  let debt (v : j.L.S) := pinDebt r (n+1) (Seventeen.stored (j.cell v).2)
  apply (pin_bounds r (n+1) (Seventeen.stored (j.cell (j.h x b)).2)).1.mp
  refine Fourteen.ready life.run (work := debt) (fun _ => (pin_bounds _ _ _).2) ?_ age
  intro u z au ub step
  have follow := j.physical (atTime j.h u) x _ step
  have law := full_pulse follow (life.live u ⟨au,ub⟩)
  unfold debt
  have ok : n+1 < Twelve.reach ∨ Control.lackSide (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B
      (atTime j.h u) x))) ≠ some r := firm.imp_right fun g => g u ⟨au,ub⟩
  rw [law,propped_debt ok]
  exact pin_dies _ _ (quiet u ⟨au,ub⟩).1 (quiet u ⟨au,ub⟩).2

/-- The n-th pitch from the end on side c, counted inwards. -/
def seat (j : Stage p d) (c : Bool) (n : ℕ) := if c then n else j.s.Q-1-n
def seatAt (j : Stage p d) (x : ℤ) (c : Bool) (n : ℕ) := Seventeen.baseAt j.A x (seat j c n)
abbrev lip (j : Stage p d) (x : ℤ) (c : Bool) (w : Time) (n : ℕ) := Seventeen.row j.A x w (seat j c n)

theorem seat_zero (j : Stage p d) (c : Bool) : seat j c 0 = if c then 0 else j.s.Q-1 := by
  cases c <;> simp [seat]

theorem seat_lt (on : n < j.s.Q) : seat j c n < j.s.Q := by
  cases c <;> simp [seat] <;> omega

theorem seat_next (on : n+1 < j.s.Q) : Gap15.near j.A (seatAt j x c n) c = seatAt j x c (n+1) := by
  cases c
  · simp only [seatAt,seat,Bool.false_eq_true,ite_false]
    rw [show j.s.Q-1-n = j.s.Q-1-(n+1)+1 by omega]
    exact prior_site _ _ _
  exact forward_site _ _ _

theorem seat_back (on : n+1 < j.s.Q) : Gap15.near j.A (seatAt j x c (n+1)) (!c) = seatAt j x c n := by
  rw [←seat_next on]
  exact j.opposite_pitch _ c

theorem pin_first (j : Stage p d) (a : Time) (n : ℕ) :
    a+tau (coolTime+1) j.M.P.upper ≤ j.pinTime a (n+1) := by
  induction n with
  | zero =>
    have e := j.pinTime_low a (n:=1) (by decide)
    rw [Nat.cast_one,one_mul] at e
    exact e.ge
  | succ n ih =>
    rw [next_pinTime j a (n+1)]
    exact ih.trans le_self_add

/-- A block at the end on side c for a stretch of time, with the standing pitch R. -/
structure Shelf (j : Stage p d) (x : ℤ) (c : Bool) (R : ℕ) (a b : Time) : Prop where
  room : 1000 ≤ j.s.Q
  narrow : R ≤ 21
  life : ∀ n < 100, MemberRun j.A (seatAt j x c n) a b
  pos : ∀ w ∈ Set.Icc a b, ∀ n < 100, (lip j x c w n).addr.val = (seat j c n : ℤ)
  link : ∀ w ∈ Set.Icc a b, ∀ n < 99, siblings (lip j x c w n) (lip j x c w (n+1)) c
  quiet : ∀ w ∈ Set.Icc a b, quietEnd j x c w
  follow : ∀ s t, a ≤ s → s+750*j.s.high ≤ t → t ≤ b → j.s.U ≤ (lip j x c t 0).age.on+21 →
    (∀ u ∈ Set.Icc s t, (lip j x c u 0).age = (lip j x c t 0).age) →
    siblings (lip j x c t 0) (atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),t⟩) (!c) →
    (atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),t⟩).age = (lip j x c t 0).age ∨
      (c = true ∧ (lip j x c t 0).age.on = j.s.U-1 ∧
        (atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),t⟩).age.on = 0 ∧
        Thirteen.ahead (atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),t⟩) (lip j x c t 0))
  rim : ∀ w ∈ Set.Icc a b, (lip j x c w R).age.on+4*j.s.Q < j.s.U ∧
    (Gacs.Paper.Frontier.Shift.back = 0 ∨ 1000 ≤ (lip j x c w R).age.on)

namespace Shelf
variable (q : Shelf j x c R a b)
include q

theorem end_cell (h : t ∈ Set.Icc a b) : endCell (!c) (j.A.F (j.h (seatAt j x c 0) t)).toHead := by
  have big := q.room
  have name := q.pos t h 0 (by omega)
  change (j.A.F (j.h (seatAt j x c 0) t)).addr.val = _ at name
  unfold endCell endAddr
  rw [seat_zero] at name
  have lt : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  rw [Twelve.index,name,Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast lt)]
  cases c
  · change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
    omega
  rfl

theorem sealed_end (h : t ∈ Set.Icc a b) :
    ¬exposed (rows (Control.pulseRead (j.readControl (seatAt j x c 0) t))) (!c) ∧
    ¬receives (rows (Control.pulseRead (j.readControl (seatAt j x c 0) t))) (!c) := by
  have life := (q.life 0 (by omega)).live t h
  have quiet := q.quiet t h
  refine ⟨fun e => ?_,?_⟩
  · exact ((member_exposed _ (!c) (show (rows (Control.pulseRead
      (j.readControl (seatAt j x c 0) t))).center.kind = .member from life)).mp e).2 (q.end_cell h)
  rintro ⟨⟨adj,link⟩,run,dir⟩
  apply quiet
  have adj' : (j.readControl (seatAt j x c 0) t).adjacent (!c) = true := adj
  have eq := siteAt (j:=j) (x:=seatAt j x c 0) adj'
  change siblings (j.markAt (seatAt j x c 0) t).toCell
    (markedData ((j.readControl (seatAt j x c 0) t).side (!c)).2).toCell (!c) at link
  change running (markedData ((j.readControl (seatAt j x c 0) t).side (!c)).2).frozen at run
  change points (markedData ((j.readControl (seatAt j x c 0) t).side (!c)).2).frozen (!c) at dir
  rw [eq] at link run dir
  unfold seatAt at link run dir
  rw [seat_zero] at link run dir
  exact ⟨link,run,dir⟩

theorem inward (on : n < 99) (h : t ∈ Set.Icc a b) : Gap15.neighborsAt j.A (seatAt j x c n) c t := by
  have big := q.room
  have e := q.link t h n on
  unfold Gap15.neighborsAt
  rw [seat_next (by omega)]
  exact e

theorem outward (on : n < 99) (h : t ∈ Set.Icc a b) :
    Gap15.neighborsAt j.A (seatAt j x c (n+1)) (!c) t := by
  have big := q.room
  have e := Thirteen.swap _ _ _ (q.link t h n on)
  unfold Gap15.neighborsAt
  rw [seat_back (by omega)]
  exact e

/-- No pitch near the end is short of support towards the end. -/
theorem kept (on : k ≤ 21) (h : t ∈ Set.Icc (a+86*j.s.high) b) :
    Control.lackSide (j.takenAt (seatAt j x c k) t) ≠ some (!c) := by
  have big := q.room
  let P (_ : ℕ) (y : ℤ) := ∃ i, i ≤ 21 ∧ y = seatAt j x c i
  have back : j.Backed P (!c) a b := by
    rintro m y ⟨i,hi,rfl⟩
    refine ⟨q.life i (by omega),fun v hv => ?_⟩
    cases i with
    | zero => exact .inl (q.end_cell hv)
    | succ i =>
      refine .inr ⟨q.outward (by omega) hv,?_,i,by omega,seat_back (by omega)⟩
      rw [seat_back (by omega)]
      exact (q.life i (by omega)).live v hv
  exact back.enough ⟨k,on,rfl⟩ h.1 h.2

theorem free_out (n : ℕ) (top : n ≤ Twelve.reach) : ∀ w, j.pinTime a n ≤ w → w ≤ b → ∀ k ≤ 21,
    ¬shortPin (!c) n (j.A.F (j.h (seatAt j x c k) w)).frozen := by
  have big := q.room
  have T63 : Twelve.reach = 63 := rfl
  induction n with
  | zero => exact fun _ _ _ _ _ => no_short _ _
  | succ n ih =>
    intro w lo hi k hk
    have first := (pin_first j a n).trans lo
    rw [next_pinTime] at lo
    have start : a ≤ j.pinTime a n := le_self_add
    have mid : j.pinTime a n ≤ w := le_self_add.trans lo
    have warm (wide : ¬n+1 < Twelve.reach) : a+86*j.M.P.upper ≤ j.pinTime a n :=
      j.pinTime_wide a (by omega)
    cases k with
    | zero =>
      by_cases low : n+1 < Twelve.reach
      · refine sealed_dark ((q.life 0 (by omega)).during le_rfl (start.trans mid) hi) ?_
          (fun u hu => q.sealed_end ⟨hu.1,hu.2.trans hi⟩) (.inl low)
        exact first
      refine sealed_dark (a:=a+86*j.M.P.upper) ((q.life 0 (by omega)).during le_self_add ((warm low).trans mid) hi) ?_
        (fun u hu => q.sealed_end ⟨le_self_add.trans hu.1,hu.2.trans hi⟩)
        (.inr fun u hu => q.kept (by omega) ⟨hu.1,hu.2.trans hi⟩)
      refine le_trans ?_ mid
      have w62 : 62 = n := by omega
      subst w62
      unfold pinTime tau
      have m : min 62 delta = 21 := rfl
      rw [m,add_assoc]
      refine add_le_add_right ?_ _
      refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
        (by norm_num : (216:Time) ≤ 2730) (zero_le : 0 ≤ j.M.P.upper)) (le_trans (le_of_eq ?_) le_self_add))
      · rw [show coolTime = 128 by rfl]; push_cast; ring
      rw [show coolTime = 128 by rfl]; push_cast; ring
    | succ k =>
      apply j.fade ((q.life (k+1) (by omega)).during start mid hi) lo
      · exact fun u hu => q.outward (by omega) ⟨start.trans hu.1,hu.2.trans hi⟩
      · intro u hu
        rw [seat_back (by omega)]
        exact ih (by omega) u hu.1 (hu.2.trans hi) k (by omega)
      · exact fun u hu => ih (by omega) u hu.1 (hu.2.trans hi) (k+1) hk
      by_cases low : n+1 < Twelve.reach
      · exact .inl low
      exact .inr fun u hu => q.kept hk ⟨(warm low).trans hu.1,hu.2.trans hi⟩

/-- Every pitch at the end is free of marks from 2814 dwells on. -/
theorem bald (hk : k ≤ 21) (lo : j.pinTime a Twelve.reach ≤ w) (hi : w ≤ b) :
    (lip j x c w k).frozen.val = 0 := by
  have big := q.room
  have T63 : Twelve.reach = 63 := rfl
  have start : a ≤ w := le_self_add.trans lo
  have inn := j.rear_empty (r:=c) (fun i => seatAt j x c (k+i)) lo
    (fun i l => (q.life (k+i) (by omega)).during le_rfl start hi)
    (fun i l => seat_next (by omega))
    (fun i l u hu => q.inward (by omega) ⟨hu.1,hu.2.trans hi⟩)
  exact Stage.thaw inn (q.free_out _ le_rfl w lo hi k hk)
end Shelf
end
end Gacs.Paper.Frontier.Stage.NearTurn
