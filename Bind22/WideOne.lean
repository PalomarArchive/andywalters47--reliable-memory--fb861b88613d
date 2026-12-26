module

public import Mine.NearFull
public import Bind22.WideSeam
public import Anchor22.DeepAnchor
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

/-! The open pair of `wide_seam`, placed: it is at least 21 pitches from both ends, and all other pairs are joined.
`meets` and `single` are the lab's `NearHeld` lemmas between two free dates, without the ages of the outside. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b s t u v w y z P z₁ T : Time} {e : j.RecoveryWindow} {r : Rims j.s}

/-- Between two dates every pitch is held by a member with its own address. -/
structure SeatHeld (e : j.RecoveryWindow) (P z₁ : Time) : Prop where
  kept : Retained j.A e.y P z₁
  full : e.occupied P z₁

namespace SeatHeld
variable (g : e.SeatHeld P z₁)
include g

theorem placed (date : t ∈ Set.Icc (P) (z₁)) (on : m < j.s.Q) :
    (Seventeen.row j.A e.y t m).kind = .member ∧ (Seventeen.row j.A e.y t m).addr.val = (m:ℤ) :=
  ⟨(g.full m on).live t date,g.kept.aligned m on t date.1 date.2 ((g.full m on).live t date)⟩

/-- A pair with at most 21 pitches between it and an end meets in time. -/
theorem meets (safe : j.watchedRow e.y (P) (z₁))
    (room : P+349*j.s.high ≤ z₁) (on : k+1 < j.s.Q)
    (near : k ≤ 20 ∨ j.s.Q ≤ k+22) :
    ∃ w ∈ Set.Icc (P+41*j.s.high) (P+349*j.s.high), joint j.A e.y w k := by
  by_contra! cut
  have sum : P+41*j.s.high+308*j.s.high = P+349*j.s.high := by ring
  have open' : P ≤ P+41*j.s.high := le_self_add
  have mid : P+41*j.s.high ≤ P+349*j.s.high := le_self_add.trans sum.le
  have safe' : j.watchedRow e.y (P+41*j.s.high) (P+349*j.s.high) := by
    intro q on
    exact ⟨(safe q on).warm.trans open',fun y hy z az zt => (safe q on).test y hy z
      (open'.trans_lt az) (zt.trans room)⟩
  have date {w} (hw : w ∈ Set.Icc (P+41*j.s.high) (P+349*j.s.high)) :
      w ∈ Set.Icc (P) (z₁) := ⟨open'.trans hw.1,hw.2.trans room⟩
  have name {w} (hw : w ∈ Set.Icc (P+41*j.s.high) (P+349*j.s.high))
      {m} (hm : m < j.s.Q) :
      Twelve.index (atCell j.A ⟨Seventeen.baseAt j.A e.y m,w⟩).toHead = (m:ℤ) := by
    have := (g.placed (date hw) hm).2
    change (atCell j.A ⟨Seventeen.baseAt j.A e.y m,w⟩).addr.val = (m:ℤ) at this
    rw [Twelve.index,this,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm)]
  have pos : 0 < j.s.Q := by omega
  rcases near with c|c
  · refine near_no_stub_left safe' c on sum.le ((g.full k (by omega)).during open' mid room)
      (fun w hw => ?_) (fun w hw => ?_) cut
    · unfold endCell endAddr
      rw [name hw (by omega)]
      change ¬(k:ℤ) = (j.s.Q:ℤ)-1
      omega
    unfold endCell endAddr
    rw [name hw (by omega)]
    simp
  refine near_no_stub_right safe' c on sum.le ((g.full (k+1) on).during open' mid room)
    (fun w hw => ?_) (fun w hw => ?_) cut
  · unfold endCell endAddr
    rw [name hw on]
    change ¬((k+1:ℕ):ℤ) = 0
    omega
  unfold endCell endAddr
  rw [name hw (by omega)]
  change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
  omega
end SeatHeld

/-- Two open pairs of the opening, each with 22 pitches to both ends, are at most 21 apart. So there is
only one. -/
theorem SeatHeld.single (g : e.SeatHeld P z₁) (f : funded j.s)
    (safe : j.watchedRow e.y (P) (z₁))
    (room : P+349*j.s.high ≤ z₁) (_ : 100 ≤ j.s.Q)
    (kl : r.L ≤ k+1) (kr : k < r.R) (deep : 21 ≤ k ∧ k+23 ≤ j.s.Q)
    (cut : ∀ w ∈ Set.Icc (P+41*j.s.high) (P+349*j.s.high), ¬joint j.A e.y w k)
    (on : m+1 < j.s.Q) (nl : r.L ≤ m+1) (nr : m < r.R) (ne : m ≠ k) :
    ∀ t ∈ Set.Icc (P+349*j.s.high) (z₁), joint j.A e.y t m := by
  have width := r.middle
  have ends := r.ends
  have inside := r.inside
  unfold delta at width ends
  have sum : P+41*j.s.high+308*j.s.high = P+349*j.s.high := by ring
  have open' : P ≤ P+41*j.s.high := le_self_add
  have mid : P+41*j.s.high ≤ P+349*j.s.high := le_self_add.trans sum.le
  have safe' : j.watchedRow e.y (P+41*j.s.high) (P+349*j.s.high) := by
    intro q on
    exact ⟨(safe q on).warm.trans open',fun y hy z az zt => (safe q on).test y hy z
      (open'.trans_lt az) (zt.trans room)⟩
  have solo {q m : ℕ} (qm : q < m) (near : m ≤ q+21) (hm : m < j.s.Q)
      (one : ∀ w ∈ Set.Icc (P+41*j.s.high) (P+349*j.s.high), ¬joint j.A e.y w q)
      (two : ∀ w ∈ Set.Icc (P+41*j.s.high) (P+349*j.s.high), ¬joint j.A e.y w m) :
      False := by
    have on : q+1 < j.s.Q := by omega
    have run := g.full (q+1) on
    refine no_island safe' qm near hm sum.le (run.during open' mid room) ?_ one two
    intro w hw
    have az := open'.trans hw.1
    have zt := hw.2.trans room
    have m := run.live w ⟨az,zt⟩
    exact Spread.here.facing (dir:=false) ⟨m,g.kept.aligned _ on w az zt m⟩ on (Nat.succ_pos _)
  have met : ∃ w ∈ Set.Icc (P+41*j.s.high) (P+349*j.s.high),
      joint j.A e.y w m := by
    by_cases near : m ≤ 20 ∨ j.s.Q ≤ m+22
    · exact g.meets safe room on near
    by_contra! no
    rcases lt_or_gt_of_ne ne with c|c
    · exact solo c (by omega) (by omega) no cut
    exact solo c (by omega) (by omega) cut no
  obtain ⟨w,hw,meet⟩ := met
  intro t ht
  exact g.full.lock f on hw.1 (hw.2.trans ht.1) ht.2 meet

section
variable (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Brim r)
  (size : r.R ≤ r.L+42) (base : v+51190*j.s.high ≤ s) (long : s+221600*j.s.high ≤ T) (cap : T ≤ v+60000000*j.s.high)
  (seen : e.heldFlanks r a T) (none : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k s T) (clean : j.Swept e.y r s T)
  (rim : ¬j.RimLate e.y s T)
include q f init big shape size base long cap seen none clean rim

/-- From 114650 dwells after s, the purge of the third slot, all seats are held. -/
theorem Urgent.wide_held : e.SeatHeld (s+114650*j.s.high) T := by
  have full := q.wide_occupied f init big shape size base long cap seen none clean rim
  have up : s+111800*j.s.high ≤ s+114650*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have PT : s+114650*j.s.high ≤ T :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  refine ⟨⟨fun k on b lo hi _ u bu ut => (full k on).live u ⟨up.trans (lo.trans bu),ut⟩,fun k on u lo hi _ =>
    (q.wide_placed f init big shape size base long cap seen none clean rim ⟨up.trans lo,hi⟩ on).2⟩,
    fun k on => (full k on).during up PT le_rfl⟩

/-- If the row is not read: one pair, at least 21 pitches from both ends, is open from 41 to 46950 dwells after that purge,
and every other pair is joined from 349 dwells after it on. -/
theorem Urgent.wide_one (len : r.L < r.R) (tip : r.L = 0 ∨ r.R = j.s.Q) (dark : ¬e.lit v) :
    ∃ k, 21 ≤ k ∧ k+23 ≤ j.s.Q ∧ r.L ≤ k+1 ∧ k < r.R ∧
      (∀ t ∈ Set.Icc (s+114650*j.s.high+41*j.s.high) (s+114650*j.s.high+46950*j.s.high), ¬joint j.A e.y t k) ∧
      ∀ n, n+1 < j.s.Q → n ≠ k → ∀ t ∈ Set.Icc (s+114650*j.s.high+349*j.s.high) T, joint j.A e.y t n := by
  have q0 := q.core.size
  have held := q.wide_held f init big shape size base long cap seen none clean rim
  obtain ⟨k,on,lk,kr,cut⟩ := q.wide_seam f init big shape size base long cap seen none clean rim len tip dark
  have past : Spread.start j v ≤ s := by rw [Spread.beginAt]; exact base
  have safe : j.watchedRow e.y (s+114650*j.s.high) T := by
    have all := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add cap
    intro n hn
    exact ⟨(all n hn).warm.trans (past.trans le_self_add),fun y hy z az zt =>
      (all n hn).test y hy z ((past.trans le_self_add).trans_lt az) zt⟩
  have room : s+114650*j.s.high+349*j.s.high ≤ T := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  have open' : ∀ t ∈ Set.Icc (s+114650*j.s.high+41*j.s.high) (s+114650*j.s.high+46950*j.s.high), ¬joint j.A e.y t k := by
    intro t ht
    rw [add_assoc,←add_mul,add_assoc,←add_mul] at ht
    exact cut t ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ht.1,
      ht.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)⟩
  have early : ∀ w ∈ Set.Icc (s+114650*j.s.high+41*j.s.high) (s+114650*j.s.high+349*j.s.high), ¬joint j.A e.y w k :=
    fun w hw => open' w ⟨hw.1,hw.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)⟩
  have deep : 21 ≤ k ∧ k+23 ≤ j.s.Q := by
    by_contra near
    obtain ⟨w,hw,yes⟩ := held.meets safe room on (by omega)
    exact early w hw yes
  refine ⟨k,deep.1,deep.2,lk,kr,open',fun n hn ne t ht => ?_⟩
  by_cases out : n+1 < r.L ∨ r.R ≤ n
  · have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
    exact q.held_joint f shape.clear hn out ⟨av.trans ((le_self_add.trans base).trans
      (le_self_add.trans (le_self_add.trans ht.1))),ht.2.trans (cap.trans q.room.le)⟩
      (fun n o w h => seen n o w ⟨h.1,h.2.trans ht.2⟩)
  exact held.single f safe room (by omega) lk kr deep early hn (by omega) (by omega) ne t ht
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
