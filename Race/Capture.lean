module

public import Gacs.Paper.Time19.PressureTagRing

/-! §§14.16, 21.11. A home of any size which stands beside a weaker cell
takes that cell in a bounded time, and a run of any length follows cell by
cell. The colors of the two cells are an explicit premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}

/-- As long as the cell is not taken it has the color of the donor. -/
def hued (j : Stage p δ) (y : ℤ) (r : Bool) (a b : Time) : Prop :=
  ∀ t ∈ Set.Icc a b, ¬won j y r a t →
    (j.data y t).core.val.color = (j.data (donor j y r) t).core.val.color

namespace Stand
variable (w : Stand j y r L a b) (loc : LocalInput j.trial p.orbit j.n x j.w)
  (pitch : inner p.plan j.n x (donor j y r))
include w loc pitch

theorem raised (fromDay : a+2*j.s.high ≤ t) (byThen : t ≤ b) :
    (j.data (donor j y r) t).raise = (j.data (donor j y r) t).core.val.color := by
  let z := donor j y r
  have ready : Fourteen.up j.M j.h z t := by
    intro u before near
    have early : a ≤ u := by
      apply le_of_add_le_add_right (a:=j.s.high)
      exact (add_le_add_right (le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 2)) _).trans
        (fromDay.trans near)
    exact (w.heads u ⟨early,before.trans byThen⟩).on
  have paid : Fourteen.observed j.M j.h z t :=
    fun _ before _ => dayGuard loc pitch (before.trans (byThen.trans w.endAt))
  have length : j.M.P.upper ≤ t :=
    le_trans (le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 2))
      (le_add_self.trans fromDay)
  obtain ⟨u,low,late,act⟩ := Fourteen.last_read j.ok.2 j.ground.regular.right
    j.ground.regular.finite ready paid length
  have from₀ : a ≤ u := (lt_of_add_lt_add_right (fromDay.trans_lt late)).le
  have was : (j.data z u).kind = .germ :=
    (w.heads u ⟨from₀,le_self_add.trans (low.trans byThen)⟩).bids.1
  exact sends_ink (j.physical _ _ _ act)
    (fun m => Kind.noConfusion (m.symm.trans was : Kind.member = .germ))
    (w.heads t ⟨le_self_add.trans fromDay,byThen⟩).bids.1

theorem backed (safe : inner p.plan j.n x y) (hue : hued j y r a b)
    (no : ¬won j y r a t) (fromDay : a+2*j.s.high ≤ t) (byThen : t ≤ b) :
    Backed (sight j y t) r L := by
  have here : t ∈ Set.Icc a b := ⟨le_self_add.trans fromDay,byThen⟩
  have head := w.heads t here
  have recv := w.receive t here no
  have col := hue t here no
  obtain ⟨side,link⟩ := livePort_raw loc safe (byThen.trans w.endAt) head.live recv.on
  have meet := link ((p.fits_iff j.n recv.on head.on).mpr (Or.inr col))
  obtain ⟨wish,make⟩ := w.posts loc pitch fromDay byThen
  constructor
  · rw [side]; exact head.reserve
  · rw [side]; exact head.bids.1
  · rw [side]; exact head.strong
  · rw [side]; exact head.bit
  · rw [side]; exact head.bids.2.1
  · rw [side]; exact ⟨head.bids.2.2.2.2.1,head.bids.2.2.2.2.2.1⟩
  · exact meet
  · rw [side]; exact wish
  · rw [side]; exact make
  · rw [side]; exact head.clean
  · rw [side]; exact w.raised loc pitch fromDay byThen
  · rw [side]; exact col
  · rw [side]; exact recv.flank
  · intro u
    rcases Bool.eq_or_eq_not u r with rfl|rfl
    · rw [side]; exact .inr wish
    · rw [Bool.not_not]; exact recv.orders
  · intro g
    rw [side]
    exact recv.passive g

/-- The cell beside a standing home is taken before the price is spent. -/
theorem captures (safe : inner p.plan j.n x y) (hue : hued j y r a b) : won j y r a b := by
  by_contra no
  have H := j.M.P.pos.trans_le j.M.P.ordered
  have free (t : Time) (h : t ≤ b) : ¬won j y r a t := fun k => no (k.more le_rfl h)
  have sum : a+(4+responseCalls:Time)*j.s.high = a+2*j.s.high+j.s.high+j.s.high+responseCalls*j.s.high := by ring
  have room := sum.symm.trans_le w.span
  have r₃ : a+2*j.s.high+j.s.high ≤ b := (le_self_add.trans le_self_add).trans room
  have r₂ : a+2*j.s.high ≤ b := le_self_add.trans r₃
  have on := (w.receive _ ⟨le_self_add,r₂⟩ (free _ r₂)).on
  obtain ⟨s,next,up⟩ := nextAt (j:=j) on (dayGuard loc safe (r₂.trans w.endAt))
  have after : a+2*j.s.high ≤ s := next.1.le
  have byS : s ≤ b := up.trans r₃
  have win : Window j y r L s b := by
    refine ⟨next.2.1,(w.receive s ⟨le_self_add.trans after,byS⟩ (free _ byS)).occupied,?_,w.endAt,?_⟩
    · exact (add_le_add_left (up.trans le_self_add) _).trans room
    · intro t h k _
      exact w.backed loc pitch safe hue (free t k.le) (after.trans h.le) k.le
  exact no ((take p δ j x y r L s b loc safe win).more (le_self_add.trans after) le_rfl)

end Stand

/-- §21.11. A run of any length. After each capture the same question is asked
one cell further on, and only for one more price. -/
theorem runs (loc : LocalInput j.trial p.orbit j.n x j.w) (m : ℕ)
    (ready : ∀ k < m, ∀ t, Chain j y r a k t →
      inner p.plan j.n x (landing j.s y r k) ∧
      inner p.plan j.n x (donor j (landing j.s y r k) r) ∧
      Stand j (landing j.s y r k) r L t (t+cost j.s) ∧
      hued j (landing j.s y r k) r t (t+cost j.s)) :
    ∃ t, Chain j y r a m t ∧ t ≤ a+(m:Time)*cost j.s := by
  suffices ∃ t, Chain j y r a m t from this.imp fun t h => ⟨h,h.time.2⟩
  induction m with
  | zero => exact ⟨a,.nil⟩
  | succ m ih =>
    obtain ⟨t,old⟩ := ih fun k h => ready k (h.trans m.lt_succ_self)
    obtain ⟨safe,pitch,stand,hue⟩ := ready m m.lt_succ_self t old
    obtain ⟨u,v,l,k,late,birth⟩ := stand.captures loc pitch safe hue
    exact ⟨v,.step old l k late birth⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.runs
