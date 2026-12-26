module

public import Gacs.Paper.Uniform.LiveRibbonCycle

/-! §19.11. Extract all the nested packet intervals of the
selected branch from the real Age and broadcast command. The
shorter Refresh cycle uses the full reserved slot with an idle
suffix. No skipped age or shifted start is assumed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


def initial (p : Plan) (s : Level) (u : Bool) : TableAt :=
  fun i t => (visitAt p s i).repair u t

def reserveAt (s : Level) (p : Plan) (a : ℕ) :=
  s.next.process + 100*s.next.Q + a*(bench p s).cycle true

def fullSlot (p : Plan) (s : Level) (u : Bool) (a : ℕ) : TableAt :=
  fun i t =>
    if (bench p s).cycle u ≤ t then blank else one p s u a i t

theorem short (w : Visit) (u : Bool) : w.cycle u ≤ w.cycle true := by
  cases u
  · simp only [Visit.cycle,Visit.runSlice,ite_true,Bool.false_eq_true,ite_false];omega
  exact le_rfl

theorem large (w : Visit) (u : Bool) : 0 < w.cycle u := by
  have := portion w u
  unfold Visit.cycle;omega

theorem duration (w : Visit) (h : calendarFee w.setup ≤ w.s.plan.R) :
    w.s.process + w.refreshCost < w.s.growing := by
  have a := w.inTime h
  have b := (stages w.s).1
  unfold Visit.total at a
  omega

theorem column (w : Visit) (u : Bool) (q : a < w.s.next.P) (b : t < w.cycle true) :
    w.repair u (100*w.s.Q+a*w.cycle true+t) =
      if w.cycle u ≤ t then blank else w.onePacket u a t := by
  have e := large w true
  have div : (a*w.cycle true+t)/w.cycle true = a := by
    rw [Nat.mul_comm,Nat.mul_add_div e,Nat.div_eq_of_lt b,Nat.add_zero]
  have rem : (a*w.cycle true+t)%w.cycle true = t := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  simp only [Visit.repair,Nat.add_assoc,Nat.add_sub_cancel_left,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),div,rem,
    show ¬w.s.next.P ≤ a from q.not_ge,false_or]

theorem finished (s : Level) (p : Plan) :
    reserveAt s p s.next.next.P = s.next.process + (bench p s).refreshCost := by
  unfold reserveAt;rw [Nat.add_assoc];rfl

theorem reached (s : Level) (p : Plan) (a : ℕ) :
    reserveAt s p (a+1) = reserveAt s p a + (bench p s).cycle true := by
  unfold reserveAt;rw [Nat.succ_mul a,← Nat.add_assoc]

variable {y : Wave.Triple s} (fee : Funded v (task y))
include fee

theorem repairSpan :
    SpanAt v y s.next.process (bench p s).refreshCost (initial p s (updateMode y)) := by
  let w := bench p s
  have g : s.next.process+w.refreshCost < s.next.growing := duration w fee.ready
  refine ⟨⟨le_rfl,by omega⟩,⟨Nat.le_add_right _ _,g⟩,?_⟩
  intro t e i _
  rw [issuedAt,Nat.add_sub_cancel_left,workJob,ite_eq_left
    (show t < (Visit.mk s.next i p.setup).refreshCost from e)]
  rfl

theorem booked (q : a < s.next.next.P) :
    SpanAt v y (reserveAt s p a) ((bench p s).cycle true) (fullSlot p s (updateMode y) a) := by
  let w := bench p s
  have e := Nat.mul_le_mul_right (w.cycle true) (show a+1 ≤ s.next.next.P from q)
  rw [Nat.succ_mul a] at e
  have bound : 100*s.next.Q+a*w.cycle true + w.cycle true ≤ w.refreshCost := by
    change _ ≤ 100*s.next.Q + s.next.next.P * w.cycle true
    omega
  unfold reserveAt
  rw [Nat.add_assoc]
  exact (repairSpan fee).piece _ _ _ bound (fun i _ t => column (visitAt p s i) _ q t)

theorem work (q : a < s.next.next.P) :
    SpanAt v y (reserveAt s p a) ((bench p s).cycle (updateMode y))
      (one p s (updateMode y) a) :=
  (booked fee q).start _ _ (short _ _) (fun _ _ r => ite_eq_right r.not_ge)

theorem slack (q : a < s.next.next.P) :
    let w := bench p s
    Interval v y (reserveAt s p a+w.cycle (updateMode y))
      (w.cycle true - w.cycle (updateMode y)) (fun _ => none) := by
  have e := short (bench p s) (updateMode y)
  apply (booked fee q).legSegment
  · omega
  intro i t _
  rw [fullSlot,ite_eq_left (Nat.le_add_right _ _)]
  rfl

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
