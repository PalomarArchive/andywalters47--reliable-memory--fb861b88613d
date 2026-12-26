module

public import Gacs.Paper.Time19.PressureNewLossGoal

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

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem backSpan.five (s : Level) (m : ℕ) : 5*s.high ≤ backSpan s m := by
  rw [backSpan,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by norm_num : (5:Time) ≤ 4*2) (mul_le_mul_of_nonneg_right le_add_self zero_le)) zero_le

theorem center_still (seed : Seeded) (ok : Ordered e c b)
    (mid : k.val = center e.j.s) (start : u ≤ b) (recent : b ≤ u+5*e.j.s.high)
    (old : stands e c k u) (grows : gGrowing (col e.j c k.val u).core.val)
    (act : Follows (atCol e.j c k.val q) (col e.j c k.val b))
    (before : q ≤ b) (st : stands e c k q)
    (bridge : q < u → e.j.h (body e.j c k.val) q = e.j.h (body e.j c k.val) u) :
    sizeAt e c k b = sizeAt e c k q := by
  have now := ok.clear.stay seed ok.cap old start le_rfl
  unfold sizeAt
  rw [(readout act st.on now.on).2.2.1]
  apply congrArg Fin.val
  rcases le_or_gt u q with early|later
  · unfold sizeStep
    dsimp only
    apply ite_eq_right
    rintro ⟨_,jump,test⟩
    have h : Counting e c k q :=
      ⟨mid,st,(congrArg (· + 1) jump.symm).trans test⟩
    have dt := (before.trans recent).trans (add_le_add_right
      (backSpan.five e.j.s (radius e c k q)) u)
    exact (calmAt_proof seed g e c q (ok.before before) k h k st u early dt).2.2 grows
  have high := (old.ready seed ok.clear ok.cap start).beyond grows
  apply keepSize
  change threshold (col e.j c k.val q) ≤ (col e.j c k.val q).core.val.age.val + 1
  unfold col Stage.data
  rw [bridge later]
  exact high

theorem engagedStill : EngagedStill := by
  intro seed g e c b ok k _ mid u start recent old grows
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → u ≤ t → t ≤ b →
      sizeAt e c k t = sizeAt e c k u from this _ b rfl start le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t stamp lo hi
    have live := ok.clear.stay seed ok.cap old lo hi
    obtain ⟨q,older,lag,_,read,hist⟩ := previous (seed g e.j) (ok.clear k t hi live).1
      (hi.trans ok.cap) live.on
    have gap := hist.either
    have before := le_self_add.trans lag
    have fixed := center_still (q:=q) seed (ok.before hi) mid lo (hi.trans recent) old grows read before
    rcases le_total u q with first|last
    · exact (fixed (ok.clear.stay seed ok.cap old first (before.trans hi))
        (fun z => (first.not_gt z).elim)).trans (ih _ (older.trans_eq stamp) q rfl first (before.trans hi))
    rcases gap u ⟨last,lo⟩ with prev|same
    · exact (fixed (hist.atRead live old prev) (fun _ => prev.symm)).trans (sizeAt.eq prev.symm)
    exact (sizeAt.eq same).symm

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
