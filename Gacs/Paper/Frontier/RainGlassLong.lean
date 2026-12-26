module

public import Gacs.Paper.Frontier.RainGlassTwoGoal

/-! The second pass begins after a full search window. Switch separation alone pays for this. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}

open Gap15 Seventeen.Locus
theorem aged (row : Studio j o u v₀ b) (site : i < j.s.Q) (n : ℕ) (hn : n ≤ 900) :
    ∀ t ∈ Set.Icc u v₀, Rain.base j.s + n < posAge j (pitch j o i) t →
    ∃ w, u < w ∧ w ≤ t ∧ switch j.h (pitch j o i) w ∧ u+(n:Time)*j.s.low ≤ w := by
  induction n
  all_goals
    intro t here high
    have size := (stages j.s).1
    have cap : ∀ k : ℕ, k ≤ 900 → Rain.base j.s+k < Rain.base j.s+8000*j.s.Q := by
      intro k hk;omega
    obtain ⟨q,w,begin₀,stop,act,old⟩ := Splice.moment j row site
      (Nat.le_add_right _ _) (cap _ hn)
    have inside : w ≤ t := le_of_not_gt (fun h => high.not_ge (old t ⟨here.1,h⟩))
    have paid := begin₀.trans act.paid.before
    refine ⟨w,paid,inside,act.fired,?_⟩
    first
    | simpa only [Nat.cast_zero,zero_mul,add_zero] using paid.le
    | rename_i n ih
      have den := act.age
      obtain ⟨y,ly,mid,first,span⟩ := ih (by omega) q
        ⟨begin₀.le,act.paid.before.le.trans stop⟩ (by omega)
      obtain ⟨z,atZ,switches,last⟩ := prior j.ground.regular.finite
        (zero_le.trans_lt paid) act.fired
      have zy := last y (mid.trans_lt act.paid.before) first
      have present : j.M.L.present (j.h (pitch j o i) z) :=
        (a.design.present _ _).mpr
          (row.live z ⟨(ly.trans_le zy).le,switches.1.le.trans stop⟩ i site).1.live.1
      have seen := (row.clear i site w ⟨paid.le,stop⟩ w le_rfl
        (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
      have next : z+j.s.low ≤ w := Fourteen.lower j.ground.tests atZ switches present
        (own_guard _ seen)
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact (add_le_add_left (span.trans zy) _).trans next

theorem long : LongGoal := by
  intro g K a δ j o b u v₀ row i site t here later
  have size := (stages j.s).1
  obtain ⟨w,_,finish,_,paid⟩ := aged (a:=a) row site 900 le_rfl t here (by
    unfold tickAt Rain.clock at later
    omega)
  have slack := (limits j.s).2.2.2.2
  have charge : 268*j.s.high ≤ (↑(900:ℕ):Time)*j.s.low := by
    rify at slack ⊢
    linarith [show 0 ≤ (j.s.low:ℝ) from by positivity]
  exact (add_le_add_right charge _).trans (paid.trans finish)

end
end Gacs.Paper.Frontier.Cradle.Glass


