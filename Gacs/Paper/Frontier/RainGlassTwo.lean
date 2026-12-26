module

public import Gacs.Paper.Frontier.RainGlassLong

/-! The last two passes meet their input alignment at all addresses. The old five-age bound suffices now. -/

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
theorem pair : PairGoal := by
  intro g K a δ j o b u v₀ row funds inspect i next t lag stop
  obtain ⟨w,h⟩ := exists_add_of_le (le_add_self.trans lag : 268*j.s.high ≤ t)
  rw [add_comm] at h
  have late : u ≤ w := le_of_add_le_add_right (lag.trans h.le)
  have cover := inspect w t late h.symm stop
  have gap : w+267*j.s.high < t := by
    conv => rhs;rw [h]
    have nz : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) nz) _
  have monitor (k : ℕ) (loc : k < j.s.Q) : Watched j (pitch j o k) o w t := by
    obtain ⟨c,reads⟩ := cover.site (l:=k) (by unfold innerAddr;omega)
    have bound := (cover k loc).span
    refine ⟨?_,c,reads,bound⟩
    intro v first done
    have past := late.trans (le_self_add.trans first.le)
    obtain ⟨m,addr,_⟩ := row.live v ⟨past,done.trans stop⟩ k loc
    exact ⟨m,addr,c.lifetime (z':=⟨pitch j o k,t⟩) done
      (fun q time => (row.live q ⟨past.trans time.1,time.2.trans stop⟩ k loc).1.live)
      first le_rfl (reads v ⟨le_self_add.trans first.le,done⟩) bound⟩
  obtain ⟨left,right⟩ := skew j funds next (monitor i (by omega)) (monitor _ next) gap le_rfl
  dsimp only [tickAt,Rain.clock]
  intro above
  omega

theorem aligned (row : Studio j o u v₀ b) (funds : funded j.s)
    (inspect : Checkpoints j o u v₀) (late : 0 < l.val) :
    fine (a:=a) j o u v₀ l := by
  intro i site t here k _ born d h backward target
  have later : Rain.base j.s + 512*j.s.Q ≤ Rain.turn j.s l + k := by
    have bound := Nat.mul_le_mul_right (512*j.s.Q) late
    unfold Rain.turn Rain.width
    omega
  have lag := long a j row i site t here (by rw [born];exact later)
  have big : Rain.base j.s + 5 ≤ Rain.turn j.s l + k := by have := (stages j.s).1; omega
  cases d
  · have pos := backward rfl
    have lim : i-1+1 = i := by omega
    have step := pair a j row funds inspect (i-1) (by omega) t lag here.2
    rw [lim,born] at step
    exact (step (.inr big)).symm
  have step := pair a j row funds inspect i target t lag here.2
  rw [born] at step
  exact step (.inl big)

theorem two : TwoGoal := by
  intro g K a δ j o b u v₀ row funds inspect
  exact ⟨1,2,by decide,aligned (a:=a) row funds inspect (by decide),
    aligned (a:=a) row funds inspect (by decide)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass

