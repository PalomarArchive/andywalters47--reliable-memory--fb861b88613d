module

public import Gacs.Paper.Frontier.CrossingMoves

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open Live.TailRails
variable {s : Level} {b : Bool} {d e : ℕ} {x y : Thread} {f : Fin 3 → Bool}

/-- Each value is needed only until its last possible read. In particular
installation can repeat after the original votes have been overwritten. -/
def track (s : Level) (b : Bool) (f : Fin 3 → Bool) (k : ℕ) (x : Thread) :=
  first s ≤ k ∧
  (k < installAt s → combined x b = f) ∧
  (tallyAt s < k → k < commitAt s → checks x b = f) ∧
  (installAt s < k → k < doneAt s → pulses x b = f) ∧
  (commitAt s < k → held x b = Live.elect f)

theorem original (b : Bool) (x : Thread) (start : first s ≤ d) (stop : d ≤ tallyAt s) :
    track s b (combined x b) d x := by
  have := relative s
  exact ⟨start,fun _ => rfl,by intros;omega,by intros;omega,by intros;omega⟩

theorem pushed (good : track s b f d x) (lower : d ≤ e) (upper : e ≤ d + 1)
    (valid : life s d b x y) : track s b f e y := by
  obtain ⟨started,mix,tally,install,last⟩ := good
  have size := (stages s).1
  have run := relative s
  have due : doneAt s = commitAt s + s.Q := rfl
  refine ⟨started.trans lower,?_⟩
  unfold life at valid
  split at valid
  · exact ⟨fun _ => valid.trans (mix (by omega)),by intros;omega,
      by intros;omega,by intros;omega⟩
  split at valid
  · have first := mix (by omega)
    exact ⟨fun _ => valid.1.trans first,fun _ _ => valid.2.trans first,
      by intros;omega,by intros;omega⟩
  split at valid
  · have second := tally (by omega) (by omega)
    exact ⟨by intros;omega,fun _ _ => valid.1.trans second,
      fun _ _ => valid.2.trans second,by intros;omega⟩
  split at valid
  · have third := install (by omega) (by omega)
    exact ⟨by intros;omega,by intros;omega,fun _ _ => valid.1.trans third,
      fun _ => valid.2.trans (congrArg Live.elect third)⟩
  exact ⟨by intros;omega,by intros;omega,by intros;omega,fun _ => valid.trans (last (by omega))⟩

/-- Induct after a single site's chosen snapshot. The old-state read
can precede the snapshot, but its value is the one still held at the
preceding local observation. No neighbor or common strip occurs here. -/
theorem localTrace (P : ℕ → Memory → Prop)
    (life : MemberRun j.A (point j o i) u t)
    (limit : ∀ v ∈ Set.Icc u t, heightAt j o i v < j.s.U-1)
    (seed : P (heightAt j o i u) (memory a j o i u))
    (step : ∀ v w, v ∈ Set.Ico u t → w ∈ Set.Icc u t → v < w →
      Ten.allowed j.M.L j.M.Tr (j.h (point j o i) v) (j.h (point j o i) w) →
      heightAt j o i w ≤ heightAt j o i v + 1 →
      P (heightAt j o i v) (memory a j o i v) →
      P (heightAt j o i w) (memory a j o i w)) :
    P (heightAt j o i t) (memory a j o i t) := by
  let site := point j o i
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite site site life.first
  have ok (n : ℕ) (lt : n ≤ grid.n) :
      P (heightAt j o i (grid.date n)) (memory a j o i (grid.date n)) := by
    induction n with
    | zero => rw [grid.first]; exact seed
    | succ n ih =>
      have le := Nat.le_of_succ_le lt
      specialize ih le
      by_cases same : j.h site (grid.date (n+1)) = j.h site (grid.date n)
      · unfold heightAt Ballot.ageAt memory
        rw [show j.h (point j o i) _ = _ from same]
        exact ih
      have tick := grid.strict n _ (Nat.lt_succ_self n) lt
      have old : grid.date n ∈ Set.Ico u t :=
        ⟨(grid.point le).1,tick.trans_le (grid.point lt).2.1⟩
      have new : grid.date (n+1) ∈ Set.Icc u t := ⟨(grid.point lt).1,(grid.point lt).2.1⟩
      obtain ⟨q,call,holds⟩ := PairGrid.active (A:=j.A) grid life lt same
      have auth : Ten.allowed j.M.L j.M.Tr (j.h site (grid.date n)) (j.h site (grid.date (n+1))) := by
        rw [←show j.h site q = j.h site (grid.date n) from holds]
        exact ⟨_,rfl,call.called⟩
      exact step _ _ old new tick auth ((ordinary_upper (j.pin_step life grid lt)).resolve_right
        (fun cut => (limit _ new).ne cut.2)) ih
  have result := ok grid.n le_rfl
  rwa [grid.last] at result

end
end Gacs.Paper.Frontier.WorkBand.Crossing
