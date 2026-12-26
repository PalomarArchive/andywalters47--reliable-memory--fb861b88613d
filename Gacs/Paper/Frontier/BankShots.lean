module

public import Gacs.Paper.Frontier.BankAct

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}

/-- A concrete interval on which every actual read services the indicated
per-address order. No separate clock, reader or choice of read dates. -/
def runs (o : ℤ) (lo hi : Time) (d e : ℕ) (f : ℕ → ℕ → Orders) :=
  ∀ i < j.s.Q, ∀ q v, lo < q → v ≤ hi → PhysicalRead j.A (point j o i) q v →
  d ≤ heightAt j o i q → heightAt j o i q < e →
    EffectAt a j o i q v (f (heightAt j o i q) i)

omit b in
theorem unchangedAt {p : Orders} (eff : EffectAt a j o i q v p)
    (ok : own k) (clear : clearAt p k) :
    plane j o v i k = plane j o q i k := by
  rw [eff k ok clear.1 clear.2.1,clear.2.2];rfl

def series (o : ℤ) (lo hi : Time) (d : ℕ) := Loading.Serving.trace j o (Caller.Field.moment a j o lo hi) d

variable {f : ℕ → ℕ → Orders} {job : Job}
include b

theorem steps (run : runs a j o lo hi d e f) (first : j.s.compute ≤ n)
    (last : n + 3*u ≤ Crossing.tallyAt j.s)
    (left : d ≤ n) (right : n + 3*u ≤ e)
    (safe : ∀ z < u, Pulse.safe j.s.Q (job z))
    (law : ∀ z < u, ∀ i w, n+3*z ≤ w → w < n+3*z+3 →
      f w i = if w=n+3*z+1 then job z i else {}) :
    Plays j.s.Q (series a j o lo hi n) 0 u job := by
  apply sampledShots (fullDeck b) (dates a j b) first last
  intro z hz
  refine ⟨safe z hz,?_⟩
  intro i on k ok q v l h call x y
  have a₀ := run i on q v l h call (by omega) (by omega)
  rw [law z hz i _ x y] at a₀
  by_cases atAge : heightAt j o i q = n+3*z+1
  · rw [ite_eq_left atAge] at a₀ ⊢
    have key := safe z hz i on
    rw [a₀ k ok key.1.1 (key.1.2.2 _)]
    by_cases idle : (job z i).action k = .keep
    · rw [idle];rfl
    have arg : inputs (insidePort j.s i) ((job z i).action k) :=
      Pulse.lift (key.2 k idle).2 (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
    exact Pulse.depends arg idle (observed a j b on l h call).localReads _ _
  rw [ite_eq_right atAge] at a₀ ⊢
  exact unchangedAt a j a₀ ok ⟨rfl,rfl,rfl⟩

theorem holdUntil (run : runs a j o lo hi d e f) (on : i < j.s.Q) (ok : own k)
    (first : j.s.compute ≤ n) (last : e ≤ Crossing.tallyAt j.s) (left : d ≤ n) (order : n ≤ e)
    (law : ∀ w, n ≤ w → w < e → clearAt (f w i) k) :
    row a j o lo hi e i k = row a j o lo hi n i k := by
  apply retained a j b on ok first last order
  intro q v l h c x y
  exact unchangedAt a j (run i on _ _ l h c (left.trans x) y) ok (law _ x y)

end
end Gacs.Paper.Frontier.WorkBand.Banks
