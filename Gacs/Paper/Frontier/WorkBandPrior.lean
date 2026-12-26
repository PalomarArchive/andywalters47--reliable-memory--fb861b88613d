module

public import Gacs.Paper.Frontier.WorkBandRelay

/-! §19.5. Backtrace an arbitrary letter in Compute. A full ordinary
body gives a previous input in the body, on either side of a stall.
The age can have advanced by at most one at that write. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Passage
variable (b : Passage j o lo hi pivot r)
include b

theorem previous (on : i < j.s.Q) (start : lo ≤ t) (last : t ≤ hi)
    (high : heightAt j o i lo + 7 ≤ heightAt j o i t) :
    ∃ u, lo ≤ u ∧ u ≤ t ∧ Gap15.producedAt j.A (point j o i) u t ∧
      heightAt j o i t ≤ heightAt j o i u + 1 := by
  let y := point j o i
  have life : MemberRun j.A y lo hi := b.run on
  have deep : lo + 2*j.M.P.upper ≤ t := by
    by_contra! short
    have l := b.drift on (k:=2) le_rfl start last (by rw [Nat.cast_ofNat];exact short.le)
    omega
  have prev : lo+j.M.P.upper ≤ t := by rw [two_mul,←add_assoc] at deep;exact le_self_add.trans deep
  have up : Fourteen.up j.M j.h y t := fun _ l h =>
    life.run.occupied _ (le_of_add_le_add_right (prev.trans h)) (l.trans last)
  have guard : Fourteen.observed j.M j.h y t := fun k l h =>
    life.tests k ⟨le_of_add_le_add_right (prev.trans h.le),l.trans last⟩
  obtain ⟨u,earlier,near,call⟩ := Fourteen.last_read j.ground.tests j.ground.regular.right
    j.ground.regular.finite up guard (le_add_self.trans prev)
  have l : lo ≤ u := le_of_add_le_add_right (deep.trans near.le)
  have h : u ≤ t := le_self_add.trans earlier
  have step := j.unit_on (j.physical (atTime j.h u) y _ call)
    (life.live _ ⟨l,h.trans last⟩) (life.live _ ⟨start,last⟩)
  exact ⟨u,l,h,call,(ordinary_upper step).resolve_right fun rev =>
    (Ballot.notCut b.strip on b.time t ⟨start,last⟩).ne rev.2⟩

theorem registers (on : i < j.s.Q) (start : lo ≤ t) (last : t ≤ hi)
    (high : heightAt j o i lo + 7 ≤ heightAt j o i t) :
    priorCell D.toTower j.n (j.h (point j o i) t) := by
  obtain ⟨u,l,h,call,_⟩ := b.previous on start last high
  exact ⟨_,(b.identified on ⟨l,h.trans last⟩).1,call⟩

end Passage

namespace Stretch
variable (b : Stretch j o lo hi pivot)
include b
theorem previous (on : i < j.s.Q) (start : lo ≤ t) (last : t ≤ hi)
    (high : j.s.compute ≤ heightAt j o i t) :
    ∃ u, lo ≤ u ∧ u ≤ t ∧ Gap15.producedAt j.A (point j o i) u t ∧
      heightAt j o i t ≤ heightAt j o i u + 1 := by
  have small := b.small on
  have h := compute j.s b.room
  have := (stages j.s).1
  exact (b.passage 0).previous on start last (by omega)
end Stretch

end
end Gacs.Paper.Frontier.WorkBand
