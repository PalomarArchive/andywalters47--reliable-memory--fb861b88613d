module

public import Gacs.Paper.Frontier.WorkBandPublish

/-! §§8.11,19.5. In each two-dwell window, first locate the last
physical switch and then its own earlier read. Both are in the window
and every interior pitch is in Interpret. This pays the interpreter's
whole service bill without a bound on the speed of the upper colony. -/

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

variable {width d a b T : ℕ}
namespace Pass
variable {context : Prop} (g : Pass j o lo hi pivot r context)
include g

theorem served (fit : width < j.s.Q) (gap : (a:Time)+2*j.s.high ≤ b)
    (endAt : b ≤ g.stop) (short : (g.stop:Time) ≤ (a:Time) + (j.s.Q:Time)*j.s.high) :
    visits D.toTower j.n g.rows width a b := by
  intro x inner
  let y := point j o x.toNat
  have on : x.toNat < j.s.Q := by unfold Uniform.inner at inner;omega
  have life : MemberRun j.A y lo hi := g.passage.run on
  have first : lo ≤ (a:Time) := le_of_add_le_add_right (g.enough.le.trans short)
  have prev : lo + j.M.P.upper ≤ b := by
    rw [two_mul,←add_assoc] at gap
    exact (add_le_add_left first _).trans (le_self_add.trans gap)
  have last : (b:Time) ≤ hi := (Nat.cast_le.mpr endAt).trans g.done.ends
  have up : Fourteen.up j.M j.h y b := fun t l h =>
    life.run.occupied _ (le_of_add_le_add_right (prev.trans h)) (l.trans last)
  have guard : Fourteen.observed j.M j.h y b := fun t l h =>
    life.tests t ⟨le_of_add_le_add_right (prev.trans h.le),l.trans last⟩
  obtain ⟨v,vb,near,sw⟩ := Fourteen.last_switch j.ground.tests up guard (le_add_self.trans prev)
  have high : (a:Time)+j.s.high < v := by
    rw [two_mul,←add_assoc] at gap
    exact lt_of_add_lt_add_right (gap.trans_lt near)
  obtain ⟨u,act⟩ := life.read_switch ((first.trans le_self_add).trans_lt high) (vb.trans last) sw
  have lower : (a:Time) < u := lt_of_add_lt_add_right (high.trans act.short)
  have uv := act.before
  have pos : 0 < v := zero_le.trans_lt uv
  obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
  obtain _|k := m
  · exact (pos.ne (Nat.cast_zero).symm).elim
  have ub := uv.le.trans vb
  have toStop := ub.trans (Nat.cast_le.mpr endAt)
  have enough := g.overlap on (first.trans lower.le)
    (short.trans (add_le_add_left lower.le _)) toStop
  have born := g.loaded on (first.trans lower.le) (ub.trans last)
    ((Nat.lt_succ_self _).trans enough)
  have later : g.boot x.toNat ≤ k := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (born.trans_lt uv))
  have paid : k+1 ≤ b := Nat.cast_le.mp vb
  refine ⟨k,⌊u⌋₊,(Nat.le_floor_iff zero_le).mpr lower.le,paid,
    g.posted fit on later ((paid.trans endAt).trans g.extendTo) act,?_⟩
  rw [g.shown born (toStop.trans (Nat.cast_le.mpr g.extendTo))]
  exact (g.control on born toStop).2.mpr enough

def scale (s : Level) := Eleven.upper s.plan.R s.n

omit g in
theorem high_eq (s : Level) : (scale s:Time) = s.high := rfl

def mark (k : ℕ) := g.stop-j.s.Q*scale j.s + 2*k*scale j.s

theorem marks (fit : width < j.s.Q) (pay : 3*T ≤ j.s.Q) :
    g.mark T ≤ g.stop ∧ ∀ k < T, g.mark k ≤ g.mark (k+1) ∧
      visits D.toTower j.n g.rows width (g.mark k) (g.mark (k+1)) := by
  have bound : j.s.Q*scale j.s ≤ g.stop := (Nat.cast_le (α:=Time)).mp (by
    rw [Nat.cast_mul,high_eq]
    exact le_add_self.trans g.enough.le)
  have due (m : ℕ) (h : m ≤ T) : g.mark m ≤ g.stop := by
    have := Nat.mul_le_mul_right (scale j.s) (show 2*m ≤ j.s.Q by omega)
    unfold mark
    omega
  refine ⟨due _ le_rfl,?_⟩
  intro k l
  have plus : g.mark (k+1) = g.mark k + 2*scale j.s := by
    unfold mark
    ring
  refine ⟨by rw [plus];exact le_self_add, g.served fit ?_ (due _ l) ?_⟩
  · rw [plus,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,high_eq]
  rw [←high_eq,←Nat.cast_mul,←Nat.cast_add]
  apply Nat.cast_le.mpr
  unfold mark
  omega

end Pass
end
end Gacs.Paper.Frontier.WorkBand
