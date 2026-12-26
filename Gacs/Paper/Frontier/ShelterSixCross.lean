module

public import Gacs.Paper.Frontier.ShelterSixDistance

/-! Generalize RecoverDates.actualDates to a proper interval. The
first and last ages are physical bounds on the actual strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
namespace Six
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

theorem cuts {o : ℤ} {lo hi : Time} {l u : ℕ} (b : Serving.Deck j o lo hi i l)
    (late : ∀ q < j.s.Q, u < heightAt j o q hi) :
    ∃ c, Serving.Bounded j o lo hi c l u := by
  let P := fun i d t => t ∈ Set.Icc lo hi ∧ heightAt j o i t = d ∧
    ∃ q, lo < q ∧ PhysicalRead j.A (point j o i) q t ∧ heightAt j o i q + 1 = d
  refine ⟨fun i d => if h : ∃ t, P i d t then h.choose else lo, ⟨?_⟩⟩
  intro i on d left right
  have low : heightAt j o i lo < d-1 := by
    have := b.small on
    omega
  have high := late i on
  let x := point j o i
  have life : MemberRun j.A x lo hi := Ballot.column b.strip on b.time
  obtain ⟨q,v,l,r,call,pre,post,_⟩ := sourceAt life
    (Ballot.notCut b.strip on b.time) (d-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro g i l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩) low ((Nat.sub_le d _).trans_lt (right.trans_lt high))
  have h : ∃ t, P i d t :=
    ⟨v,⟨(l.trans call.before).le,r⟩,post.trans (by omega),q,l,call,
      (congrArg Nat.succ pre).trans (by omega)⟩
  rw [dite_eq_left h]
  exact h.choose_spec


theorem duration (z : Ascent e i t) (p : Pitches e i t r a b) :
    a + j.s.high ≤ b := by
  have enough : start j.s r + 124000002 < stop j.s r := by
    have size := z.core.size
    have fee : 120*j.s.Q + 81*j.s.Q ≤ (localVisit j.s 0).passCost := by
      unfold Visit.passCost Visit.gap localVisit
      dsimp only
      omega
    unfold start active stop untilEnd first
    rw [show (localVisit j.s 0).gap = 120*j.s.Q from rfl]
    omega
  have span := Gate.distant z p.enter p.exit enough
  exact le_trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 62000000)) _) span.le

theorem deck {o : ℤ} {lo hi : Time} {l : ℕ}
    (strip : j.RimStrip o lo hi i) (paid : 400000000 ≤ j.s.plan.R)
    (time : lo + j.s.high ≤ hi)
    (small : ∀ q < j.s.Q, heightAt j o q lo + 7000 < l) : Serving.Deck j o lo hi i l := by
  refine ⟨strip,paid,time,fun {_} on => small _ on,?_⟩
  intro q w on after before activeAt
  by_contra! short
  have life := Ballot.column strip on time
  have near : w ≤ lo + ((2820:ℕ):Time) * j.s.high := by rw [Nat.cast_ofNat]; exact short
  have limit := j.body_drift (life.during le_rfl after before) near
    (fun u d => Ballot.notCut strip on time u ⟨d.1,d.2.trans before⟩)
  have := small q on
  change heightAt j o q w ≤ heightAt j o q lo + 2*2820 + 2 at limit
  omega
#print axioms deck

end Six
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
