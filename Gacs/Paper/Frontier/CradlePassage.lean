module

public import Gacs.Paper.Frontier.CradleMarkLag

/-! All physical pitches cross all three ballot ranges, with no member, vacancy or colour break anywhere between the two dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}
open Nineteen

open Uniform.Live
variable {d : Bool}

theorem passage : PassageGoal := by
  intro p δ R o a u d r funds init near date warm full
  obtain ⟨n,ramp,minimal⟩ := pivot r warm full
  have last := ramp.2 n ⟨le_rfl,ramp.1⟩
  have lag : 1200*(r.s.Q:Time)*r.s.high < n :=
    markLag R funds init near (ramp.1.trans date) last
  have pos : 1 ≤ r.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper r.s.plan.R r.s.n from
      (scales_pos r.s.plan.large r.s.n).2.2)
  have units : (1:Time) ≤ r.s.Q := by
    exact_mod_cast (show 1 ≤ r.s.Q by have := (stages r.s).1;omega)
  have gap : 1200*r.s.high < n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le units) zero_le) lag
  cases n with
  | zero => simp at gap
  | succ k =>
    let t := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : t = v+1 := by simp [t,v]
    have earlier : v < t := by rw [tk];simp
    change 1200*r.s.high < t at gap
    let a₀ := t-400*r.s.high
    have back : a₀+400*r.s.high = t :=
      tsub_add_cancel_of_le (by (rify at gap pos ⊢;linarith only [gap,pos]))
    have floor : 2*r.s.high ≤ a₀ := by (rify at back gap pos ⊢;linarith only [back,gap,pos])
    have lag' : a₀+267*r.s.high < v := by (rify at tk back pos ⊢;linarith only [tk,back,pos])
    have window : t ≤ a₀ + reachSpan r.s := by
      apply back.ge.trans
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((by norm_num : (400:Time) ≤ 10000000).trans
          (le_mul_of_one_le_right zero_le units)) zero_le) _
    have survey := sight R near (ramp.1.trans date) floor window
    have below : ¬Mark r o v d (12000*r.s.Q) := stepBack ramp minimal
    have retreat := rollback r funds survey last
    have fee : 12000*r.s.Q ≤ lossJ r.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,earlier.trans_le ramp.1, floor.trans (le_self_add.trans lag'.le),
      ?_,fun i site => (full i site).2,?_⟩
    · intro i site
      by_contra! late
      apply below
      intro j edge
      obtain ⟨m,addr,col⟩ := (retreat v lag' earlier.le).1 j edge
      have spread := (retreat v lag' earlier.le).2 i site j edge
      refine ⟨⟨m.live,m.former,?_⟩,addr,col⟩
      change r.s.U-1 ≤ posAge r (pitch r o j) v + 12000*r.s.Q
      unfold Rain.base at late
      omega
    intro w range
    rcases le_total w t with early|late
    · exact (retreat _ (lag'.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 w ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

