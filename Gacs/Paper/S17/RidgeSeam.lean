module

public import Gacs.Paper.S17.RidgeReady
public import Gacs.Paper.Gap15.ParentGlue

/-! §17.2. Every contact between actual opened columns persists until a death. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- A real observation of the two columns appears on the exact
common grid. No switch at the observation itself is needed. -/
theorem recorded (g : PairGrid j.A.h x y a b) (left : MemberRun j.A x a b)
    (when₀ : u ∈ Set.Icc a b) :
    ∃ k ≤ g.n, j.markAt x (g.date k) = j.markAt x u ∧ j.markAt y (g.date k) = j.markAt y u := by
  rcases when₀.2.eq_or_lt with z|z
  · exact ⟨g.n,le_rfl,by rw [g.last,z],by rw [g.last,z]⟩
  have z₀ : 0 < g.n := by
    by_contra! bad
    have eq := g.last
    rw [Nat.eq_zero_of_le_zero bad,g.first] at eq
    exact z.not_ge (eq ▸ when₀.1)
  have late : u < g.date (g.n-1+1) := by rw [Nat.sub_add_cancel z₀,g.last]; exact z
  obtain ⟨k,l,d,h⟩ := g.floor when₀.1 late
  have kn : k < g.n := by omega
  have l₀ := left.ground.regular
  have p₁ := g.seen l₀.right l₀.finite kn d h
  have p₂ := g.swap.seen l₀.right l₀.finite kn d h
  simp only [PairGrid.swap] at p₂
  unfold markAt
  exact ⟨k,kn.le,by rw [p₁],by rw [p₂]⟩

/-- One matched read, however late, determines the addresses and
colors of the entire uninterrupted pair. -/
theorem side_frame (g : PairGrid j.A.h x y a b)
    (fund : funded j.s) (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (hit : k ≤ g.n)
    (seen : siblings (j.markAt x (g.date k)).toCell (j.markAt y (g.date k)).toCell r)
    (hn : n ≤ g.n) :
    Matched (j.markAt x (g.date n)).toCell (j.markAt y (g.date n)).toCell r := by
  have t := g.point hit
  have l := g.point hn
  have w := j.open_match (left.live _ ⟨t.1,t.2.1⟩) (right.live _ ⟨t.1,t.2.1⟩) seen
  refine ⟨j.registered (left.live _ ⟨l.1,l.2.1⟩),j.registered (right.live _ ⟨l.1,l.2.1⟩),?_,?_⟩
  · have next := w.next
    rw [j.stored fund left t.1 t.2.1,j.stored fund right t.1 t.2.1] at next
    rw [j.stored fund left l.1 l.2.1,j.stored fund right l.1 l.2.1]
    exact next
  exact (j.earlier_bit g left j.retained hn).trans ((j.earlier_bit g left j.retained hit).symm.trans
    (w.fit.trans ((j.earlier_bit g.swap right j.retained hit).trans
      (j.earlier_bit g.swap right j.retained hn).symm)))

/-- A seam that made true contact cannot separate while both old and
new members remain. This includes unmatched prior observations. -/
theorem joined_until (fund : funded j.s)
    (left : MemberRun j.A x a b) (right : MemberRun j.A (near j.A x r) a b)
    (ox : j.outstanding x r a b) (oy : j.outstanding (near j.A x r) (!r) a b)
    (wx : j.OpeningClock x r a b) (wy : j.OpeningClock (near j.A x r) (!r) a b)
    (time : u ∈ Set.Icc a b) (seen : j.contact x r u) : j.contact x r b := by
  let y := near j.A x r
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x y left.first
  obtain ⟨k,hk,a₁,a₂⟩ := recorded g left time
  have contact : siblings (j.markAt x (g.date k)).toCell (j.markAt y (g.date k)).toCell r := by
    rw [a₁,a₂]
    exact seen
  have frm (n) (d : n ≤ g.n) := side_frame g fund left right hk contact d
  have hue : (j.markAt x a).color = (j.markAt y a).color := by
    have h := (frm 0 (Nat.zero_le _)).fit
    rw [g.first] at h
    exact h
  have old := j.checked_at g (r:=r) rfl fund left right ox j.retained hue
  have rev := j.checked_at g.swap (r:=!r) (back_site _ _ _) fund right left oy j.retained hue.symm
  have start := warm_open g (r:=r) rfl left right frm wx ox
  have tail := warm_open g.swap (r:=!r) (back_site _ _ _) right left
    (fun i w => reversed (frm i w)) wy oy
  have now := Seam.after_meeting old rev frm start tail hk contact
  rw [g.last] at now
  exact now

end Stage

end
end Gacs.Paper.Frontier
