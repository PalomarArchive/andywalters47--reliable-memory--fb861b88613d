module

public import Gacs.Paper.S17.OldEnds

/-! 17.2 → retention and addressing. An actual first receipt supplies its earlier adjacent donor and the matched observations to the settled date. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

variable {i : ℕ} {u v : Time}

/-- A first entry into the opening cannot have arrived from
outside the colony. At a true end this uses only the address
of the very first entrance. -/
theorem receipt (reserve : Gap15.funded z.j.s)
    (age : z.youngThrough) (origin : z.firstAddress) (grants : z.grantRead)
    (past : z.recoveryPast) (inside : ¬z.survivesAt i)
    (en : z.begins i u) (l : u ≤ v) (e : v ≤ z.readyBy) :
    z.here i v ∧ ∃ k, k < z.j.s.Q ∧ z.here k v ∧
      (z.idAt k v = k → z.idAt i v = i) ∧ ∃ w, z.a ≤ w ∧ w < u ∧ z.here k w := by
  have gap : z.r.L ≤ i ∧ i < z.r.R := by unfold survivesAt at inside; omega
  have iq := gap.2.trans_le z.r.inside
  have tests := z.warm_column past iq
  obtain ⟨j,w,aw,wu,donor,act,room,_⟩ := en.before (z.j.protocol reserve)
    z.j.ground tests (l.trans e) (age i gap.1 gap.2)
  change innerAddr z.j.s (z.idAt i u + sign j) at room
  cases j with
  | false =>
    cases i with
    | zero =>
      rw [origin 0 iq (.inl rfl) u (l.trans e) (.inr en)] at room
      norm_num [innerAddr,sign] at room
    | succ k =>
      have obs := (grants k iq u (l.trans e) (.inr act) v l (.inl e)).ends
      refine ⟨obs.that.1,k,by omega,obs.this.1,?_,w,aw,wu,?_⟩
      · intro h
        have pos : z.idAt (k+1) v = z.idAt k v + sign true := obs.next
        rw [pos,h]
        simp [sign]
      unfold site at donor
      rw [prior_site] at donor
      exact donor
  | true =>
    have kq : i+1 < z.j.s.Q := by
      by_contra! h
      rw [origin i iq (.inr (by omega)) u (l.trans e) (.inr en)] at room
      simp only [innerAddr,sign,ite_true] at room
      omega
    have obs := (grants i kq u (l.trans e) (.inl act) v l (.inl e)).ends
    refine ⟨obs.this.1,i+1,kq,obs.that.1,?_,w,aw,wu,?_⟩
    · intro h
      have pos : z.idAt (i+1) v = z.idAt i v + sign true := obs.next
      rw [h] at pos
      simp only [sign,ite_true] at pos
      omega
    unfold site at donor
    rw [forward_site] at donor
    exact donor

/-- An observed occupant at any later date has a first entrance
if its site was originally in the opening. -/
theorem entry_before (removed : z.removed) (inside : ¬z.survivesAt i)
    (l : z.a ≤ v) (m : z.here i v) : ∃ u, u ≤ v ∧ z.begins i u := by
  unfold survivesAt at inside
  obtain ⟨u,au,uv,sw,live,old⟩ := firstExit (x:=z.site i)
    (P:=fun y => (z.j.A.F y).kind ≠ .member) z.j.ground.regular.right
    z.j.ground.regular.finite l (removed i (by omega) (by omega)) (not_not.mpr m)
  exact ⟨u,uv,au,sw,not_not.mp live,old⟩

/-- The two physical writer obligations already keep all
non-singleton old members and every first grant alive. -/
theorem hold (reserve : Gap15.funded z.j.s)
    (removed : z.removed) (age : z.youngThrough) (one : z.singleLife) (origin : z.firstAddress)
    (old : z.edgeRead) (grants : z.grantRead) (past : z.recoveryPast) : z.keptThrough := by
  intro i iq u au _ m v uv vb
  by_cases out : z.survivesAt i
  · exact z.standing old one iq out (au.trans uv) vb
  obtain ⟨w,wu,en⟩ := z.entry_before removed out au m
  exact (z.receipt reserve age origin grants past out en (wu.trans uv) vb).1

end Window
end
end Gacs.Paper.Frontier
