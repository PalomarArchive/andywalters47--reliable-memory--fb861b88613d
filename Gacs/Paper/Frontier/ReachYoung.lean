module

public import Gacs.Paper.Frontier.ReachBid

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Reach
open Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {b t : Time}

/-- All observations in the three columns used by a direct landing. -/
def screened (j : Stage p d) (x : ℤ) (t : Time) :=
  ∀ z, |z-x| ≤ (j.M.B:ℤ) → ∀ r ≤ t, Fourteen.guard j.M j.h z r true

theorem here (g : screened j x t) : ∀ v ≤ t, Fourteen.guard j.M j.h x v true :=
  g _ (by simp)

/-- The first germ has room for this entire short race. A growth
offer is charged against the actual bidder rather than a hypothetical
adjacent old germ that made no active order. -/
theorem reserve (init : j.startBirth) (g : screened j x t)
    (fresh : Control.firstRead (j.data x b))
    (k : b ≤ t) (u : t ≤ b+29*j.M.P.upper) :
    j.fundedAt x b t (Stage.Raid.young (j:=j)) := by
  apply pay_calls _ k (fun _ _ e => here g _ e) (Or.inl ⟨rfl,fresh⟩)
  · rintro _ w (⟨_,a⟩|⟨a,_⟩)
    · rw [a.1]; decide
    exact a.1.1
  intro v _ vt _ w wv _ _ a n pay old
  have r : n+1 < 45 := budget45 (vt.trans u) (by push_cast; exact pay)
  right
  rcases old with ⟨_,e⟩|⟨p₀,h⟩
  · have src (i : Bool) (adj : (j.inputAt x w).adjacent i)
        (don : ((j.inputAt x w).side i).2.kind = .germ)
        (wish : ((j.inputAt x w).side i).2.repair.wish (!i) = .germ) :
        ((j.inputAt x w).side i).2.core.val.age.val + 48 < j.s.U := by
      obtain ⟨seen,eq⟩ := nearby adj
      rw [eq] at don wish ⊢
      have near : |Ten.shift x i j.M.B-x| ≤ (j.M.B:ℤ) := by
        cases i <;> simp [Ten.shift]
      exact bidRoom init (fun _ rw => g _ near _ (rw.trans (wv.le.trans vt))) seen don wish
    have y := a.directedStart e src
    exact ⟨y.1.weaken (Nat.sub_le ..),y.2⟩
  rw [show 48-n = 48-(n+1)+1 from by omega] at p₀
  exact a.keeps_germ h p₀ (by omega)

end Reach

end
end Gacs.Paper.Frontier
