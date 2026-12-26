module

public import Gacs.Paper.Frontier.TraverseStamp

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B

/-- A late true birth needs a bounded lookback on the incoming
port only. The donor may be older than the protected window. -/
theorem reserve (sw : switch j.h x b) (late : H < a) (buf : a+H ≤ b) (g : paid j x a t)
    (fresh : Control.firstRead (j.data x b))
    (k : b ≤ t) (u : t ≤ b+29*j.M.P.upper) :
    j.fundedAt x b t (Stage.Raid.young (j:=j)) := by
  apply pay_calls _ k (fun _ l e => g.site ⟨le_self_add.trans (buf.trans l.le),e⟩) (Or.inl ⟨rfl,fresh⟩)
  · rintro _ w (⟨_,a⟩|⟨a,_⟩)
    · rw [a.1]; decide
    exact a.1.1
  intro v _ vt _ w wv _ after act n pay old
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
      obtain ⟨u,_,_,prev⟩ := priorEffect (j:=j) late
        (buf.trans (after sw).le)
        (fun _ d => g _ (le_trans near (by omega)) _ ⟨d.1,d.2.trans (wv.le.trans vt)⟩)
        seen (fun h => Kind.noConfusion (h.1.symm.trans don))
      exact prev.bidRoom don wish
    have y := act.directedStart e src
    exact ⟨y.1.weaken (Nat.sub_le ..),y.2⟩
  rw [show 48-n = 48-(n+1)+1 from by omega] at p₀
  exact act.keeps_germ h p₀ (by omega)
theorem service (sw : switch j.h x b) (late : H < a) (buf : a+H ≤ b) (g : paid j x a t)
    (fresh : Control.firstRead (j.data x b)) (u : t ≤ b+29*j.M.P.upper) :
    IntervalChecks j.M j.h x b t := by
  refine ⟨j.ok.2,j.ground.regular.right,j.ground.regular.finite,?_,
    fun _ l vt => g.site ⟨le_self_add.trans (buf.trans l),vt⟩⟩
  intro v bv vt
  obtain ⟨_,_,o,_⟩ := reserve sw late buf
    (g.sub le_rfl vt) fresh bv (vt.trans u)
  apply (p.present j.n _).mpr
  rcases o with ⟨_,e⟩|⟨r,_⟩
  · change (j.data x v).kind ≠ .vac
    rw [e.1]; decide
  exact r.1.1

/-- The open-side clock of an actual first occupant is visible by call 17. -/
theorem face {i : Bool} (late : H < a) (buf : a+H ≤ b) (g : paid j x a t)
    (fresh : Control.firstRead (j.data x b)) (sw : switch j.h x b)
    (u : t ≤ b+29*j.M.P.upper) (k : b+17*j.M.P.upper ≤ t)
    (ready : cooldown j.issuer (j.h x b) i = creatingDelay)
    (free : ∀ v, b ≤ v → v ≤ t → ¬∃ y, Ten.neighbor j.M.L j.M.B (atTime j.h v) x i y) :
    j.calling x i t := by
  have run := service sw late buf g fresh u
  refine ⟨?_,short_call j.issuer i run sw ready free k⟩
  have due : b+j.M.P.upper ≤ t :=
    (show b+j.M.P.upper ≤ b+17*j.M.P.upper from by
      rw [←NNReal.coe_le_coe]; push_cast; linarith [NNReal.coe_nonneg j.M.P.upper]).trans k
  obtain ⟨_,_,o,z⟩ := reserve sw late buf g fresh (le_self_add.trans due) u
  rcases o with ⟨e,_⟩|⟨r,_⟩
  · obtain ⟨v,bv,vt,s,_⟩ := next_read run sw le_rfl due
    exact (z e _ bv (vt.trans due) s).elim
  exact j.ground.letters _ r.1


end Traverse

end
end Gacs.Paper.Frontier
