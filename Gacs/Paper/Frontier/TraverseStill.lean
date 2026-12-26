module

public import Gacs.Paper.Frontier.TraverseAwake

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
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)

/-- Short persistence from a reserve at an arbitrary observation.
An update may already be in flight at the left endpoint. -/
theorem still (r : Control.reserve (j.data x b) 48)
    (bt : b ≤ t) (short : t ≤ b+25*H)
    (safe : ∀ u, b < u → u ≤ t → Fourteen.guard j.M j.h x u true)
    (gap : ∀ u, b < u+H → u ≤ t →
      ((j.inputAt x u).center.2.kind = .member →
        ¬Seventeen.moves (pulseRead (j.inputAt x u)) (j.data x u).depth)) :
    (j.data x t).kind.live ∧ (j.data x t).kind = (j.data x b).kind := by
  let P (n : ℕ) (d : D j.s) :=
    Control.reserve d (48-n) ∧ d.kind = (j.data x b).kind
  have h : j.fundedAt x b t P := by
    apply pay_calls P bt safe ⟨r,rfl⟩ (fun _ _ g => g.1.1.1)
    intro v bv vt _ w wv lag _ act n pay old
    have step : n+1 < 40 := budget40 (vt.trans short) (by push_cast; exact pay)
    have z := old.1
    rw [show 48-n = 48-(n+1)+1 by omega] at z
    have d := act.spend z (by omega) (gap _ (bv.trans lag) (wv.le.trans vt))
    exact ⟨d.1,d.2.trans old.2⟩
  obtain ⟨_,_,h,_⟩ := h
  exact ⟨h.1.1,h.2⟩

theorem vacantNoMove (empty : ¬j.present (Ten.shift x i B₀) t) :
    ¬Seventeen.moves (pulseRead (j.inputAt x t)) (j.data x t).depth :=
  Control.no_correction (i:=j.inputAt x t) (j:=i) fun adj => (empty (nearby (j:=j) adj).1).elim

/-- If no sufficient visible stretch is allowed, the first latent
observation persists until five dwells before the deadline. -/
theorem latentTail (wide : Gap15.funded j.s) (late : H < a)
    (g : paid j x a t) (run : ∀ u ∈ Set.Icc a t, j.present x u)
    (no : ¬encounter j x i a t) (early : a+612*H ≤ b)
    (day : b ≤ u) (endAt : u+5*H ≤ t) (dark : (j.data x b).kind = .latent) :
    (j.data x u).kind = .latent := by
  have ut : u ≤ t := le_self_add.trans endAt
  have buf : a+H+H ≤ b := by
    refine le_trans ?_ early
    rw [←NNReal.coe_le_coe]
    push_cast;linarith [NNReal.coe_nonneg H]
  have ab : a ≤ b := le_self_add.trans (le_self_add.trans buf)
  let P := fun (_ : ℕ) (d : D j.s) => d.kind = .latent
  suffices j.fundedAt x b u P by obtain ⟨_,_,h,_⟩ := this; exact h
  apply pay_calls P day (fun _ h l => g.site ⟨ab.trans h.le,l.trans ut⟩) dark
  · intro _ d k
    change d.kind = .latent at k
    rw [k]; decide
  intro v bv vu _ w wv lag _ act _ _ old
  have vt := vu.trans ut
  have aw := le_of_add_le_add_right (buf.trans (bv.trans lag).le)
  by_contra off
  have hv : (j.data x v).kind.live :=
    ⟨(p.present j.n _).mp (run _ ⟨ab.trans bv.le,vt⟩),off⟩
  have ready : Control.reserve (j.data x v) 48 := by
    apply reserveStart act old hv wide
    intro orient adj don wish
    obtain ⟨seen,eq⟩ := nearby adj
    rw [eq] at don wish ⊢
    have near : |Ten.shift x orient B₀-x| ≤ 3*(B₀:ℤ) := by
      cases orient <;> simp [Ten.shift] <;> omega
    obtain ⟨_,_,_,prev⟩ := priorEffect late aw
      (fun _ d => g _ near _ ⟨d.1,d.2.trans (wv.le.trans vt)⟩)
      seen (fun h => Kind.noConfusion (h.1.symm.trans don))
    exact prev.bidRoom don wish
  apply no (prolonged g run (early.trans bv.le) ((add_le_add_left vu _).trans endAt) ?_)
  intro q vq bound
  have qt : q ≤ t := bound.trans ((add_le_add_left vu _).trans endAt)
  refine (still ready vq (bound.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    (fun _ k l => g.site ⟨ab.trans (bv.trans k).le,l.trans qt⟩) ?_).1
  intro r vr rq _
  have ar : a ≤ r := le_of_add_le_add_right ((le_self_add.trans buf).trans (bv.trans vr).le)
  have date := And.intro ar (rq.trans qt)
  have pos : (0:ℤ) < B₀ := by exact_mod_cast j.M.width
  exact vacantNoMove (i:=i) (deny no date (run _ date) (frontNear (j:=j) (by simpa using pos)))

end Traverse

end
end Gacs.Paper.Frontier
