module

public import Gacs.Paper.Frontier.Prelude
public import Gacs.Paper.Control.Inheritance

/-! G → §21.4. A single charged read, or the last vacant-site birth. The physical observation can precede the requested cutoff. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r t u v : Time}

/-- One body of displacement. The source is sampled within the
already certified lookback, so a donor need not survive until r. -/
def stroke (j : Stage p d) (x : ℤ) (r v : Time) :=
  ∃ y u, |y-x| ≤ (j.M.B:ℤ) ∧ recent p.base.plan j.n r u ∧
    j.present y u ∧ j.hue (j.h y u) = j.hue (j.h x v)

/-- One sixth of an upper period is no more than the minimum
observation lag. This includes the extreme dwell ratio of 3/2. -/
theorem read_by_cut (q : t ≤ r+readSlice p.base.plan j.n)
    (e : u+j.M.P.lower/4 ≤ t) : u ≤ r := by
  have k : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  change t ≤ r+j.M.P.upper/6 at q
  rw [←NNReal.coe_le_coe] at k q e ⊢
  push_cast at *
  linarith

theorem short_memory (q : u ≤ r) (a : r < u+j.M.P.upper) :
    recent p.base.plan j.n r u := by
  refine ⟨q,a.trans_le (add_le_add_right ?_ _)⟩
  change j.M.P.upper ≤ (Twelve.span₀+2:Time)*j.M.P.upper
  exact le_mul_of_one_le_left zero_le (by norm_num [Twelve.span₀])

/-- Until the first bottom tick every site still carries its
initial occupied letter. Hence an early empty predecessor is
impossible even though the date0 test starts later. -/
theorem bottom_occupied (low : j.n = 0) (h : u < j.M.P.upper) : j.present x u := by
  rcases j with ⟨m,n,w,k,e⟩
  change n = 0 at low
  subst n
  change u < (↑(1:ℕ) : Time) at h
  change (Ten.rows p.base.tr w ⌊u⌋₊ x).2 ≠ true
  rw [Nat.floor_eq_zero.mpr (by simpa using h)]
  exact Bool.false_ne_true

/-- Every recent occupied endpoint either has a one-body source
at the cutoff or was born after the cutoff under the newborn test. -/
theorem source_or_birth (past : j.n = 0 ∨ j.M.P.upper ≤ r)
    (order : r ≤ v) (q : v ≤ r+readSlice p.base.plan j.n)
    (test : ∀ t, r < t → t ≤ v → Fourteen.guard j.M j.h x t true)
    (here : j.present x v) :
    j.stroke x r v ∨ ∃ t, r < t ∧ t ≤ v ∧ j.M.P.upper < t ∧
      j.h x v = j.h x t ∧ Ten.birth j.M.L j.h x t := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨t,tv,tick,eq,last⟩ := latest reg.right reg.finite x v
  by_cases a : r < t
  · obtain ⟨b,stamp,next,_⟩ := prior reg.finite (zero_le.trans_lt a) tick
    have live : j.present x t := by unfold present at *; rwa [←eq]
    by_cases pre : j.present x b
    · obtain ⟨u,_,lag,time,old,call⟩ :=
        observation j.ok.2 reg.right reg.finite stamp next pre (test t a tv)
      change j.h x u = j.h x b at old
      have p₀ : j.present x u := by unfold present at *; rwa [old]
      have before := read_by_cut (tv.trans q) lag
      have recent := short_memory before (a.trans time)
      have f : Control.Follows (j.inputAt x u) (j.data x t) := j.physical _ _ _ call
      rcases f.inherits ((p.present j.n _).mp p₀) ((p.present j.n _).mp live) with h|⟨i,adj,h⟩
      · left
        refine ⟨x,u,by simp,recent,p₀,?_⟩
        rw [eq]
        exact h.symm
      obtain ⟨k,w⟩ := nearby (j:=j) (x:=x) (t:=u) adj
      rw [w] at h
      left
      refine ⟨_,u,?_,recent,k,?_⟩
      · exact (stepLength (j:=j) (x:=x) (l:=i)).le
      rw [eq]
      exact h.symm
    right
    have late : j.M.P.upper < t := by
      rcases past with n|l
      · exact lt_of_not_ge fun small => pre (bottom_occupied n (next.1.trans_le small))
      exact l.trans_lt a
    exact ⟨t,a,tv,late,eq,live,_,⟨b,next.1,fun _ l k => throughout reg.right next l.le k⟩,pre⟩
  left
  have same : j.h x v = j.h x r := by
    by_contra diff
    obtain ⟨z,l,k,g⟩ := change_between reg.right order diff
    exact a (l.trans_le (last _ k g))
  have h := short_memory (j:=j) (u:=r) (r:=r) le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  refine ⟨x,r,by simp,h,?_,by rw [same]⟩
  unfold present at *
  rwa [←same]

end Stage
end
end Gacs.Paper.Frontier
