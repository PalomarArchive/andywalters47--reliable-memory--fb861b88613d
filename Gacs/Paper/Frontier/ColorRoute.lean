module

public import Gacs.Paper.Frontier.Stroke
public import Gacs.Paper.Frontier.Dye

/-! G → E. Derive the local §21.4 color path from the guarded physical updates, including an arm born in the read interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r t u v : Time}

/-- An actually visible issuer cannot itself be the still-latent
output of a last birth during this same slice. -/
theorem issuer_stroke (past : j.n = 0 ∨ j.M.P.upper ≤ r)
    (order : r ≤ v) (q : v ≤ r+readSlice p.base.plan j.n)
    (test : ∀ t, r < t → t ≤ v → Fourteen.guard j.M j.h x t true)
    (seen : Fourteen.seenLetter j.M.L (j.h x v)) : j.stroke x r v := by
  rcases source_or_birth past order q test seen.1 with done|⟨t,a,k,late,eq,b⟩
  · exact done
  have init := initialized (late_valid late (test t a k) b) b
  have z := (p.latent_iff j.n _).mpr init.1
  rw [eq] at seen
  exact (seen.2 z).elim

namespace Walk
variable (w : Walk j)

theorem checked {y : ℤ} (near : |y-w.x| ≤ (j.M.B:ℤ)) (a : w.r < t) (b : t ≤ w.v) :
    Fourteen.guard j.M j.h y t true :=
  safe_guard ((w.start.trans_lt a).trans_le le_self_add) le_rfl b w.clear (by omega)

/-- A physical color source can be recovered on the same history.
If the last change was a birth, a visible issuing neighbor has a
left-limit sample after the cutoff. Follow that sample through
one measured call. Earlier reads use the existing blue lookback. -/
theorem ancestry : Trail w := by
  have k : j.n = 0 ∨ j.M.P.upper ≤ w.r :=
    w.past.imp_right fun h => h.trans w.start
  have tested := fun (t : Time) => w.checked (t:=t) (y:=w.x) (by simp)
  rcases source_or_birth k w.order w.short tested w.endHere with
    ⟨y,u,dist,rec,hue⟩|⟨t,a,b,late,seen,birth⟩
  · exact ⟨y,u,by omega,rec,hue⟩
  rcases j.creation_source late (tested t a b) birth with ⟨l,c⟩|iso
  · let y := Ten.shift w.x l j.M.B
    have d : |y-w.x| ≤ (j.M.B:ℤ) := (stepLength (j:=j) (x:=w.x) (l:=l)).le
    obtain ⟨old,⟨s,st,hold⟩,bid⟩ := c.1
    obtain ⟨u,g,h⟩ := exists_between (max_lt a st)
    have ru := (le_max_left _ _).trans_lt g
    have val : j.h y u = old := hold u ((le_max_right _ _).trans_lt g) h
    have vis : Fourteen.seenLetter j.M.L (j.h y u) := val.symm ▸ bid.1
    have uv := h.le.trans b
    obtain ⟨z,m,bound,rec,has,col⟩ := issuer_stroke k ru.le (uv.trans w.short)
      (fun _ l v => w.checked d l (v.trans uv)) vis
    refine ⟨z,m,?_,rec,has,col.trans ?_⟩
    · have := abs_sub_le z y w.x
      omega
    rw [val,seen]
    exact (j.bidRequest bid).2
  exact (w.notIsolated a b iso).elim

end Walk

end Stage
end
end Gacs.Paper.Frontier
