module

public import Gacs.Paper.S17.ClockCandidate

/-! §17.2 → inPlace. Pick the first failing observation simultaneously over all members and first grants of the actual finite colony. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d) {u v t : Time} {i : ℕ}

/-- A member paid by the fixed recovery window. Its first
date is either Purge or its own actual first return. -/
def enrolled (i : ℕ) (u : Time) :=
  i < z.j.s.Q ∧ u ≤ z.readyBy ∧
    ((u = z.a ∧ z.survivesAt i) ∨ z.begins i u)

/-- Only the strictly preceding observations are assumed in
the first-loss reduction, including for same-date failures. -/
def beforeLoss (t : Time) :=
  ∀ i u, z.enrolled i u → ∀ v, u ≤ v → v < t → z.here i v

structure Loss (i : ℕ) (u t : Time) : Prop where
  start : z.enrolled i u
  later : u < t
  early : t ≤ z.joinedBy
  step : switch z.j.A.h (z.site i) t
  gone : ¬ z.here i t
  held : z.beforeLoss t

/-- The two allowed starting conditions give genuine
members on the claimed starting dates. -/
theorem enlisted (old : z.shoulder) (e : z.enrolled i u) :
    z.a ≤ u ∧ z.here i u := by
  rcases e with ⟨k,_,⟨rfl,l⟩|b⟩
  · exact ⟨le_rfl,old i k l⟩
  exact ⟨b.later.le,b.new⟩

/-- The finite switch law produces one actual earliest exit.
This does not assume a clock, a discrete time axis or survival
of any other site at the exit. -/
theorem first_loss (old : z.shoulder) (f : ¬z.inPlace) :
    ∃ i u t, z.Loss i u t := by
  let bad := {t : Time | t ≤ z.joinedBy ∧ ∃ i u, z.enrolled i u ∧ u < t ∧
    switch z.j.A.h (z.site i) t ∧ ¬z.here i t}
  have finite : bad.Finite := by
    apply (Set.finite_iUnion (fun i : Fin z.j.s.Q =>
      z.j.ground.regular.finite (z.site i.val) z.joinedBy)).subset
    rintro b ⟨e,i,u,k,_,c,_⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,k.1⟩,e,c⟩
  have earlier (i u t) (g : z.enrolled i u) (k : u ≤ t)
      (e : t ≤ z.joinedBy) (fail : ¬z.here i t) : ∃ v ∈ bad, v ≤ t := by
    obtain ⟨v,l,h,s,b,_⟩ := firstExit (x:=z.site i)
      (P:=fun y => (z.j.A.F y).kind = .member)
      z.j.ground.regular.right z.j.ground.regular.finite k (z.enlisted old g).2 fail
    exact ⟨v,⟨h.trans e,i,u,g,l,s,b⟩,h⟩
  have many : finite.toFinset.Nonempty := by
    unfold inPlace at f
    push Not at f
    obtain ⟨i,k,u,d,o,t,h,e,g⟩ := f
    obtain ⟨v,p,_⟩ := earlier i u t ⟨k,d,o⟩ h e g
    exact ⟨_,finite.mem_toFinset.mpr p⟩
  obtain ⟨e,i,u,k,p,s,b⟩ := finite.mem_toFinset.mp (Finset.min'_mem _ many)
  refine ⟨i,u,_,k,p,e,s,b,?_⟩
  intro j a h v l d
  by_contra n
  obtain ⟨w,g,m⟩ := earlier j a v h l (d.le.trans e) n
  exact d.not_ge ((Finset.min'_le _ _ (finite.mem_toFinset.mpr g)).trans m)

end Window
end
end Gacs.Paper.Frontier
