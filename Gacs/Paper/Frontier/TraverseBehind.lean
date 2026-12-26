module

public import Gacs.Paper.Frontier.TraverseBlock

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
section
variable {s : Level} {i : Ten.Input (S s)} {d : D s}
theorem germMargin (a : Follows i d) (g : d.kind = .germ) {b : Bool}
    (q : d.repair.wish b = .germ) : d.core.val.age.val ≤ s.U-2*s.Q := by
  have w := a.germWants g b q
  have old : i.center.2.kind = .germ := w.1
  have top : i.center.2.core.val.age.val < Gap15.stopAt s := w.2.2.2.1
  have live : d.kind.live := by rw [g]; decide
  have was : i.center.2.kind.live := by rw [old]; decide
  have ages := congrArg Head.age (a.head live.1)
  have sz := (stages s).1
  have big : s.stop+4*s.Q = s.U := rfl
  unfold Gap15.stopAt Gap15.shrinkAges at top
  rcases (a.survivor was live).2 with ⟨_,h⟩|⟨_,_,h⟩
  · rw [h] at ages
    change d.core.val.age = ageOut i at ages
    rw [ages]
    have inc := age_limit (i:=i) (fun m => Kind.noConfusion (m.symm.trans old))
    omega
  rw [h] at ages
  change d.core.val.age = zeroAge s at ages
  rw [ages]
  change 0 ≤ s.U-2*s.Q
  omega
end
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)

/-- Recover a physical rear donor from the actual masked port.
No assumption that this donor is adjacent. -/
theorem sender (live : ((j.inputAt x t).side i).2.kind.live) :
    ∃ y, j.present y t ∧ Ten.nearSide B₀ x i y ∧
      ((j.inputAt x t).side i).2 = j.data y t ∧
      ((j.inputAt x t).adjacent i = true ↔ y = Ten.shift x i B₀ ∧ j.M.L.fits (j.h x t) (j.h y t)) := by
  let m := atTime j.h t
  let r := Ten.neighborhood j.M.L B₀ m x
  have on : seenLetter j.M.L (r.side i) := by
    by_contra off
    change (j.cell ((ports j.M.L r).side i)).2.kind.live at live
    rw [ports] at live
    simp only [ite_eq_right off] at live
    exact live.1 (congrArg (fun a => a.2.kind) (show j.cell j.M.L.vacancy.vac = vac j.s
      from p.peeks j.n))
  have real : ∃ y, Ten.neighbor j.M.L B₀ m x i y := by
    by_contra f
    change seenLetter j.M.L (Ten.port j.M.L B₀ m x i).1 at on
    rw [Ten.port_of_absent _ f] at on
    exact on.1 j.M.L.vacancy.empty
  obtain ⟨y,h⟩ := real
  have h0 : j.M.L.present r.center := h.1
  have obs : r.side i = m y ∧ (r.adjacent i = true ↔ y = Ten.shift x i B₀ ∧ j.M.L.fits (j.h x t) (j.h y t)) := by
    have sep : Gacs.Paper.separated j.M.L.vacancy B₀ m := j.ground.regular.legal t
    simp only [r,Ten.neighborhood]
    rw [Ten.port_of_neighbor j.M.L sep h]
    exact ⟨rfl,decide_eq_true_iff⟩
  refine ⟨y,h.2.1,h.2.2.1,?_,?_⟩
  · change (j.cell ((ports j.M.L r).side i)).2 = _
    simp only [ports,ite_eq_left on]
    rw [obs.1]
    rfl
  change (ports j.M.L r).adjacent i = true ↔ _
  simpa only [ports,ite_eq_left (And.intro h0 on)] using obs.2

theorem facingOff (hit : Ten.nearSide B₀ x i y)
    (dark : (j.data x t).kind = .latent) (on : j.present x t) :
    (j.inputAt y t).adjacent (!i) = false := by
  apply Bool.eq_false_iff.mpr
  intro adj
  have z := (nearby adj).1
  have same : Ten.shift y (!i) B₀ = x := by
    have d : Gacs.Paper.separated j.M.L.vacancy B₀ (atTime j.h t) := j.ground.regular.legal t
    have m := d _ _ on z
    have u := d _ _ z on
    cases i <;> simp [Ten.nearSide,Ten.shift] at hit m u ⊢ <;> omega
  have be := (Fourteen.location j.M.L j.issuer.fields
    (B:=B₀) (x:=y) (w:=atTime j.h t) (j:=(!i)) adj).2.1
  rw [same] at be
  exact be.2 ((p.latent_iff j.n _).mpr dark)

theorem facingVac (hit : Ten.nearSide B₀ x i y)
    (dark : (j.data x t).kind = .latent) (on : j.present x t) :
    ((j.inputAt y t).side (!i)).2.kind = .vac := by
  let w := atTime j.h t
  have vac : (j.cell j.M.L.vacancy.vac).2.kind = .vac := congrArg (fun v => v.2.kind) (p.peeks j.n)
  change (j.cell (if Fourteen.seenLetter j.M.L (Ten.port j.M.L B₀ w y (!i)).1 then
    (Ten.port j.M.L B₀ w y (!i)).1 else j.M.L.vacancy.vac)).2.kind = _
  by_cases see : Fourteen.seenLetter j.M.L (Ten.port j.M.L B₀ w y (!i)).1
  · exfalso
    by_cases found : ∃ z, Ten.neighbor j.M.L B₀ w y (!i) z
    · rw [Ten.port,dite_eq_left found] at see
      have n := found.choose_spec
      have same : found.choose = x := by
        have d : Gacs.Paper.separated j.M.L.vacancy B₀ (atTime j.h t) := j.ground.regular.legal t
        have m := d _ _ on n.2.1
        have u := d _ _ n.2.1 on
        have m₁ := d _ _ on n.1
        have u₁ := d _ _ n.1 on
        have m₂ := d _ _ n.2.1 n.1
        have u₂ := d _ _ n.1 n.2.1
        have s := n.2.2.1
        cases i <;> simp [Ten.nearSide] at hit s <;> omega
      rw [same] at see
      exact see.2 ((p.latent_iff j.n _).mpr dark)
    · rw [Ten.port_of_absent _ found] at see
      exact see.1 j.M.L.vacancy.empty
  exact Eq.trans (congrArg (fun v => (j.cell v).2.kind) (ite_eq_right see)) vac

end Traverse

end
end Gacs.Paper.Frontier
