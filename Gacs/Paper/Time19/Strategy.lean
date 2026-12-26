module

public import Gacs.Paper.Time19.Separate

/-! The same strategy for all ten Frontier startup fields. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

def strategy : Ignition.Choice := fun g _ n x =>
  let p := installed g
  { sites := sites p.plan n x
    limit := cap p.plan n
    ask := fun w i => ask p n x w i.1 i.2
    tag := Tag p n x }

theorem nonzero : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ), 1 ≤ (strategy g m n x).limit := by
  intro g m n x
  change 1 ≤ cap (installed g).plan n
  exact (by norm_num : (1:Time) ≤ 2).trans (le_self_add.trans le_self_add)

theorem boundTime : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i r, y.ask w i = some r →
      1 ≤ Lift21.anchorTime r ∧ Lift21.anchorTime r + 3*Eleven.upper p.plan.R n ≤ y.limit := by
  intro g m n x p y w _ i r a
  exact (ask_iff.mp a).window

theorem inside : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i r, y.ask w i = some r →
      Lift21.exposure p.plan n r ⊆ Lift21.zone p.plan n x := by
  intro g m n x p y w _ i r a
  exact (ask_iff.mp a).inside

theorem localChoice : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i r, y.ask w i = some r →
      ∀ v ∈ Lift21.pending m p.orbit n x,
        Lift21.agrees y.sites (Lift21.anchorTime r) w v → y.ask v i = some r := by
  intro g m n x p y w _ i r a v _ h
  exact ask_iff.mpr ((ask_iff.mp a).transfer h)

theorem apart : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i j, i.1 ≠ j.1 → ∀ r s,
      y.ask w i = some r → y.ask w j = some s →
        Disjoint (Lift21.exposure p.plan n r) (Lift21.exposure p.plan n s) := by
  intro g m n x p y w _ i j ne r s a b
  exact (ask_iff.mp a).apart (ask_iff.mp b) (fun h => ne (Fin.ext h))

theorem narrow : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i j, i ≠ j → ∀ r s,
      y.ask w i = some r → y.ask w j = some s →
        Disjoint (Lift21.atSite p.plan n r.2.1 r.2.2) (Lift21.atSite p.plan n s.2.1 s.2.2) := by
  intro g m n x p y w _ i j ne r s a b
  apply (ask_iff.mp a).narrow (ask_iff.mp b)
  exact or_iff_not_imp_left.mpr fun e f => ne (Prod.ext (Fin.ext (not_not.mp e)) f)

theorem initialOf (origin : First) : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, (∃ z, Lift21.seed m p.orbit n x w z) →
      ∃ z, y.tag w 0 z ∧ z.date ≤ Lift21.openAt p.plan n 0 := by
  intro g m n x p y w e h
  exact initial origin g m n x w e h

theorem real : ∀ g (m : Trial (installed g).base g.val) (n : ℕ) (x : ℤ),
    let p := installed g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i z, y.tag w i z →
      Lift21.live p.orbit n (p.germ n) w z := by
  intro g m n x p y w _ i z a
  exact Tag.real a

theorem paidWith (origin : First) : Paid strategy :=
  ⟨nonzero,boundTime,inside,localChoice,apart,narrow,initialOf origin,real⟩

theorem aimed (origin : First) (success : Ignition.growth strategy) : Aim :=
  ⟨strategy,paidWith origin,success⟩

end
end Gacs.Paper.Frontier.Time19.Chase
