module

public import Cont.Law
public import Gacs.Paper.Control.Output
public import Gacs.Paper.Frontier.Landing

/-! **The machine of the library obeys the law `Law`**: the call of `Control.Follows` is the call of `Obeys`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s}

theorem request_same (on : i.center.2.kind ≠ .vac) (j : Bool) : request' i j = requestsStep i j := by
  have e : decide (loud (i.side j).2 j (wishStep i j) ∧ kin i j) = @decide (bold i j) (Control.test_bold i j) := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    exact Iff.rfl
  unfold requestsStep request' requestStep'
  rw [ite_eq_right on,e]

theorem edit_same (on : i.center.2.kind ≠ .vac) : edit' i = change i := by
  unfold edit' change
  rw [ite_eq_right on,same]

theorem obeys_of_follows (on : i.center.2.kind ≠ .vac) (f : Follows i d) : Obeys i d := by
  have ed := edit_same on
  have key : d.kind ≠ .vac → ∃ v, d = {assembled i (edit' i) with result := v} := fun l => by
    obtain ⟨v,h⟩ := f.on l
    refine ⟨v,?_⟩
    rw [h] at l ⊢
    rw [put_kind] at l
    rw [ed]
    unfold put
    rw [ite_eq_right l]
  have kd : d.kind = (edit' i).kind := f.kind.trans (by rw [ed])
  have pick {A : Type} (g : Edit s → A) : g (edit' i) = if i.center.2.kind = .latent then g (dormant' i) else g (living i) := by
    unfold edit'
    split <;> rfl
  refine ⟨f.clean,kd.trans (pick Edit.kind),fun l => ?_,fun l c => ?_,fun l => ?_,fun l j => ?_,fun l c => ?_,
    fun _ => ⟨d,f,rfl,rfl,rfl,rfl⟩,fun l => ?_⟩
  · obtain ⟨v,h⟩ := key l
    rw [← pick Edit.death,h]
    rfl
  · obtain ⟨v,h⟩ := key l
    rw [kd] at c
    rw [h]
    change (if (edit' i).kind = .latent ∨ i.center.2.kind.live then growTick i else fun _ _ => loaded _) = growTick i
    exact ite_eq_left c
  · obtain ⟨v,h⟩ := key l
    rw [h]
    rfl
  · obtain ⟨v,h⟩ := key l
    rw [request_same on,h]
    rfl
  · have nl : ¬i.center.2.kind.live := fun h => h.2 c
    have nv : (change i).kind ≠ .vac := by rw [← f.kind]; exact l
    obtain ⟨v,h⟩ := f.on l
    have q := commit_inactive (i := i) (change i) nl nv
    unfold Control.commit at q
    rw [ite_eq_right nv] at q
    rw [h,put_repair,q,← ed]
    unfold edit'
    rw [ite_eq_left c]
  · obtain ⟨v,h⟩ := key l
    have nv : (assembled i (edit' i)).kind ≠ .vac := by
      change (edit' i).kind ≠ .vac
      rw [← kd]; exact l
    refine ⟨v,?_⟩
    have r : request' i = requestsStep i := funext fun j => request_same on j
    unfold put
    rw [ite_eq_right nv,r]
    exact h

end call

variable {p : Design} {d : ℝ}

/-- The law of the medium of one stage. -/
def stageLaw (j : Stage p d) : Law j.s j.M where
  cell := j.cell
  present := p.present j.n
  latent := p.latent_iff j.n
  vacant := p.peeks j.n
  obey := fun w x v on made => obeys_of_follows ((p.present j.n (w x)).mp on) (j.physical w x v made)
  fits _ _ a b := p.fits_iff j.n a b
  keeps := Seventeen.keep_of j.issuer fun w x v l b q =>
    (j.physical w x v q).inherits ((p.present j.n _).mp l) ((p.present j.n _).mp b)

end
end Gacs.Paper.SteadyBirth
