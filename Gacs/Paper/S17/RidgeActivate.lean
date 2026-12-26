module

public import Gacs.Paper.S17.RidgeGuard
public import Gacs.Paper.S17.Replacement

/-! §17.2. Only a granted member can introduce positive Healing on a previously clean pitch. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}
open Control

/-- Passive germ and extension animation start at zero load.
This check includes every branch of the priority order. -/
theorem charged_wake {i : Ten.Input (Control.S s)} {e : Edit s}
    (w : Wake i e) (paid : 0 < e.healing.val) : e.kind = .member := by
  cases w with
  | member => rfl
  | _ => exact False.elim ((lt_irrefl (0:ℕ)) paid)

/-- On the full coupled rule, a transition to a live positive
load that did not already exist implements a grant from latency. -/
theorem paid_wake {i : Ten.Input (Control.S s)} {d : Control.D s}
    (w : Control.Follows i d)
    (start : ¬0 < i.center.2.repair.healing.val)
    (paid : 0 < d.repair.healing.val) :
    i.center.2.kind = .latent ∧ d.kind = .member := by
  have live : d.kind.live := by
    by_contra fail
    simp [D.repair,fail] at paid
  by_cases before : i.center.2.kind.live
  · have bit := congrArg Prod.fst (w.service before live)
    change _ = d.repair.healing at bit
    have pos := paid
    rw [←bit] at pos
    simp only [Gap15.clearStep] at pos
    split at pos
    · exact False.elim ((lt_irrefl (0:ℕ)) pos)
    exact False.elim (start pos)
  have lat : i.center.2.kind = .latent := by
    by_contra fail
    have empty : i.center.2.kind = .vac := by
      by_contra nev
      exact before ⟨nev,fail⟩
    exact live.2 (w.fresh empty live.1).1
  refine ⟨lat,w.kind.trans (charged_wake (change_latent i w.clean lat) ?_)⟩
  obtain ⟨ticket,rfl⟩ := w.on live.1
  have pos : 0 < (put (assembled i (change i)) ticket).repair.healing.val := paid
  rw [put_repair] at pos
  simp only [D.repair] at pos
  split at pos
  · exact pos
  exact False.elim ((lt_irrefl (0:ℕ)) pos)

end
end Gacs.Paper.Seventeen
