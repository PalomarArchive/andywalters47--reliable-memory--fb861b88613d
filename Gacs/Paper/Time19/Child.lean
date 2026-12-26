module

public import Gacs.Paper.Control.Step

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Series
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open Ten (Input)
open scoped Classical
noncomputable section
variable {s : Level} {i : Input (Control.S s)}

theorem localWish (h : i.center.2.kind = .germ ∨ i.center.2.kind = .latent) (r : Bool) :
    wishStep i r = if germWants i.center.2.sprout r then .germ else .latent := by
  have no : ¬ announces i r := by
    intro d
    have e : i.center.2.kind = .member := d.1.2.1
    rcases h with e'|e' <;> rw [e] at e' <;> contradiction
  have deny (g : Bool) : ¬canOffer (front i) r g := by
    intro d
    have e : i.center.2.kind.extension r ∨ i.center.2.kind = .member :=
      d.2.1.imp And.left And.right
    rcases h with e'|e' <;> simp [e',Kind.extension] at e
  rw [wishStep,ite_eq_right no,ite_eq_right (show ¬growingTo i r from
    fun e => deny true e.2.2.2),ite_eq_right (show ¬extending i r from
    fun e => deny false e.2.2)]
