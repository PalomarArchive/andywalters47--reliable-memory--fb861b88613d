module

public import Gacs.Paper.Uniform.LiveCodecRegion

/-! §§18–19. Both literal programs, with their actual levels. They share the reservation for internal transfer and the same immediate decodes. Only the full branch must discharge the check-generation charge. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


/-- Exact programs. No behavior of an unspecified codec is assumed. -/
def Writing (p : Plan) (s : Level) : Prop :=
  p.codec = wires ∨
    p.codec = Parity.Syntax.program ∧ p.setup = 305 ∧ ∃ r, Parity.Height.Scale s.plan r

namespace Writing
open Parity

theorem agree {U : Need} (h : Writing p s) (e : Syntax.preserve U) :
    (p.codec U).wide = (wires U).wide := by
  rcases h with t|⟨t,_⟩
  · rw [t]
  rw [t];change Syntax.broad U = _
  rw [Syntax.broad,ite_eq_left e];rfl

theorem inner (h : Writing p s) (U : Need) : Bare (p.codec U).wide := by
  rcases h with eq|⟨eq,_⟩
  · rw [eq];exact reserved U
  rw [eq]
  by_cases e : Syntax.preserve U
  · change Bare (Syntax.broad U)
    rw [Syntax.broad,ite_eq_left e];exact reserved U
  have f (j b : Bool) := Electrical.apart U (k:=Slot.inner j) (by cases j <;> decide)
    (by cases j <;> unfold Syntax.preserve at e <;> tauto) b
  exact ⟨(f false false).1,fun j b => Prod.ext (f j b).2.1 (f j b).2.2⟩

def late (a : Act) := a = .keep ∨ ∃ x y z, a = .vote x y z

theorem atBase (h : Writing p s) (U : Need) (o : Orders) (j : Bool)
    (limit : k < 40) (a : Act) (eq : late a)
    (old : Mail.code (Live.merge o (wires U).wide) k j = (none,a)) :
    Mail.code (Live.merge o (p.codec U).wide) k j = (none,a) := by
  by_cases u : Syntax.preserve U
  · rw [h.agree u];exact old
  rcases h with e|⟨e,_⟩
  · rw [e];exact old
  rw [e]
  by_cases t : k = U.output.slot
  · subst k
    have l : ¬(U.output.slot = Slot.inner false ∨ U.output.slot = Slot.inner true) :=
      fun e => u (.inr e)
    by_cases g : Syntax.header U ∨ Syntax.payload U
    · have att := (Prod.mk.inj old).2
      change (Live.merge o (ribbon U)).action (Slot.box U.output.slot j) = _ at att
      rcases eq with rfl|⟨x,y,z,rfl⟩ <;>
        cases j <;> simp only [ribbon,ite_eq_right l] at att <;>
        unfold Syntax.header Syntax.payload at g <;>
        split_ifs at att <;> first | omega |
          (simp [Live.merge,Orders.pair,Orders.take,Orders.constant,Orders.act,
            Mail.equality] at att)
    obtain ⟨r,q⟩ := not_or.mp g
    change Mail.code (Live.merge o (Syntax.broad U)) _ _ = _
    rw [Syntax.broad,ite_eq_right u,ite_eq_right r,ite_eq_right q]
    exact old
  have d := Electrical.apart U limit t j
  have p := Electrical.off U limit t j
  simpa only [Mail.code,Live.merge,d.2.1,d.2.2,p.2.1,p.2.2] using old

end Writing


end
end Gacs.Paper.Uniform.Live.Systematic

