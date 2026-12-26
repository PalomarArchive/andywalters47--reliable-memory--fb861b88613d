module

public import Gacs.Paper.Gap15.LiveGrant

/-! G, §§15.12, 15.16. Extract the payer, its exposure and its load directly from the restoration table. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x o : ℤ} {u v : Time} {j : Bool}

def offersAt (p : Fields A) (x : ℤ) (t : Time) :=
  surfaceAt p x t ∧ (p.repair (A.h x t)).decaying = false

namespace Ingress

/-- In a 14.20 animation, the paying neighbor is exposed and
unmarked at the recipient's actual observation. The opposite
port cannot be a sibling because the recipient is latent. -/
theorem available (h : Ingress A x u v j) (d : Protocol p)
    (k : (atCell A ⟨x,v⟩).kind = .member) :
    offersAt p (near A x j) u := by
  obtain ⟨inactive,_,offer,_⟩ := h.issued k d.heal
  refine ⟨⟨!j,by change (p.repair (A.h (near A x j) u)).kind.live; rw [offer.1]; trivial,?_,offer.2.1⟩,offer.2.2.2.2.1⟩
  intro both
  have a := contactSite (A := A) (x := near A x j) (t := u) (j := !j) both.1
  have eq : near A (near A x j) (!j) = x := by cases j <;> simp [near,Ten.shift]
  rw [eq] at a
  have act : (p.repair ((Fields.nearby (A := A) (near A x j) u).side (!j))).toActor.kind.live :=
    both.2.2.1
  rw [a,p.actor,inactive] at act
  exact act.2 rfl

/-- Beyond the allowed central reversal neighborhood the donor
must be strictly to the left, with the same raw origin and
exactly one less unit of load than the installed member. -/
theorem leftGrant (h : Ingress A x u v j) (d : Protocol p)
    (width : A.M.B = s.B) (k : belonging A o x v)
    (e : center s+(delta:ℤ) < addrAt A ⟨x,v⟩) :
    j = false ∧ belonging A o (x-s.B) u ∧ offersAt p (x-s.B) u ∧
    loadAt p ⟨x,v⟩ = loadAt p ⟨x-s.B,u⟩ + 1 := by
  have c := h.copy d.table width
  have a := h.issued k.2 d.heal
  have g := h.available d k.2
  have dir : j = false := by
    cases j
    · rfl
    have b : x < near A x true := by
      have := A.M.width
      simp [near,Ten.shift]; omega
    have old : addrAt A ⟨x,v⟩ < addrAt A ⟨near A x true,u⟩ := by
      have e₀ : near A x true-addrAt A ⟨near A x true,u⟩*s.B =
          x-addrAt A ⟨x,v⟩*s.B := c.2.1
      exact (mul_lt_mul_iff_of_pos_right (show (0:ℤ) < s.B by
        exact_mod_cast (limits s).2.1)).mp (by omega)
    have side := a.2.2.1.2.2.1
    have upper : addrAt A ⟨near A x true,u⟩ ≤ center s+(delta:ℤ) := by
      change (A.F (A.h (near A x true) u)).addr.val ≤ _
      rw [←p.actor]
      rcases side with v₀|v₀
      · simp only [towards,ite_true] at v₀
        omega
      rw [abs_le] at v₀; omega
    exact False.elim ((e.trans old).not_ge upper)
  subst j
  have w : near A x false = x-s.B := by simp [near,Ten.shift,width]
  rw [←w]
  exact ⟨rfl,⟨c.2.1.trans k.1,c.2.2.1.trans k.2⟩,g,a.2.2.2.2⟩

end Ingress

end
end Gacs.Paper.Gap15
