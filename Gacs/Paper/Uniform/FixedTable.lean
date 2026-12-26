module

public import Gacs.Paper.Uniform.Supported

/-! I → §19.5. Compile a finite *fixed* local symbol table
to the same interpreted temporary syntax. A branch is a real
comparison and a real choice. Every literal and all branches
are charged by Program regardless of the observed symbol.
No level-dependent table may be supplied this way. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Table
open Nine Twelve Frontier
open scoped Classical
noncomputable section

/-- In the postfix order of Expr.code the fallback is run
first. A long fixed list increases the literal length, but
not its simultaneous stack occupancy. -/
def select {d : ℕ} {p : Sample → Prop} {f g : Sample → ℕ}
    (c : Gate d p) (u : Num d f) (v : Num (d+2) g) :
    Num (d+2) (fun x => if p x then f x else g x) where
  term := .choose c.term u.term v.term
  small := by
    have a := c.small; have b := u.small; have k := v.small
    rw [Expr.height]; omega
  names x := ⟨c.names x,u.names x,v.names x⟩
  correct x := by
    rw [Expr.read,c.correct]
    by_cases h : p x <;> simp only [h,↓reduceIte,one_ne_zero] <;>
      first | exact u.correct _ | exact v.correct _

variable {α : Type} [Fintype α] {d : ℕ} {f : Sample → α}

/-- One numbering for one control alphabet, selected with
the fixed finite machine and before all layout choices. -/
def idx (a : α) := (Fintype.equivFin α a).val

theorem eq_iff (a b : α) : idx a = idx b ↔ a = b :=
  Fin.val_inj.trans (Fintype.equivFin α).injective.eq_iff

abbrev Wire (n : ℕ) (g : Sample → α) := Num n (fun x => idx (g x))

def scan (a : Wire (d+1) f) (v : α → Sample → ℕ)
    (e : ∀ i, Num (d+5) (v i)) :
    (l : List α) → Num (d+7) (fun x => if f x ∈ l then v (f x) x else 0)
  | [] => (Num.lit 0).rename (by simp)
  | i::l =>
    (select (a.eq (Num.lit (idx i))) (e i) (scan a v e l)).rename (by
      intro x
      simp only [eq_iff]
      by_cases h : f x = i <;> simp [h])

/-- The entire choice table is part of the syntax. The
semantic function is used only in the correctness proof. -/
def casesOn (a : Wire (d+1) f) (v : α → Sample → ℕ)
    (e : ∀ i, Num (d+5) (v i)) : Num (d+7) (fun x => v (f x) x) :=
  (scan a v e Finset.univ.toList).rename (by simp)

def lookup (a : Wire (d+1) f) (g : α → ℕ) : Num (d+7) (fun x => g (f x)) :=
  casesOn a (fun i _ => g i) (fun i => Num.lit (g i))

variable {β γ : Type} [Fintype β] [Fintype γ] {b : Sample → β} {c : Sample → γ}

def pair (a : Wire (d+1) f) (y : Wire (d+1) b) (g : α → β → ℕ) :
    Num (d+9) (fun x => g (f x) (b x)) :=
  casesOn (a.widen (k := d+3) (by omega)) (fun i x => g i (b x))
    (fun i => lookup y (g i))

def triple (a : Wire (d+1) f) (y : Wire (d+1) b) (z : Wire (d+1) c) (g : α → β → γ → ℕ) :
    Num (d+11) (fun x => g (f x) (b x) (c x)) :=
  casesOn (a.widen (k := d+5) (by omega)) (fun i x => g i (b x) (c x))
    (fun i => pair y z (g i))

end
end Gacs.Paper.Uniform.Template.Table
