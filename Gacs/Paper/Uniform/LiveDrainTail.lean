module

public import Gacs.Paper.Uniform.LiveDrainAdvance

/-! §18.1–3. The active source set may shrink in any order. Once it is empty the trailing blank travels by one site per physical call after two calls for any last pending acknowledgments. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail.Drain
open Twelve
open scoped Classical
noncomputable section


namespace Coherent
variable {q i : ℤ} {x y : Lane} {a b c : Token} {e e' : ℤ → Prop}
variable (h : Coherent q x e) (p : Pass q x y e)
include h p

theorem enrolled (closes : ∀ i, e' i → 0 ≤ i ∧ e i)
    (on : e' i) (u : y (i+1) = some b) (v : b.home = i+1)
    (next : y (i+1+1) = some b) : y i ≠ none := by
  have l := (closes _ on).1
  have hi := (h.scope p u).stop
  have t : x (i+1) = some b := by
    rcases p.causes u with ⟨w,_⟩|n|⟨w,_⟩|⟨w,_⟩
    · have := (h.span w).passed; omega
    · have r : x (i+1+1-1) = none := by rw [add_sub_cancel_right,n.clear]
      rcases p.causes next with ⟨w,_⟩|n'|⟨k,⟨w,_⟩|⟨w,_⟩⟩|⟨_,_,w⟩
      · rw [r] at w;contradiction
      · have := n'.origin;omega
      · omega
      · rcases n.fired with ⟨z,_⟩|⟨a,eq,home⟩
        · omega
        rw [k] at eq
        have := Option.some.inj eq; subst a; omega
      · contradiction
    · exact w
    · exact w
  cases f : x i with
  | none => exact p.post l (by omega) (closes _ on).2 f t v
  | some a =>
    have u := h.span f
    have d : x (i+1) ≠ some a := by
      intro bad
      have := Option.some.inj (bad.symm.trans t)
      rw [← this] at v
      have := u.passed; omega
    rw [p.hold f (by have := u.start;omega) d];simp

theorem advance (closes : ∀ i, e' i → 0 ≤ i ∧ e i) : Coherent q y e' :=
  ⟨h.scope p,h.pairNext p,h.wholeNext p,h.passive p,h.enrolled p closes⟩

theorem sought (u : y i = some a) (d : i = a.home)
    (off : ∀ i, ¬e i) : x i = some a ∧ x (i+1) ≠ some a := by
  rcases p.causes u with ⟨l,_⟩|n|⟨l,⟨_,f⟩|⟨_,on,_⟩⟩|⟨l,j,_⟩
  · have := (h.span l).passed;omega
  · exact False.elim (off i n.openAt)
  · exact ⟨l,f⟩
  · exact False.elim (off _ on)
  · have := (h.span l).range; omega

end Coherent

structure Tail (q : ℤ) (x : ℕ → Lane) (e : ℕ → ℤ → Prop) (t : ℕ) : Prop where
  state : ∀ k, k ≤ t → Coherent q (x k) (e k)
  follows : ∀ k, k < t → Pass q (x k) (x (k+1)) (e k)
  closed : ∀ k, k < t → ∀ i, ¬e k i

namespace Tail
variable {q i : ℤ} {x : ℕ → Lane} {e : ℕ → ℤ → Prop} {t k : ℕ} {a : Token}
    (r : Tail q x e t)
include r

theorem noHome (lo : 2 ≤ k) (hi : k ≤ t) (y : x k i = some a) : i ≠ a.home := by
  intro atHome
  obtain ⟨n,rfl⟩ : ∃ n, k=n+1+1 := ⟨k-2,by omega⟩
  have p := r.follows n (by omega)
  have u := r.state n (by omega)
  have v := (r.state (n+1) (by omega)).sought (r.follows _ (by omega)) y atHome
    (r.closed _ (by omega))
  have w := u.sought p v.1 atHome (r.closed _ (by omega))
  have z := u.span w.1
  exact v.2 (p.move w.1 (by have := z.start;have := z.stop;omega))

theorem tail (hi : k ≤ t) (y : x k i = some a) : (k:ℤ) ≤ i+1 := by
  induction k generalizing i a with
  | zero => have := ((r.state 0 hi).span y).range;omega
  | succ k ih =>
    by_cases l : 2 ≤ k+1
    · rcases (r.follows k hi).causes y with ⟨u,_⟩|n|⟨_,⟨w,_⟩|⟨_,on,_⟩⟩|⟨_,_,w⟩
      · have := ih (by omega) u;omega
      · exact False.elim (r.closed _ hi i n.openAt)
      · exact False.elim (r.noHome l hi y w)
      · exact False.elim (r.closed _ hi _ on)
      · obtain ⟨b,bh⟩ := Option.ne_none_iff_exists'.mp w
        have := ih (by omega) bh
        omega
    have := ((r.state _ hi).span y).range;omega

theorem clear (late : 2*q < t) (i : ℤ) : x t i = none := by
  cases z : x t i with
  | none => rfl
  | some a =>
    have := ((r.state _ le_rfl).span z).range
    have := r.tail le_rfl z
    omega

end Tail


end
end Gacs.Paper.Uniform.Live.Mail.Drain


