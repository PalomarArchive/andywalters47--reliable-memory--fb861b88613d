module

public import Gacs.Paper.Frontier.Packet

/-! G → F. The extra geometry and flags needed in addition to §18.1 for each safe port. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}

variable {j : Bool} {m : Mail s L.S}

/-- At a simultaneous safe read an age mask cannot fire.
This removes a possible false vacancy at a present neighbor. -/
theorem mask_at_safe (q : safeAge s m.age) : masked (L := L) m ↔ m.doomed = true := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨_,b,w,p⟩)
  · exact h
  rcases q with e|⟨a,e,f,_⟩
  · rw [w] at e
    contradiction
  have k : a = b := Option.some.inj (e.symm.trans w)
  subst b
  omega

/-- A present sender is B' plus a gap from the receiver. The
adjacency bit must come from that same gap. An empty sender
is justified by a missing center, missing side or intervening
damage for each possible site. -/
inductive Side (r : Reader s L U) (h : History ℤ L.S) (x : ℤ)
    (j : Bool) (t : Time) (m : Mail s L.S) : Prop
  | silent (off : ∀ y, Ten.nearSide s.next.B x j y →
       U.L.present (decoded r h x t) → U.L.present (decoded r h y t) →
       ∃ z, Ten.straddles x y z ∧ decoded r h z t ∈ U.L.bad)
      (flag : m.adj = false)
      (blank : m.doomed = true ∨ Nonempty (Mailing r m t U.L.vacancy.vac))
  | traffic (gap : ℕ) (short : gap < s.next.B) (y : ℤ)
      (whereAt : y = Ten.shift x j (s.next.B+gap:ℕ))
      (here : U.L.present (decoded r h x t)) (there : U.L.present (decoded r h y t))
      (middle : ∀ z, Ten.straddles x y z → decoded r h z t ∉ U.L.bad)
      (flag : m.adj = decide (gap = 0 ∧ U.L.fits (decoded r h x t) (decoded r h y t))) (live : m.doomed = false)
      (sent : Nonempty (Mailing r m t (decoded r h y t)))

/-- Convert the two physical cases, including nonadjacent
senders, into the exact observation needed by 20.7. -/
theorem Side.deliver (k : Side r h x j t m) (g : safeAge s m.age) :
    deliveredPort r h x j t m := by
  cases k with
  | silent off flag blank =>
    refine Or.inl ⟨?_,flag,?_⟩
    · rintro ⟨y,u,v,p,w⟩
      obtain ⟨z,l,b⟩ := off y p u v
      exact w z l b
    rcases blank with died | ⟨d⟩
    · exact Or.inl (Or.inl died)
    exact Or.inr (d.elim Mailing.matches)
  | traffic gap short y whereAt here there middle flag live sent =>
    obtain ⟨d⟩ := sent
    refine Or.inr ⟨y,⟨here,there,?_,middle⟩,?_,?_,d.matches⟩
    · cases j <;> simp [Ten.nearSide,Ten.shift] at whereAt ⊢ <;> omega
    · have same : gap = 0 ↔ y = Ten.shift x j s.next.B := by
        cases j <;> simp [Ten.shift] at whereAt ⊢ <;> omega
      rw [flag]
      exact decide_eq_decide.mpr (and_congr_left fun _ => same)
    rw [mask_at_safe g,live]
    decide

end
end Gacs.Paper.Frontier
