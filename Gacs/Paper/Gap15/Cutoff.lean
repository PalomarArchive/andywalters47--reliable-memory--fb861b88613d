module

public import Gacs.Paper.Gap15.AgainstPath

/-! G, §§15.16–17. Exclude straddling extensions and foreign germs from the opposite right edge. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {G : OpenGap} {a b₁ t : Time} {x : ℤ} {m : ℕ}

/-- Tests on the two input columns. The allowed backward
look is one upper dwell before the strip was entered. -/
def halo (A : Scene s S D) (G : OpenGap) (a b : Time) :=
  ∀ x, mesh s G x → ∀ j, ∀ u ∈ Set.Icc a b, viewed A (near A x j) u

namespace Sweep
variable (q : Sweep A G a b₁)

/-- A swept germ of *any* origin obeys the same age bound.
This includes a shifted germ at the far side of a cut.
Birth starts at zero. Otherwise 14.15 limits the issuing
neighbor's stored age, and each later increase costs time. -/
theorem germ_all (f : Table A) (orders : germOrders A)
    (ready : A.M.P.upper ≤ a) (see : halo A G a b₁)
    (l : mesh s G x) (e : q.date x ≤ t) (u : t ≤ b₁)
    (d : byTime s a t m) (z : (atCell A ⟨x,t⟩).kind = .germ) :
    (ageAt A ⟨x,t⟩).val ≤ stopAt s + m := by
  induction m generalizing t with
  | zero => exact False.elim (q.empty l e d (by rw [z]; trivial))
  | succ m ih =>
    obtain ⟨v,w,t₀,i,g,_,r,_,hold,act⟩ := q.read_exact l e u (by rw [z]; trivial)
    obtain ⟨letterEq,_,ageEq⟩ := same_letter r
    rw [letterEq] at z
    rw [ageEq]
    have live : (atCell A ⟨x,w⟩).kind.live := by rw [z]; trivial
    have h := i.trans (g.trans u)
    have upper : v ≤ b₁ := le_self_add.trans h
    by_cases a₀ : (atCell A ⟨x,v⟩).kind.live
    · have st := Table.vertical act a₀ live
      rcases f.switch _ _ st with eq|finish
      · have prev : (atCell A ⟨x,v⟩).kind = .germ := eq.1.trans z
        have old := ih t₀.le upper (d.spend (i.trans g)) prev
        have nm : (atCell A ⟨x,v⟩).kind ≠ .member := by rw [prev]; decide
        have inc : (ageAt A ⟨x,w⟩).val ≤ (ageAt A ⟨x,v⟩).val+1 := f.unit st nm
        omega
      have zero : (ageAt A ⟨x,w⟩).val = 0 := (finish_survives finish live).2.1
      omega
    rcases f.inward act hold a₀ live (Or.inl z) with ⟨_,zero⟩|⟨j,v₀⟩
    · omega
    have gift := v₀.germWish z
    have start := (q.stamp x l).1.trans t₀.le
    have obs := see x l j v ⟨start,upper⟩
    obtain ⟨_,_,_,written⟩ := recent_input q.ground obs
      (by rw [gift.1]; trivial) (ready.trans start)
    have bound := orders.cap f written gift.1 gift.2
    rw [←(v₀.copy f q.width).2.2.2]
    exact le_trans bound (Nat.le_add_right _ _)

/-- Any live cell that can be on the old side of a cut at
a swept site has to be a member. Extensions and germs of
other colonies are both too young, even after a Finish. -/
theorem cutMember (f : Table A) (orders : germOrders A)
    (ready : A.M.P.upper ≤ a) (see : halo A G a b₁)
    (l : mesh s G x) (e : q.date x ≤ t) (u : t ≤ b₁)
    (d : byTime s a t m) (bound : stopAt s + m < s.U-1)
    (live : (atCell A ⟨x,t⟩).kind.live) (cut : (ageAt A ⟨x,t⟩).val = s.U-1) :
    (atCell A ⟨x,t⟩).kind = .member := by
  have large : ¬(ageAt A ⟨x,t⟩).val ≤ stopAt s + m := by omega
  have ng : (atCell A ⟨x,t⟩).kind ≠ .germ :=
    fun k => large (q.germ_all f orders ready see l e u d k)
  exact (cases_live live ng).resolve_right (fun z => large (q.outside f l e u d live z))

end Sweep

end
end Gacs.Paper.Gap15
