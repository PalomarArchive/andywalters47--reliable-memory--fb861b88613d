module

public import Gacs.Paper.Gap15.Exclude
public import Gacs.Paper.Gap15.Rival

/-! G → 15.16. Reduce all two-sided refilling to a genuine permitted member crossing at the fixed edge. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n i : ℕ} {o origin : ℤ} {r q x : Event}

namespace Boundary
variable {b : Boundary p n}

/-- An offending member arriving from the left has to be
at or within Δ of the right half of its own colony. This is
a consequence of the actual recipient-side activation guard. -/
theorem Border.leftPosition (d : Protocol p)
    (c : b.Border o origin (stopAt s) i r q)
    (a : r.x = (b.strip o).l) (m : (atCell A q).kind = .member) :
    origin+(center s-(delta:ℤ))*s.B ≤ (b.strip o).l := by
  obtain ⟨t,j,_,_,_,e,_,g,v⟩ := c.act
  have dir : j = false := by
    have u := c.clear.1
    cases j
    · rfl
    simp [near,Ten.shift] at g
    omega
  subst j
  have m' : (atCell A ⟨q.x,t⟩).kind = .member :=
    (congrArg (fun y : Cell s => y.kind) (same_letter e).1).symm.trans m
  have offer := (v.issued m' d.heal).2.2.1
  have side := offer.2.2.1
  rw [←g] at side
  have h : center s-(delta:ℤ) ≤ addrAt A r := by
    change center s-(delta:ℤ) ≤ (A.F (A.h r.x r.t)).addr.val
    rw [←p.actor]
    rcases side with l|l
    · simp only [towards,Bool.false_eq_true,ite_false] at l
      omega
    rw [abs_le] at l
    omega
  have e₀ : r.x - addrAt A r*s.B = origin := c.donor.2.1
  have u := mul_le_mul_of_nonneg_right h (show 0 ≤ (s.B:ℤ) by positivity)
  omega

/-- Every exception to the age-aware opening originates in a
real left member write. Its source has the stated address bound.
This excludes right members and all active germ intrusions. -/
theorem leftOnly (d : Protocol p) (v : b.surveyed o)
    (path : b.Moving) (w : b.Rival o)
    (last : x.t ≤ b.endTime) (bad : b.exception o origin (stopAt s) x) :
    origin+(center s-(delta:ℤ))*s.B ≤ (b.strip o).l ∧
    ∃ i ≤ n, ∃ r q, b.Border o origin (stopAt s) i r q ∧ r.x = (b.strip o).l ∧
      (atCell A r).kind = .member ∧ (atCell A q).kind = .member ∧
      Relation.ReflTransGen (older A origin (b.time 0) (stopAt s)) q x := by
  obtain ⟨i,h,r,q,c,y⟩ := bad
  have obs : viewed A r.x r.t := by
    rcases c.side with a|a
    · rw [a]
      have u := b.time_mono (Nat.le_succ_of_le h) (Nat.zero_le i)
      have z := b.time_mono le_rfl (Nat.succ_le_succ h)
      exact w.watch _ ⟨u.trans c.span.1,c.span.2.le.trans z⟩
    rw [a]
    exact path.tests i h r.t c.span
  obtain ⟨m,k⟩ := c.member d.table v w h obs
  have l := c.side.resolve_right (fun a => by
    have r₀ := (c.rightGerm d v path h ((older_dates y).trans last) a).1
    rw [m] at r₀
    contradiction)
  exact ⟨c.leftPosition d l m,i,h,r,q,c,l,k,m,y⟩

end Boundary

end
end Gacs.Paper.Gap15
