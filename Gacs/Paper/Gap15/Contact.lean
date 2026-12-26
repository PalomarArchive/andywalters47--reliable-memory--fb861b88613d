module

public import Gacs.Paper.Gap15.Mortality

/-! G → 15.16 via 14.18. From donor reads and local death service to a continuously live giver despite asynchronous switches. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {u t : Time} {k : S → Bool} {j : Bool}

/-- The guard and visibility requirements of 14.18 without
any premise about survival of the donor. -/
structure Window (A : Scene s S D) (x : ℤ) (j : Bool) (u t : Time) : Prop where
  tests : ∀ b, u < b → b ≤ t → switch A.h x b → Fourteen.guard A.M A.h x b true
  hidden : ∀ b, u < b + A.M.P.upper → b < t →
    ¬seenLetter A.M.L (A.h (Ten.shift x j A.M.B) b)

namespace Window

/-- A shorter interval ending before installation uses only
the corresponding prefix of the visibility and test conditions. -/
theorem flight (r : Window A x j u t) {b : Time} (l : b ≤ t)
    (survives : ∀ y ∈ Set.Icc u b, (A.F (A.h x y)).kind.live) :
    Seventeen.InFlight A x j u b :=
  ⟨fun _ a c => survives _ ⟨a,c⟩,
   fun _ a c => r.tests _ a (c.trans l),
   fun _ a c => r.hidden _ a (c.trans_le l)⟩

/-- The mark prevents a surviving first switch from moving
the donor to a fatal cut. Die cannot finish in the remaining
switch. In this argument continued life is derived for the whole
lag, including its right endpoint, using only earlier life. -/
theorem safeMember (r : Window A x j u t) (a : Ground A) (d : DieTable A)
    (p : Seventeen.MemberUpdates A k)
    (m : (A.F (A.h x u)).kind = .member)
    (i : ¬endCell j (A.F (A.h x u)).toHead)
    (g : (A.F (A.h x u)).dying.self = false)
    (z : (A.F (A.h x u)).frozen.val ≠ 0)
    (o : ¬((A.F (A.h x u)).doomed = true ∧ s.U-2*s.Q < (A.F (A.h x u)).age.val))
    (lim : t ≤ u+2*A.M.P.lower) : Seventeen.InFlight A x j u t := by
  have live : (A.F (A.h x u)).kind.live := by simp [m,Kind.live]
  have risk : ¬terminal (A.F (A.h x u)) := by
    rintro ⟨e,f|⟨h,_⟩⟩
    · apply o
      unfold cut at e
      have c := (stages s).1
      refine ⟨f,?_⟩
      unfold Level.U at e ⊢
      omega
    rw [m] at h
    contradiction
  apply r.flight le_rfl
  refine shortHold a lim (fun _ h w => arm_self _ (r.tests _ h.1 h.2 w))
    (fun v => (A.F v).kind.live) (fun _ l => (a.letters _ l).1) live ?_ ?_
  · exact fun _ e => d.stays e live risk (fun y => (d.loadedSafe _ live g y).trans' (by decide))
  intro b h safe w y v
  have still := safe b ⟨h.1.le,le_rfl⟩
  have core := Seventeen.retained_donor a (r.flight h.2 safe) p m i z h.1.le
  apply d.stays v still _ (d.paid w live g still)
  rintro ⟨cut',f|⟨h',_⟩⟩
  · rw [core.2.2.2] at cut'
    exact risk ⟨cut',Or.inl (d.stable _ _ w m still cut' f)⟩
  exact (by simp : Kind.member ≠ .germ) ((core.1.trans m).symm.trans h')

end Window

end
end Gacs.Paper.Gap15
