module

public import Gacs.Paper.Control.Wake

/-! The robust-medium guard for §10 and the actual fully occupied bottom application in L. This proof distinguishes erasing a misaligned sleeper from killing a live letter. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s))

/-- A live input can retire into a latent cell. It cannot disappear into a vacancy. -/
theorem living_stays (p : i.center.2.kind.live) : (living i).kind ≠ .vac := by
  unfold living
  cases timerOut i with
  | none => exact (by decide : Kind.latent ≠ .vac)
  | some d =>
    dsimp only
    split
    · unfold finish
      split
      · exact (by decide : Kind.latent ≠ .vac)
      exact (by decide : Kind.member ≠ .vac)
    exact p.1

/-- The only vacancy from a latent input has a nonadjacent, live initiator. -/
theorem sleeper_erased {e : Edit s} (y : i.center.2.kind = .latent) (w : Wake i e)
    (k : e.kind = .vac) : ∃ j, (i.side j).2.kind.live ∧ i.adjacent j = false := by
  cases w with
  | gone j n a => exact ⟨j,a,n⟩
  | hold => exact False.elim (Kind.noConfusion (y.symm.trans k))
  | start => exact False.elim (Kind.noConfusion (show Kind.germ = .vac from k))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .vac from k))
  | expand _ _ _ _ _ _ _ c => exact False.elim (c.1.1 k)

/-- An actual erasure has a marked, dormant predecessor.
The same physical sender which will have to refill the vacancy
is live, not dying and still holds a facing raw request. -/
theorem licensed (p : i.center.2.kind ≠ .vac) (q : (step s i).kind = .vac) :
    i.center.2.kind = .latent ∧ i.center.2.death.dying = true ∧ clears i := by
  rw [step,update,commit_kind] at q
  have m : (masked i).center.2.kind ≠ .vac := p
  by_cases l : (masked i).center.2.kind = .latent
  · rw [change,ite_eq_right m,ite_eq_left l,dormant] at q
    split at q
    · split at q
      · exact False.elim (Kind.noConfusion (show Kind.germ = .vac from q))
      rename_i y
      split at q
      · rename_i e
        obtain ⟨j,a,b⟩ := e
        have v : (i.side j).2.kind.live := by
          by_contra off
          apply b.1.1
          simp only [masked,ite_eq_right off]
          rfl
        refine ⟨l,Bool.eq_true_of_not_eq_false y,j,?_,?_⟩
        · simpa only [masked,ite_eq_left (And.intro p v)] using a
        simpa only [masked,ite_eq_left v] using b
      split at q
      · exact False.elim (Kind.noConfusion (show Kind.germ = .vac from q))
      exact False.elim (Kind.noConfusion (l.symm.trans q))
    contradiction
  rw [change,ite_eq_right m,ite_eq_right l] at q
  exact False.elim (living_stays _ ⟨m,l⟩ q)

/-- A vacancy emitted from an occupied center has a misaligned initiator in the unmasked input. -/
theorem erased (p : i.center.2.kind ≠ .vac) (q : (step s i).kind = .vac) :
    ∃ j, (i.side j).2.kind.live ∧ i.adjacent j = false := by
  rw [step,update,commit_kind] at q
  have m : (masked i).center.2.kind ≠ .vac := p
  by_cases l : (masked i).center.2.kind = .latent
  · obtain ⟨j,r,k⟩ := sleeper_erased _ l (change_latent _ (masked_pure i) l) q
    have v : (i.side j).2.kind.live := by
      by_contra e
      have a : ((masked i).side j).2.kind = .vac := by
        simp only [masked,ite_eq_right e]
        rfl
      exact r.1 a
    exact ⟨j,v,by simpa only [masked,ite_eq_left (And.intro p v)] using k⟩
  rw [change,ite_eq_right m,ite_eq_right l] at q
  exact False.elim (living_stays _ ⟨m,l⟩ q)

/-- Fully occupied adjacent inputs cannot write a vacancy. This includes hidden latent neighbors. -/
theorem full (p : i.center.2.kind ≠ .vac) (_a : ∀ j, (i.side j).2.kind ≠ .vac)
    (l : i.center.2.kind = .latent → ∀ j, i.adjacent j = true) : (step s i).kind ≠ .vac := by
  intro k
  obtain ⟨j,_,f⟩ := erased i p k
  exact Bool.noConfusion ((l (licensed i p k).1 j).symm.trans f)

end
end Gacs.Paper.Control
