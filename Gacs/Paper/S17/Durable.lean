module

public import Gacs.Paper.S17.Offspring
public import Gacs.Paper.Gap15.GermStop

/-! Lemma 17.2(1) → §20.2. Any Member or other live
letter within a prescribed distance of Finish in a detached
area has a live vertical predecessor. Count the whole
activation delay, including an earlier opposite germ. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell ageAt)
open Gap15 (Protocol Table stopAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t u : Time} {f : Gap15.Fields A} {n : ℕ}

def durable (z : Cell s) (n : ℕ) :=
  z.kind = .member ∨ s.U-1 ≤ z.age.val+n

/-- Width, issuing gates and calendar on the one physical
machine. A large Q pays for the remaining short backward
run before any ordinary growth can reach Finish. -/
structure Scan (f : Gap15.Fields A) (I : Set ℤ) (a T : Time) extends Clearing A I a T where
  work : Protocol f
  strict : Strict f
  germ : Gap15.germOrders A
  width : A.M.B = s.B
  ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower
  room : 100000 ≤ s.Q

/-- The last 40,000 age steps lie wholly after both
the adjusted cutoff and the later original one. -/
theorem Scan.reserve (b : Scan f I a T) (k : n ≤ 40000) :
    stopAt s+n < s.U-1 ∧ s.stop+n < s.U-1 := by
  have p := b.room
  have g := Gap15.stop_le s
  unfold Level.U
  omega

namespace Scan
variable (b : Scan f I a T)
include b

/-- An early post-damage occupant created from a nonliving
site is neither a detached member nor an extension or germ
in the final 40,000 ages. -/
theorem no_birth (g : Detached A I a ⟨x,t⟩) (v : durable (atCell A ⟨x,t⟩) n)
    (k : n ≤ 40000) (e : a+46*A.M.P.upper < t) (d : t ≤ T)
    (act : Gap15.producedAt A x u t) (held : Gap15.holdsUntil A x u t)
    (l : u ≤ t) (h : t < u+A.M.P.upper) : (atCell A ⟨x,u⟩).kind.live := by
  by_contra m
  have cap := (b.reserve k).1
  have o := b.work.table
  rcases v with v|v
  · obtain ⟨j,q⟩ := (o.inward act held m g.live (Or.inr v)).resolve_left (by simp [v])
    exact b.no_grant b.work b.strict g v e d q l h
  by_cases mem : (atCell A ⟨x,t⟩).kind = .member
  · obtain ⟨j,q⟩ := (o.inward act held m g.live (Or.inr mem)).resolve_left (by simp [mem])
    exact b.no_grant b.work b.strict g mem e d q l h
  by_cases germ : (atCell A ⟨x,t⟩).kind = .germ
  · rcases o.inward act held m g.live (Or.inl germ) with ⟨_,fresh⟩|⟨j,q⟩
    · change (atCell A ⟨x,t⟩).age.val = 0 at fresh
      omega
    obtain ⟨early,_,y⟩ := past_ready (b.margin x g.here) e d l h
    have h₀ := q.germWish germ
    have full : A.M.P.upper ≤ u := by
      rw [two_mul] at early
      exact le_add_self.trans early
    obtain ⟨_,_,_,auth⟩ := Gap15.recent_input b.ground (y j).prior
      (by rw [h₀.1]; trivial) full
    have age : (atCell A ⟨x,t⟩).age.val ≤ stopAt s := by
      change (ageAt A ⟨x,t⟩).val ≤ stopAt s
      rw [← (q.copy o b.width).2.2.2]
      exact b.germ.cap o auth h₀.1 h₀.2
    omega
  have y : (atCell A ⟨x,t⟩).age.val ≤ stopAt s :=
    o.early act m g.live ((Gap15.cases_live g.live germ).resolve_left mem)
  omega

/-- A surviving physical transition keeps the colony index
even when Finish changes the raw origin. Going one step
backward costs at most a single age for a nonmember. -/
theorem retain (g : (atCell A ⟨x,t⟩).kind.live)
    (r : (atCell A ⟨x,u⟩).kind.live) (v : durable (atCell A ⟨x,t⟩) n)
    (act : Gap15.producedAt A x u t) :
    index (atCell A ⟨x,u⟩).toHead = index (atCell A ⟨x,t⟩).toHead ∧
    durable (atCell A ⟨x,u⟩) (n+1) := by
  have q := Table.vertical act r g
  rcases b.work.table.switch _ _ q with h|h
  · have h₀ : (atCell A ⟨x,u⟩).addr = (atCell A ⟨x,t⟩).addr := h.2
    refine ⟨by rw [index,index,h₀],?_⟩
    by_cases m : (atCell A ⟨x,u⟩).kind = .member
    · exact Or.inl m
    have y : (atCell A ⟨x,t⟩).age.val ≤ (atCell A ⟨x,u⟩).age.val+1 :=
      b.work.table.unit q m
    have p := v.resolve_left (fun e => m (h.1.trans e))
    exact Or.inr (by omega)
  obtain ⟨old,_,here,_⟩ := Fifteen.finish_survives h g
  have a₀ : (atCell A ⟨x,t⟩).addr.val = index (atCell A ⟨x,u⟩).toHead := here
  have y : (atCell A ⟨x,u⟩).age.val = s.U-1 := old
  refine ⟨?_,Or.inr (by omega)⟩
  conv_rhs => rw [index,a₀]
  exact (Int.emod_emod _ _).symm

end Scan

end
end Gacs.Paper.Seventeen
