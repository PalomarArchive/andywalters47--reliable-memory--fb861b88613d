module

public import Gacs.Paper.S17.Clean
public import Gacs.Paper.S17.PurgeService

/-! 17.2 → Returns.step. After the loss of a newly
installed member the actual parent either expires on its
own marked exposure or is observed without exposure while
still marked throughout the interval since the child's loss. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (ClearClock Protocol near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {i : ℕ}
    {u v d t b : Time} {f : Gap15.Fields A} {q : ℕ} {j : Bool}

/-- Concurrent 14.3 call on an already marked, exposed
member. The antecedent involves the input only. The
ordinary 15.1 call remains active. -/
def priorityKill (f : Gap15.Fields A) (w : Purging A) :=
  ∀ i z, Ten.produced A.M.L A.M.Tr i z → Gap15.Fields.physical (A := A) i →
    (f.repair i.center).kind = .member →
    (f.repair i.center).decaying = true → anyExposed (f.input i) →
    (A.F z).kind.live → Fourteen.next (meter A.F w.phase i.center) =
      some (meter A.F w.phase z)

def decayAt (f : Gap15.Fields A) (x : ℤ) (u : Time) :=
  (f.repair (A.h x u)).decaying = true

def releasedBy (f : Gap15.Fields A) (x : ℤ) (d t : Time) :=
  ∃ i ∈ Set.Icc d t, ¬anyExposed (readAt f x i) ∧
    ∀ y ∈ Set.Icc d i, decayAt f x y

/-- Join two tests on the same member through a shared date. -/
theorem MemberRun.paste (r : MemberRun A x u d) (p : MemberRun A x d t) :
    MemberRun A x u t := by
  refine ⟨r.ground,r.first.trans p.first,?_,?_⟩
  · intro a h
    rcases le_total a d with k|k
    · exact r.live _ ⟨h.1,k⟩
    exact p.live _ ⟨k,h.2⟩
  intro a h
  rcases le_total a d with k|k
  · exact r.tests _ ⟨h.1,k⟩
  exact p.tests _ ⟨k,h.2⟩

namespace JoinedArm
variable (r : JoinedArm f x j u v d)
    (p : Protocol f) (c : ClearClock f q)
    (age : v+2*A.M.P.upper ≤ d) (z : d ≤ v+(q:Time)*A.M.P.lower)
include r p c age z

/-- A first cancellation must be caused by a real
unexposed read since the loss. A stale read from the
higher child, even if still in flight, cannot cancel it. -/
theorem cancel (positive : positiveArms f) (h : MemberRun A (near A x j) d t)
    (g : ¬decayAt f (near A x j) t) :
    releasedBy f (near A x j) d t := by
  let y := near A x j
  obtain ⟨b,l,e,_,off,prior₀⟩ := firstExit h.ground.regular.right h.ground.regular.finite
    (x:=y) (a:=d) (t:=t) (P:=fun s => (f.repair s).decaying = true)
    h.first (r.flagged positive p c age z) g
  have a := r.main.paste (h.until l.le e)
  obtain ⟨i,i₀,k,o,write⟩ := a.latest ((add_le_add_left r.ordered _).trans (age.trans l.le))
  have act := c.active _ _ write ⟨atTime A.h i,near A x j,rfl⟩ (by
    change (f.repair (A.h (near A x j) i)).kind.live
    rw [f.actor]; exact a.active ⟨i₀,k.le⟩)
    (by rw [f.actor]; exact a.active ⟨a.first,le_rfl⟩)
  have charge : anyExposed (readAt f y i) ∨ Fourteen.higher (readAt f y i) →
      Gap15.repairControl (readAt f y i) (f.delay (A.h y i)) =
      ((f.repair (A.h y b)).healing,(f.repair (A.h y b)).decaying,f.delay (A.h y b)) := act
  have late : d ≤ i := by
    by_contra! early
    have c₀ := le_of_add_le_add_right ((age.trans l.le).trans o.le)
    exact off (r.writes positive p c z c₀ early a k.le write (fun s => by
      have part : JoinedArm f x j u v i := ⟨r.grant,r.started,r.ordered,
        r.main.until (r.ordered.trans c₀) early.le,fun b h e => r.fresh b h (e.trans early),
        fun b h e => r.front b h (e.trans early),fun b h e => r.back b h (e.trans early),
        fun b h e => r.calm b h (e.trans early)⟩
      exact part.flagged positive p c s (early.le.trans z)))
  refine ⟨i,⟨late,k.le.trans e⟩,?_,fun u l₀ => prior₀ _ l₀.1 (l₀.2.trans_lt k)⟩
  intro open₀
  have flag := (Gap15.slow_mark _ (f.delay (A.h y i)) open₀).2.1.mpr
    (Or.inl (prior₀ i late k))
  rw [charge (Or.inl open₀)] at flag
  exact off flag

/-- A surviving supported parent has an actual return
contact within 266 upper periods. The parent remains
marked until at least the observed contact. -/
theorem release (positive : positiveArms f) {w : Purging A} (fast : priorityKill f w)
    (h : MemberRun A (near A x j) d t) (long : d+266*A.M.P.upper ≤ t) :
    releasedBy f (near A x j) d t := by
  by_contra no
  have flag : ∀ y ∈ Set.Icc d t, decayAt f (near A x j) y := by
    intro y b
    by_contra g
    obtain ⟨i,e,l,b₀⟩ := r.cancel p c age z positive (h.until b.1 b.2) g
    exact no ⟨i,⟨e.1,e.2.trans b.2⟩,l,b₀⟩
  refine w.paid h.run (fun _ l e => h.active ⟨l,e⟩) long ?_
  intro i v₀ l e write live
  have open₀ : anyExposed (readAt f (near A x j) i) := by
    by_contra closed
    exact no ⟨i,⟨l,e⟩,closed,fun _ k => flag _ ⟨k.1,k.2.trans e⟩⟩
  exact fast _ _ write ⟨atTime A.h i,near A x j,rfl⟩ (by
    change (f.repair (A.h (near A x j) i)).kind = .member
    rw [f.actor]; exact h.live _ ⟨l,e⟩) (flag _ ⟨l,e⟩) open₀ live

end JoinedArm

end
end Gacs.Paper.Seventeen
