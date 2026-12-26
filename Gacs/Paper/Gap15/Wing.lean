module

public import Gacs.Paper.Gap15.Strong

/-! G → 15.16. Recover opposing displacement from physical 14.20 donor calls, without assuming a waiting-time bound on member healing. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {o : ℤ} {T : Time} {m i j : ℕ}

namespace EdgeTrace
variable (r : EdgeTrace (band A o) false T m)

def spot (i : ℕ) := physical A o (-r.x i)

/-- A rightward animation on the opposing edge uses
the old edge itself as the physical left donor. -/
theorem previous (e : A.M.B = s.B) (h : r.x (i+1) = r.x i-1) :
    near A (r.spot (i+1)) false = r.spot i := by
  simp [spot,near,physical,Ten.shift,e,h]; ring

/-- A witness for each advance and its nested returns.
Only local observations at actual calls and support at the
same parent are required. The left trace need not itself
have a destruction-time estimate. -/
structure Wing (d : Protocol p) (r : EdgeTrace (band A o) false T m) where
  width : A.M.B = s.B
  read : ℕ → Time
  installed : ∀ i < m, r.x (i+1) = r.x i-1 →
    Ingress A (r.spot (i+1)) (read i) (r.t (i+1)) false ∧
    (atCell A ⟨r.spot (i+1),r.t (i+1)⟩).kind = .member ∧
    switch A.h (r.spot (i+1)) (r.t (i+1)) ∧
    read i < r.t (i+1) ∧ r.t (i+1) < read i+A.M.P.upper ∧
    (∃ a, Vacated d.wait (r.spot (i+1)) a (read i)) ∧
    Checked A (r.spot i) (read i) (r.t (i+1))
  watch : ∀ j i, j < i → i < m → r.x (j+1) = r.x j-1 →
    r.x (i+1) = r.x i-1 → r.visit (j+1) i →
    p.Watch (r.spot i) (r.t (j+1)) (read i)

variable {r} {d : Protocol p}
namespace Wing
variable (v : Wing d r)

def count (i : ℕ) := (p.repair (A.h (r.spot i) (v.read i))).healing.val

/-- The entry call has spare healing capacity and charges the
new physical child one unit, even for a later return. -/
theorem issued (h : i < m) (a : r.x (i+1) = r.x i-1) :
    v.count i < healSpan ∧
    (p.repair (A.h (r.spot (i+1)) (r.t (i+1)))).healing.val = v.count i+1 := by
  obtain ⟨b,k,_⟩ := v.installed i h a
  obtain ⟨_,_,offer,_,y⟩ := b.issued k d.heal
  rw [r.previous v.width a] at offer y
  exact ⟨offer.2.2.2.1,y⟩

/-- A later observed donor that was previously installed on
this very excursion must have been read in its new lifetime.
Its healing count therefore increases between nested calls. -/
theorem nested (e : j < i) (l : i < m) (f : r.x (j+1) = r.x j-1)
    (h : r.x (i+1) = r.x i-1) (a : r.visit (j+1) i) :
    v.count j < v.count i := by
  obtain ⟨y,k,_,q,t,⟨_,z⟩,guard⟩ := v.installed i l h
  rw [←r.previous v.width h] at guard
  have safe := (d.together y k z guard q.le t).1
  rw [r.previous v.width h] at safe
  obtain ⟨b,_,sw,old,_⟩ := v.installed j (e.trans l) f
  have past : r.t (j+1) ≤ r.t (i+1) := by
    suffices ∀ k, j+1 ≤ k → k ≤ m → r.t (j+1) ≤ r.t k from this _ (by omega) l
    intro k w
    induction k,w using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun g => (ih (by omega)).trans (r.strict k g).le
  have site : r.spot (j+1) = r.spot i := by rw [spot,spot,a.2.1]
  have date := b.earlier old past (by rw [site]; exact safe)
  rw [site] at sw
  have carry := (v.watch j i e l f h a).count date sw
  have spent := (v.issued (e.trans l) f).2
  rw [site,←carry] at spent
  exact spent.ge

include v in
/-- Regardless of how long it ran, the left recovery front
cannot advance to the right by more than the healing span. -/
theorem bound : -r.x m ≤ -r.x 0 + (healSpan:ℤ) := by
  have h := r.backstop v.count (fun _ l a => (v.issued l a).1)
    (fun _ _ g u k e a => v.nested g u k e a)
  omega

end Wing
end EdgeTrace

end
end Gacs.Paper.Gap15
