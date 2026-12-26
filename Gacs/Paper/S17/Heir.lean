module

public import Gacs.Paper.S17.HeldCharge

/-! G → §16.3. Order actual grant lines against the old cells surviving at the beginning of a short protected window. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- The integer denotes the number of pitches inward from
one disputed coordinate. The sign is the donor side. -/
structure Rim where
  place : ℕ → ℤ
  side : Bool

variable {r : Rim}

def levelAt (p : Gap15.Fields A) (r : Rim) (i : ℕ) (t : Time) :=
  loadAt p ⟨r.place i,t⟩

/-- Root q is the original source of the member at i.
A step uses a real 14.20 grant into an interrupted column,
retaining its load increase in the short time interval.
The last two indices are observation time and root number. -/
inductive Heir (p : Gap15.Fields A) (r : Rim) (o : ℤ) (a : Time) :
    ℕ → Time → ℕ → Prop
  | old {i : ℕ} {t : Time} (date : a < t) (now : belonging A o (r.place i) t)
      (intact : Column.unbroken A (r.place i) a t) : Heir p r o a i t i
  | child {i q : ℕ} {t u v : Time} (grant : Taken A (r.place i) a t o u v r.side)
      (read : u = issuedOn A (r.place i) a o r.side v)
      (broken : ¬Column.unbroken A (r.place i) a t)
      (load : levelAt p r i t = levelAt p r (i+1) u+1)
      (prev : Heir p r o a (i+1) u q) : Heir p r o a i t q

namespace Heir
variable (c : Heir p r o a i t q)
include c

/-- A present witness is dated after the beginning of the scan
and has the asserted origin. -/
theorem current : a < t ∧ belonging A o (r.place i) t := by
  cases c with
  | old l k => exact ⟨l,k⟩
  | child k => exact ⟨k.first.trans (k.prior.trans_le k.latest),k.kept _ ⟨k.latest,le_rfl⟩⟩

/-- The load pays for every intervening site, with no need
to assume that the root started with an empty counter. -/
theorem distance : i ≤ q ∧ q ≤ i+levelAt p r i t := by
  induction c with
  | old => omega
  | child _ _ _ _ _ ih => omega

/-- The address at an actual member cannot have been reached
from more than one healing span away. -/
theorem limited : q ≤ i+healSpan :=
  c.distance.2.trans (Nat.add_le_add_left (load_bound p _) i)

end Heir

/-- Cooling at a held original cell, over the inspected pitches.
It is a consequence of the vertical write on a clean column. -/
def Cooling (p : Gap15.Fields A) (r : Rim) (a b : Time) (n : ℕ) :=
  ∀ i ≤ n, ∀ u v, a < u → u ≤ v → v ≤ b →
    (atCell A ⟨r.place i,u⟩).kind.live →
    Column.unbroken A (r.place i) u v → levelAt p r i v ≤ levelAt p r i u

/-- Following the same coordinate forward, root numbers can
only increase inward. If they agree, the later load cannot be
larger. This also covers two separate lives at one site. -/
theorem Heir.ordered {n k : ℕ} (c : Heir p r o a i t q)
    (law : Protocol p) (d : Cooling p r a b n)
    (h : Heir p r o a i u k) (short : q ≤ n)
    (tm : t ≤ u) (done : u ≤ b) :
    q ≤ k ∧ (q = k → levelAt p r i u ≤ levelAt p r i t) := by
  induction c generalizing u k with
  | @old i t w l _ =>
    have dist := h.distance.1
    refine ⟨dist,?_⟩
    rintro rfl
    have live : (atCell A ⟨r.place i,t⟩).kind.live := by rw [l.2]; trivial
    apply d i short _ _ w tm done live
    cases h with
    | old _ _ z => exact fun v h m => z _ ⟨w.trans h.1,h.2⟩ m
    | child _ _ _ _ prev => have := prev.distance.1; omega
  | @child i q t w z e first broke pay c ih =>
    cases h with
    | old _ _ steady =>
      exact (broke fun _ h => steady _ ⟨h.1,h.2.trans tm⟩).elim
    | @child _ k _ u' v' g next _ spent h =>
      have le : w ≤ u' := by
        rcases e.ordered law g tm with eq|early
        · rw [first,next,eq]
        exact (e.prior.trans_le early).le
      obtain ⟨root,level⟩ := ih h short le (g.prior.le.trans (g.latest.trans done))
      exact ⟨root,fun same => by rw [pay,spent]; exact Nat.add_le_add_right (level same) 1⟩

end
end Gacs.Paper.Seventeen.Locus
