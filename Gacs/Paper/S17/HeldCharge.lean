module

public import Gacs.Paper.S17.OrientedBirth
public import Gacs.Paper.S17.LeaderPersistence

/-! G → F. Control 14.22 never raises a continuing live letter's cost, including at a change of work period. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Repeated live switches cannot increase Healing. Neither
Cut nor the program's choice of register changes this comparison. -/
theorem Holding.nonrise (c : Holding A x u v) (r : ClearClock p q) :
    loadAt p ⟨x,v⟩ ≤ loadAt p ⟨x,u⟩ := by
  change (p.repair (A.h x v)).healing.val ≤ (p.repair (A.h x u)).healing.val
  rw [← c.first,← c.last]
  have h (k : ℕ) (bound : k ≤ c.n) :
      (p.repair (c.letters k)).healing.val ≤ (p.repair (c.letters 0)).healing.val := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      obtain ⟨⟨i,e,act⟩,live,next⟩ := c.move k bound
      have now : (p.repair i.center).kind.live := by rw [e,p.actor]; exact live
      have later : (p.repair (c.letters (k+1))).kind.live := by rw [p.actor]; exact next
      obtain ⟨w,eq,_,s⟩ := r.update i _ act now later
      have g := congrArg (fun z => z.1.val) s
      change (clearStep _ _ _).1.val = (p.repair (c.letters (k+1))).healing.val at g
      rw [←g,clearStep]
      dsimp only
      split
      · exact Nat.zero_le _
      change (p.repair w.center).healing.val ≤ _
      rw [eq,e]
      exact ih (by omega)
  exact h c.n le_rfl

/-- A live sample followed by no switched death remains live
at every later instant of the interval. -/
theorem persists (d : Ground A) (alive : (atCell A ⟨x,u⟩).kind.live)
    (held : Column.unbroken A x a b) (early : a ≤ u) (l : u ≤ t) (r : t ≤ b) :
    (atCell A ⟨x,t⟩).kind.live := by
  obtain ⟨v,end',sw,eq,last⟩ := Thirteen.latest d.regular.right d.regular.finite x t
  rcases lt_or_ge u v with later|small
  · change (A.F (A.h x t)).kind.live
    rw [eq]
    exact held v ⟨early.trans_lt later,end'.trans r⟩ sw
  have eq : A.h x t = A.h x u := by
    by_contra no
    obtain ⟨j,h,k,g⟩ := change_between d.regular.right l no
    exact h.not_ge ((last _ k g).trans small)
  change (A.F (A.h x t)).kind.live
  rw [eq]
  exact alive

/-- The short scan has a paid warm-up before the chosen root.
Here the unbroken predicate is needed only after that root. -/
theorem Column.held_nonrise (c : Column A x a b) (d : ClearClock p q)
    (first : a+A.M.P.upper < u) (order : u ≤ v) (stop : v ≤ b)
    (live : (atCell A ⟨x,u⟩).kind.live) (safe : Column.unbroken A x u v)
    (seen : viewed A x u) (span : b ≤ a+reachSpan s) :
    loadAt p ⟨x,v⟩ ≤ loadAt p ⟨x,u⟩ := by
  obtain ⟨w⟩ := c.lifetime (z':=⟨x,v⟩) order
    (fun _ h => persists c.ground live safe le_rfl h.1 h.2) first stop seen span
  exact w.nonrise d

end
end Gacs.Paper.Seventeen.Locus
