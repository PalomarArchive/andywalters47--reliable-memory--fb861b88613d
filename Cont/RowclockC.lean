module

public import Cont.RowclockA
public import Cont.RowclockB
public import Cont.ExtinctE

/-! **The speed limit of a retired row.** In a window, a row of Q members which all stand, not frozen, under the late order (or all
below the last age): the ages climb toward the centre (`Rowclock`), the centre reaches the last age within 270·Q upper dwells and
leaves at its next call. So the row does not stand for (270·Q+2)·highN dates: `brisk`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ T K : ℕ}

/-- The age of the cell at the pitch k of the row. -/
def rowAge (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (n : ℕ) : ℕ := (j.A.F (j.A.h (pt j z k) (date a n))).age.val

/-- The calls left to the next age. -/
def rowLeft (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (n : ℕ) : ℕ := marchLeft (j.data (pt j z k) (date a n)).marchWait

/-- From m₀ to N the Q claims of the base stand and are not frozen, each under the order to retire or below the last
age; and at each date all have a positive age (as under a late order) or all are below the last age (no cut). -/
structure Lined (j : Stage p d) (z : ℤ) (a m₀ N : ℕ) : Prop where
  row : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q →
    claim j z k (date a i) ∧ (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 ∧
      ((j.A.F (j.A.h (pt j z k) (date a i))).doomed = true ∨ (j.A.F (j.A.h (pt j z k) (date a i))).age.val < j.s.U-1)
  cut : ∀ i, m₀ ≤ i → i ≤ N → (∀ k : ℤ, 0 ≤ k → k < j.s.Q → 1 ≤ rowAge j z a k i) ∨
    ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i+1 < j.s.U

section counts
variable {s : Level}

/-- One for a member. -/
def isMember (y : Control.D s) : ℕ := if y.kind = .member then 1 else 0

theorem isMember_le (y : Control.D s) : isMember y ≤ 1 := by unfold isMember; split_ifs <;> omega

end counts

namespace Window
variable (W : Window j z a N)
include W

/-- **Each call in a run of dates of a member does its work.** -/
theorem served (k0 : 0 ≤ k) (kQ : k < j.s.Q) (work : Control.D j.s → ℕ) (size : ∀ y, work y ≤ K)
    (mn : m+(K+1)*highN j.s ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i))
    (act : ∀ i, m ≤ i → i ≤ n → ∀ b : Time, (∀ y, j.A.h y b = j.A.h y (date a i)) → ∀ y : Control.D j.s,
      Control.Follows (j.inputAt (pt j z k) b) y → work y = 0 ∨ work y < work (j.data (pt j z k) (date a i))) :
    work (j.data (pt j z k) (date a n)) = 0 := by
  have g := j.ground
  have run : Fourteen.IntervalChecks j.A.M j.A.h (pt j z k) (date a m) (date a n) := by
    refine ⟨g.tests,g.regular.right,g.regular.finite,fun b l h => ?_,fun b l h => ?_⟩
    · obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
      rw [s]
      exact (g.letters _ (by rw [show (j.A.F (j.A.h (pt j z k) (date a i))).kind = .member from all i q e]; trivial)).1
    · exact W.guards (by omega) (by omega) ((date_le.mpr (Nat.zero_le _)).trans l) (h.trans (date_le.mpr nN))
  refine Fourteen.ready run (work := fun y => work (j.cell y).2) (fun _ => size _) ?_ ?_
  · intro b y l r action
    obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) l r
    have key := act i mi iN b s _ (j.physical _ _ _ action)
    change work (j.cell y).2 = 0 ∨ work (j.cell y).2 < work (j.cell (j.A.h (pt j z k) b)).2
    rw [s (pt j z k)]
    exact key
  · change date a m+((K:Time)+1)*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+(K+1)*highN j.s ≤ a+n)

/-- After a call of a member of the row which stays one the counter is not spoiled: at most 132 calls are left. -/
theorem counter_fresh (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 2*highN j.s ≤ n) (nN : n ≤ N)
    (row : ∀ i, n ≤ i+highN j.s → i ≤ n → claim j z k (date a i) ∧ (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 ∧
      ((j.A.F (j.A.h (pt j z k) (date a i))).doomed = true ∨ (j.A.F (j.A.h (pt j z k) (date a i))).age.val < j.s.U-1)) :
    rowLeft j z a k n ≤ 132 := by
  obtain ⟨u,w,C,wn,nw,stay⟩ := W.last_call (k := k) (n := n) (by omega) (by omega) late nN (row n (by omega) le_rfl).1.1
  have S := C.spread
  have uw := C.lt
  obtain ⟨c0,cold,md⟩ := row (w-1) (by omega) (by omega)
  obtain ⟨c1,_,_⟩ := row w (by omega) wn
  have mem : (j.A.F (j.A.h (pt j z k) (date a (w-1)))).kind = .member := c0.1
  have held : j.A.h (pt j z k) (date a (w-1)) = j.A.h (pt j z k) (date a u) := S.2.2.1 (w-1) (by omega) (by omega)
  have en : j.data (pt j z k) (date a n) = j.data (pt j z k) (date a w) := congrArg (fun q => (j.cell q).2) (stay n wn le_rfl)
  rw [held] at cold md mem
  have st : marchLeft (j.data (pt j z k) (date a w)).marchWait ≤ 132 :=
    calm_fresh (j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made) mem c1.1 cold md
  unfold rowLeft
  rw [en]
  exact st

/-- **The counter of a member by dates**, while it keeps one age below the last: each upper dwell has a commit, and its read is less
than an upper dwell before it. -/
theorem mem_ticks (k0 : 0 ≤ k) (kQ : k < j.s.Q) (early : highN j.s ≤ m) (nN : n ≤ N)
    (row : ∀ i, m ≤ i → i ≤ n → claim j z k (date a i) ∧ (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 ∧
      ((j.A.F (j.A.h (pt j z k) (date a i))).doomed = true ∨ (j.A.F (j.A.h (pt j z k) (date a i))).age.val < j.s.U-1))
    (ages : ∀ i, m ≤ i → i ≤ n → rowAge j z a k i = rowAge j z a k m) (low : rowAge j z a k m+1 < j.s.U)
    (keep : ∀ b, m ≤ b → b ≤ n → rowLeft j z a k b ≤ max (rowLeft j z a k m) 65) :
    Ticks (highN j.s) m n (rowLeft j z a k) (fun i => ∀ dir, Ext.looseAt j (pt j z k) (date a i) dir) := by
  refine ⟨fun i mi iN => ?_,keep⟩
  obtain ⟨u,w,C,wi,iw,stay⟩ := W.last_call (k := k) (n := i) (by omega) (by omega) (by omega) (by omega)
    (row i (by omega) iN).1.1
  have S := C.spread
  have uw := C.lt
  obtain ⟨c0,cold,md⟩ := row (w-1) (by omega) (by omega)
  obtain ⟨c1,_,_⟩ := row w (by omega) (by omega)
  have mem : (j.A.F (j.A.h (pt j z k) (date a (w-1)))).kind = .member := c0.1
  have held : j.A.h (pt j z k) (date a (w-1)) = j.A.h (pt j z k) (date a u) := S.2.2.1 (w-1) (by omega) (by omega)
  have e : j.data (pt j z k) (date a (w-1)) = j.data (pt j z k) (date a u) := congrArg (fun q => (j.cell q).2) held
  have ei : j.data (pt j z k) (date a i) = j.data (pt j z k) (date a w) := congrArg (fun q => (j.cell q).2) (stay i wi le_rfl)
  have aw := ages w (by omega) (by omega)
  have aw1 := ages (w-1) (by omega) (by omega)
  have au : rowAge j z a k (w-1) = (j.A.F (j.A.h (pt j z k) (date a u))).age.val := by unfold rowAge; rw [held]
  rw [held] at cold md mem
  have st := calm_owed (j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made) mem c1.1 cold md
  have a2 : rowAge j z a k w = (j.A.F (j.A.h (pt j z k) (date a u))).age.val →
      marchLeft (j.data (pt j z k) (date a w)).marchWait ≤ max (marchLeft (j.data (pt j z k) (date a u)).marchWait-1) 65 ∧
        (unheld (cells (j.inputAt (pt j z k) (date a u))) → (j.A.F (j.A.h (pt j z k) (date a u))).age.val < j.s.U-1 →
          marchLeft (j.data (pt j z k) (date a w)).marchWait < marchLeft (j.data (pt j z k) (date a u)).marchWait) := st.2
  have a3 := a2 (by omega)
  refine ⟨u,w,uw,by omega,wi,iw,S.2.1,?_,fun fr => ?_⟩
  · unfold rowLeft
    rw [ei,e]
    exact a3.1
  · unfold rowLeft
    rw [ei,e]
    exact a3.2 (Ext.unheld_of fun dir => fr dir) (by omega)

/-- **The sharp stall of one member.** A member which keeps one age below the last from m to n, 132 upper dwells or more, with
at most 132 calls left at m, is held by a neighbour at some date of the last 66 dwells. -/
theorem mem_stall (k0 : 0 ≤ k) (kQ : k < j.s.Q) (early : highN j.s ≤ m) (mn : m+132*highN j.s ≤ n) (nN : n ≤ N)
    (row : ∀ i, m ≤ i → i ≤ n → claim j z k (date a i) ∧ (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 ∧
      ((j.A.F (j.A.h (pt j z k) (date a i))).doomed = true ∨ (j.A.F (j.A.h (pt j z k) (date a i))).age.val < j.s.U-1))
    (ages : ∀ i, m ≤ i → i ≤ n → rowAge j z a k i = rowAge j z a k m) (low : rowAge j z a k m+1 < j.s.U)
    (keep : ∀ b c, m ≤ b → b ≤ c → c ≤ n → rowLeft j z a k c ≤ max (rowLeft j z a k b) 65)
    (start : rowLeft j z a k m ≤ 132) :
    ∃ i, m+66*highN j.s ≤ i ∧ n ≤ i+66*highN j.s ∧ i ≤ n ∧ ∃ dir, ¬Ext.looseAt j (pt j z k) (date a i) dir := by
  obtain ⟨q,hq⟩ : ∃ q, q = n-66*highN j.s := ⟨_,rfl⟩
  have T1 := W.mem_ticks (m := m) (n := q) k0 kQ early (by omega) (fun i x y => row i x (by omega))
    (fun i x y => ages i x (by omega)) low (fun b x y => keep m b le_rfl x (by omega))
  have s1 := T1.settle 66 q (by omega) le_rfl
  have aq := ages q (by omega) (by omega)
  have T2 := W.mem_ticks (m := q) (n := n) k0 kQ (by omega) nN (fun i x y => row i (by omega) y)
    (fun i x y => by have := ages i (by omega) y; omega) (by omega) (fun b x y => keep q b (by omega) x y)
  have pos : 1 ≤ rowLeft j z a k n := (march_range (j.data (pt j z k) (date a n)).marchWait).1
  obtain ⟨i,qi,iN,nf⟩ := T2.fire (by omega) (by omega) pos
  push Not at nf
  exact ⟨i,by omega,by omega,iN,nf⟩

variable (L : Lined j z a m₀ N) (early : highN j.s ≤ m₀)
include L early

/-- One date of a member of the row. -/
theorem row_step (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mn : m₀ ≤ n) (nN : n+1 ≤ N) :
    (rowAge j z a k (n+1) = rowAge j z a k n ∨ rowAge j z a k (n+1) = rowAge j z a k n+1) ∧
      (rowAge j z a k (n+1) = rowAge j z a k n → rowLeft j z a k (n+1) ≤ max (rowLeft j z a k n) 65) := by
  by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · have e : j.data (pt j z k) (date a (n+1)) = j.data (pt j z k) (date a n) := congrArg (fun q => (j.cell q).2) same
    unfold rowAge rowLeft
    rw [same,e]
    exact ⟨.inl rfl,fun _ => le_max_left _ _⟩
  obtain ⟨c0,cold,md⟩ := L.row n mn (by omega) k k0 kQ
  obtain ⟨c1,_,_⟩ := L.row (n+1) (by omega) nN k k0 kQ
  have mem : (j.A.F (j.A.h (pt j z k) (date a n))).kind = .member := c0.1
  have sw := next_date same
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN sw (.inl c0.1)
  have S := C.spread
  have un := C.lt
  have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
  have e : j.data (pt j z k) (date a n) = j.data (pt j z k) (date a u) := congrArg (fun q => (j.cell q).2) held
  rw [held] at cold md mem
  have st := calm_owed (j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made) mem c1.1 cold md
  have a1 : rowAge j z a k (n+1) = (j.A.F (j.A.h (pt j z k) (date a u))).age.val ∨
    rowAge j z a k (n+1) = (j.A.F (j.A.h (pt j z k) (date a u))).age.val+1 := st.1
  have a2 : rowAge j z a k (n+1) = (j.A.F (j.A.h (pt j z k) (date a u))).age.val →
      rowLeft j z a k (n+1) ≤ max (marchLeft (j.data (pt j z k) (date a u)).marchWait-1) 65 := fun h => (st.2 h).1
  unfold rowAge at a1 a2 ⊢
  unfold rowLeft at a2 ⊢
  rw [held,e]
  exact ⟨a1,fun h => (a2 h).trans (by omega)⟩

theorem row_mono (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m) (mn : m ≤ n) (nN : n ≤ N) :
    rowAge j z a k m ≤ rowAge j z a k n := by
  induction n, mn using Nat.le_induction with
  | base => exact le_rfl
  | succ n mn ih =>
    have := ih (by omega)
    have := (W.row_step L early k0 kQ (n := n) (by omega) nN).1
    omega

/-- The calls left of a member which keeps its age do not rise above 65 again. -/
theorem row_keep (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m) (mn : m ≤ n) (nN : n ≤ N)
    (same : rowAge j z a k n = rowAge j z a k m) : rowLeft j z a k n ≤ max (rowLeft j z a k m) 65 := by
  induction n, mn using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ n mn ih =>
    have k1 := W.row_mono L early k0 kQ mm mn (by omega)
    have st := W.row_step L early k0 kQ (n := n) (by omega) nN
    have i1 := ih (by omega) (by omega)
    have := st.2 (by omega)
    omega

/-- From one upper dwell after the start of the record on, at most 132 calls are left. -/
theorem row_fresh (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mn : m₀+highN j.s ≤ n) (nN : n ≤ N) : rowLeft j z a k n ≤ 132 :=
  W.counter_fresh k0 kQ (by omega) nN fun i x y => L.row i (by omega) (by omega) k k0 kQ

/-- **The sharp stall.** A member which keeps one age below the last for 132 upper dwells, with at most 132 calls left at the
start, is held by a neighbour at some date of the last 66 dwells. -/
theorem row_stall (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m) (mn : m+132*highN j.s ≤ n) (nN : n ≤ N)
    (same : rowAge j z a k n = rowAge j z a k m) (low : rowAge j z a k n+1 < j.s.U) (start : rowLeft j z a k m ≤ 132) :
    ∃ i, m+66*highN j.s ≤ i ∧ n ≤ i+66*highN j.s ∧ i ≤ n ∧ ∃ dir, ¬Ext.looseAt j (pt j z k) (date a i) dir := by
  have ages (i : ℕ) (mi : m ≤ i) (iN : i ≤ n) : rowAge j z a k i = rowAge j z a k m := by
    have k1 := W.row_mono L early k0 kQ mm mi (by omega)
    have k2 := W.row_mono L early k0 kQ (by omega) iN nN
    omega
  refine W.mem_stall k0 kQ (by omega) mn nN (fun i x y => L.row i (by omega) (by omega) k k0 kQ) ages (by omega) (fun b c x y v => ?_)
    start
  exact W.row_keep L early k0 kQ (by omega) y (by omega) (by have := ages b x (by omega); have := ages c (by omega) v; omega)

end Window
end
end Gacs.Paper.SteadyBirth
