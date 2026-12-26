module

public import Gacs.Paper.Uniform.LiveParityJoin

/-! §19.3. Compress two consecutive physical payload
windows of arbitrary base width. Every selected input and output
is related at the actual address and its actual age date. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
variable {s : Level} {c start len : ℕ} {X : Layout.Pass c}
variable {a : Layout.Spread}

def dual (s : Level) (X : Layout.Pass c) (start len t : ℕ) : Layout.Pass c :=
  fun j => splice t (sliced s X start j) (sliced s X (start+len) j)

structure Windows (s : Level) (a : Layout.Spread) (start len : ℕ)
    (X : Layout.Pass c) : Prop where
  first : ∀ j, leading s start (X j)
  second : ∀ j, leading s (start+len) (X j)
  left : ∀ j, service s (a.table false) a.lo start len (X j)
  right : ∀ j, service s (a.table true) a.lo (start+len) len (X j)

variable (o : ∀ y, Paid s (a.table y) a.lo len) (q : Windows s a start len X)
include o q

theorem passage : a.Pair (dual s X start len a.period) 0 := by
  intro y j
  cases y
  · refine front (phase (o false) (q.left j)) ?_
    intro i b k
    rw [(o false).size] at b
    exact meet (o false) (q.left j) (q.second j) b k
  change (a.table true).Phase a.lo _ (0+a.period)
  rw [zero_add]
  exact back (phase (o true) (q.right j))

theorem starting (b : i < a.N) (u : own k) (j : Fin c) :
    dual s X start len a.period j 0 i k = atAge s X j start i k := by
  have h : 0 < a.period := by unfold Layout.Spread.period Shape.duration;omega
  have eq : a.N = s.Q := (o false).size
  rw [dual,splice,ite_eq_left h]
  exact lead (q.first j) (by omega) u

theorem ending (b : i < a.N) (u : own k) (j : Fin c) :
    atAge s X j (start+len+len) i k =
      dual s X start len a.period j (a.stop 0) i k := by
  have e : a.N = s.Q := (o true).size
  rw [dual,splice,Layout.Spread.stop,zero_add,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  have same : a.period = (a.table true).duration := rfl
  rw [same]
  exact rest (o true) (q.right j) (by omega) u


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

