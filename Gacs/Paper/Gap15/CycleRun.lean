module

public import Gacs.Paper.Gap15.CycleCut

/-! §§16–17 → §19.5. An unconditional trajectory theorem about Control.step. It supplies the synchronous control part of a clean program run, not a claim about the auxiliary tape. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {b : Bool} {y : ℤ} {v w : D s} {r : ℤ → Control.S s}

/-- A full tiling at age zero and either physical color,
with all the real blank counters and no doom order. -/
def tiled (s : Level) (b : Bool) (x : ℤ) : Control.S s :=
  let g := inside s x
  let addr : Address s := ⟨seat s x,by rw [Set.mem_Ico]; omega⟩
  let c : Cell s := {(blankData s).core.val with
    kind := .member, addr := addr, color := b}
  (false,{blankData s with core := ⟨c,g⟩})

theorem tiled_start (s : Level) (b : Bool) : rowAt b (tiled s b) 0 := by
  intro x
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,fun _ => Control.holds_one le_rfl,rfl⟩
  change 0 = clockAt s (seat s x) 0
  simp [clockAt,laps]

/-- From this initial configuration, arbitrary incoming bits
and the actual synchronous calls produce the exact repeating
clock at every site for all time. No postulated trajectory,
reset or clean guard is used. This is the control table alone. -/
theorem cycling (s : Level) (b : Bool) (coins : ℕ → ℤ → Bool) (t : ℕ) :
    rowAt b (evolve (tiled s b) coins t) t ∧
    ∀ x, (evolve (tiled s b) coins t x).2.result.doomed = false := by
  induction t with
  | zero => exact ⟨tiled_start s b,fun _ => rfl⟩
  | succ t ih =>
    have next (x : ℤ) := Cycling.advance ih.1 x (fun _ => ih.2 x)
    refine ⟨next,fun x => ?_⟩
    exact (congrArg Control.Decision.doomed
      (Cycling.retained (next x).here)).trans (ih.2 x)

/-- Every physical colony, including the ones at negative
coordinates, is full. A pair spanning a reset is subject
to the original straddle test, just as in a single crossing. -/
theorem rowAt.full (ok : rowAt b r t) {p : ℤ} (root : seat s p = 0) :
    Thirteen.full (fun k => (r (p+(k:ℕ))).2.core.val) := by
  have a (k : ℕ) (q : k < s.Q) : seat s (p+k) = k := by
    rw [seat,Int.add_emod,show p % (s.Q:ℤ) = 0 from root,zero_add,Int.emod_emod]
    exact on_base q
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k _
    have m : (r (p+(k:ℕ))).2.core.val.kind = .member := (ok _).here
    rw [m]
    trivial
  · intro k q
    exact Cycling.neighbors (ok (p+k)) (ok (p+(k+1:ℕ))) (inside _ _) (inside _ _)
      (by rw [a _ q,a _ (Nat.lt_of_succ_lt q)]; simp [sign])
  intro k q
  rw [index,(ok _).site,a _ q]
  exact on_base q

/-- On the infinite initialized tiling, every member link
within every colony survives every Finish. The statement
concerns physical ages, addresses, members and links, not
the correctness of computed upper letters. -/
theorem forever (s : Level) (b : Bool) (coins : ℕ → ℤ → Bool) (t : ℕ) (p : ℤ)
    (root : seat s p = 0) :
    Thirteen.full (fun k => (evolve (tiled s b) coins t (p+(k:ℕ))).2.core.val) :=
  (cycling s b coins t).1.full root

end
end Gacs.Paper.Seventeen.Turn
